import Gauge
import FCCProduct

namespace Jogo.GaugeGraph
open JogoDegree Jogo.FCC Finset

/-- Edges are indexed explicitly and each unordered pair occurs once. -/
structure Graph (m p : Nat) where
  left : Fin p → Fin m
  right : Fin p → Fin m
  different : ∀ e, left e ≠ right e
  unique : ∀ e f, (left e = left f ∧ right e = right f) ∨
    (left e = right f ∧ right e = left f) → e = f

abbrev Vertex (m p : Nat) := Sum (Fin m) (Fin p)

def incident (G : Graph m p) (e : Fin p) (i : Fin m) :=
  decide (i = G.left e ∨ i = G.right e)

def pair (G : Graph m p) (e : Fin p) (i j : Fin m) :=
  (decide (i = G.left e ∧ j = G.right e ∨ i = G.right e ∧ j = G.left e))

def adj (G : Graph m p) (i j : Fin m) :=
  (List.finRange p).any (fun e => pair G e i j)

def deg (G : Graph m p) (i : Fin m) : Nat := ∑ e, (incident G e i).toNat

def matrix (G : Graph m p) : Vertex m p → Vertex m p → Nat
  | .inl i, .inl j => if i = j then 1+deg G i else (adj G i j).toNat
  | .inl i, .inr e | .inr e, .inl i => (incident G e i).toNat
  | .inr e, .inr f => if e = f then 2 else 0

private theorem listSumSwap {α β : Type} [Fintype β] (rs : List α) (f : α → β → Nat) :
    (∑ i, total rs (fun a => f a i)) = total rs (fun a => ∑ i, f a i) := by
  induction rs with
  | nil => simp [total]
  | cons a rs ih =>
    change (∑ i, (f a i + total rs (fun b => f b i))) = (∑ i, f a i) + total rs _
    rw [Finset.sum_add_distrib,ih]

private theorem atMostOne (G : Graph m p) (d : Nat) (gs : List (Generator (Vertex m p)))
    (eqn : ∀ x y, total gs (fun r => r.value x y) = d*matrix G x y)
    (g : Generator (Vertex m p)) (hg : g ∈ gs) (e f : Fin p)
    (he : g.member (.inr e)) (hf : g.member (.inr f)) : e = f := by
  by_contra ne
  have H := componentBound gs (fun r => r.value (.inr e) (.inr f)) g hg
  rw [eqn] at H
  have P := g.positive
  simp [Generator.value,he,hf,matrix,ne] at H
  omega

private def remaining (g : Generator (Vertex m p)) : Row (Fin m) :=
  ⟨fun i => g.member (.inl i),
    if (List.finRange p).any (fun e => g.member (.inr e)) then 0 else g.weight⟩

private theorem rowPartition (g : Generator (Vertex m p))
    (unique : ∀ e f, g.member (.inr e) → g.member (.inr f) → e = f) :
    g.weight = (remaining g).weight + ∑ e, g.value (.inr e) (.inr e) := by
  classical
  by_cases has : (List.finRange p).any (fun e => g.member (.inr e))
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp has
    have H : (∑ e, g.value (.inr e) (.inr e)) = g.weight := by
      rw [Finset.sum_eq_single a]
      · simp [Generator.value,ha]
      · intro e _ ne
        have h : ¬g.member (.inr e) := fun he => ne (unique e a he ha)
        simp [Generator.value,h]
      · simp
    simp [remaining,has,H]
  · have off (e : Fin p) : ¬g.member (.inr e) :=
      fun h => has (List.any_eq_true.mpr ⟨e,Jogo.Binary.finMem e,h⟩)
    simp [remaining,has,Generator.value,off]

private theorem rowDiagonal (g : Generator (Vertex m p)) (i : Fin m)
    (unique : ∀ e f, g.member (.inr e) → g.member (.inr f) → e = f) :
    g.value (.inl i) (.inl i) = contribution (remaining g) i + ∑ e, g.value (.inl i) (.inr e) := by
  classical
  by_cases has : (List.finRange p).any (fun e => g.member (.inr e))
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp has
    have H : (∑ e, g.value (.inl i) (.inr e)) = g.value (.inl i) (.inr a) := by
      rw [Finset.sum_eq_single a]
      · intro e _ ne
        have h : ¬g.member (.inr e) := fun he => ne (unique e a he ha)
        simp [Generator.value,h]
      · simp
    rw [H]
    simp [remaining,has,contribution,Generator.value,ha]
  · have off (e : Fin p) : ¬g.member (.inr e) :=
      fun h => has (List.any_eq_true.mpr ⟨e,Jogo.Binary.finMem e,h⟩)
    simp [remaining,has,contribution,Generator.value,off]

private theorem listAdd (rs : List α) (f g : α → Nat) :
    total rs (fun r => f r + g r) = total rs f + total rs g := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change f r + g r + total rs (fun r => f r + g r) = (f r+total rs f)+(g r+total rs g)
    rw [ih]
    omega

private theorem listMap (rs : List α) (f : α → β) (g : β → Nat) :
    total (rs.map f) g = total rs (fun r => g (f r)) := by
  simp [total,List.map_map,Function.comp_def]

/-- Every capped conic representation yields an exact fractional cover.
The auxiliary supports use exactly 2p units of mass. -/
theorem lower (G : Graph m p) (t : Nat)
    (h : Gauge.AtMost (matrix G) (2*p+t)) : Exact (adj G) t := by
  obtain ⟨d,gs,hd,hq,eqn⟩ := h
  have uni (g : Generator (Vertex m p)) (hg : g ∈ gs) :=
    atMostOne G d gs eqn g hg
  have mass :
      total gs (fun g => g.weight) = weight (gs.map remaining) + d*(2*p) := by
    have e : total gs (fun g => g.weight) =
        total gs (fun g => (remaining g).weight + ∑ e, g.value (.inr e) (.inr e)) := by
      unfold total
      rw [List.map_congr_left (fun g hg => rowPartition g (uni g hg))]
    rw [e,listAdd,← listSumSwap]
    simp only [eqn,matrix,if_pos rfl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,weight,listMap,if_true]
    congr 1
    change p * (d*2) = d*(2*p)
    ac_rfl
  refine ⟨d,gs.map remaining,hd,?_,?_,?_⟩
  · rw [mass,Nat.mul_add] at hq; omega
  · intro r hr i j ne hi hj
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    by_cases edge : adj G i j
    · exact edge
    · have h := componentBound gs (fun r => r.value (.inl i) (.inl j)) g hg
      rw [eqn] at h
      have P := g.positive
      simp [remaining] at hi hj
      simp [Generator.value,hi,hj,matrix,ne,edge] at h
      omega
  · intro i
    have diag : total gs (fun g => g.value (.inl i) (.inl i)) =
        total gs (fun g => contribution (remaining g) i + ∑ e, g.value (.inl i) (.inr e)) := by
      unfold total
      rw [List.map_congr_left (fun g hg => rowDiagonal g i (uni g hg))]
    rw [listAdd,← listSumSwap,eqn] at diag
    simp only [eqn,matrix,if_pos rfl,deg,Nat.mul_add,Nat.mul_one] at diag
    rw [← Finset.mul_sum] at diag
    simp only [if_true,Nat.mul_add,Nat.mul_one] at diag
    rw [coverage,listMap]
    omega


private def gadget (G : Graph m p) (e : Fin p) (d x : Nat) : List (Row (Vertex m p)) :=
  let make (l r : Bool) (w : Nat) : Row (Vertex m p) :=
    ⟨fun v => match v with
      | .inl i => (l && decide (i = G.left e)) || (r && decide (i = G.right e))
      | .inr f => decide (f = e),w⟩
  [make false false (d-x),make true false x,make false true x,make true true (d-x)]

private def blockEntry (G : Graph m p) (e : Fin p) (d x : Nat) :
    Vertex m p → Vertex m p → Nat
  | .inl i, .inl j =>
    if i = j then d*(incident G e i).toNat else if pair G e i j then d-x else 0
  | .inl i, .inr f | .inr f, .inl i => if f = e then d*(incident G e i).toNat else 0
  | .inr f, .inr h => if f = e ∧ h = e then 2*d else 0

private theorem gadgetEntry (G : Graph m p) (e : Fin p) (d x : Nat) (hx : x ≤ d)
    (i j : Vertex m p) :
    total (gadget G e d x) (fun r => rowEntry r i j) = blockEntry G e d x i j := by
  have ne := G.different e
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases h : i = j
      · subst j
        by_cases a : i = G.left e <;> by_cases b : i = G.right e <;>
          simp_all [gadget,blockEntry,incident,rowEntry,total] <;> omega
      · by_cases a : i = G.left e <;> by_cases b : i = G.right e <;>
          by_cases c : j = G.left e <;> by_cases k : j = G.right e <;>
          simp_all [gadget,blockEntry,pair,rowEntry,total] <;> omega
    | inr j =>
      by_cases eq : j = e <;> by_cases a : i = G.left e <;> by_cases b : i = G.right e <;>
        simp_all [gadget,blockEntry,incident,rowEntry,total] <;> omega
  | inr i =>
    cases j with
    | inl j =>
      by_cases eq : i = e <;> by_cases a : j = G.left e <;> by_cases b : j = G.right e <;>
        simp_all [gadget,blockEntry,incident,rowEntry,total] <;> omega
    | inr j =>
      by_cases e₁ : i = e <;> by_cases e₂ : j = e <;>
        simp_all [gadget,blockEntry,rowEntry,total] <;> omega

private theorem flattenSum (xs : List α) (f : α → List β) (g : β → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total] at *; rw [ih]

private theorem pairUnique (G : Graph m p) (i j : Fin m) (e f : Fin p)
    (he : pair G e i j) (hf : pair G f i j) : e = f := by
  apply G.unique
  simp only [pair,decide_eq_true_eq] at he hf
  grind

/-- Add the four coefficients of the paper per edge to an equality cover.
Their mass is 2d and every mixed or off-diagonal entry is forced. -/
theorem upper (G : Graph m p) (t : Nat) (h : Exact (adj G) t) :
    Gauge.AtMost (matrix G) (2*p+t) := by
  classical
  obtain ⟨d,rows,hd,hm,cl,cov⟩ := h
  let common := fun i j => total rows (fun r => rowEntry r i j)
  let x := fun e => common (G.left e) (G.right e)
  have xsmall (e : Fin p) : x e ≤ d := by
    have H (rs : List (Row (Fin m))) (i j : Fin m) :
        total rs (fun r => rowEntry r i j) ≤ coverage rs i := by
      induction rs with
      | nil => exact Nat.le_refl _
      | cons a rs ih =>
        change rowEntry a i j + total rs _ ≤ contribution a i + coverage rs i
        refine Nat.add_le_add ?_ ih
        cases hi : a.member i <;> cases hj : a.member j <;> simp [rowEntry,contribution,hi,hj]
    simpa [x,common,cov] using H rows (G.left e) (G.right e)
  let up := fun a : Row (Fin m) =>
    (⟨fun v => v.elim a.member (fun _ => false),a.weight⟩ : Row (Vertex m p))
  let additions := (Finset.univ.toList : List (Fin p)).flatMap (fun e => gadget G e d (x e))
  apply Gauge.fromRows _ _ d hd (rows.map up ++ additions)
  · have H (e : Fin p) : total (gadget G e d (x e)) Row.weight = 2*d := by
      have := xsmall e
      simp [gadget,total]
      omega
    have sum : weight (rows.map up ++ additions) = weight rows + ∑ _ : Fin p, 2*d := by
      have eq : weight (rows.map up ++ additions) = weight (rows.map up) + weight additions := by simp [weight,total]
      rw [eq]
      simp only [weight,listMap,up,additions,flattenSum,listSum,H]
    rw [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_add]
    have eq : p*(2*d) = d*(2*p) := by ac_rfl
    change weight rows + p*(2*d) ≤ _
    rw [eq]
    omega
  · intro i j
    have split : total (rows.map up ++ additions) (fun r => rowEntry r i j) =
        total (rows.map up) (fun r => rowEntry r i j) +
          ∑ e, blockEntry G e d (x e) i j := by
      have eq : total (rows.map up ++ additions) (fun r => rowEntry r i j) =
          total (rows.map up) (fun r => rowEntry r i j) + total additions (fun r => rowEntry r i j) := by simp [total]
      rw [eq]
      simp only [additions,flattenSum,listSum,gadgetEntry G _ _ _ (xsmall _)]
    rw [split,listMap]
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change common i j + _ = _
        by_cases eq : i = j
        · subst j
          have hc : common i i = d := by simpa [common,rowEntry,coverage,contribution] using cov i
          simp [matrix,blockEntry,hc,Nat.mul_add,deg,Finset.mul_sum]
        · by_cases edge : adj G i j
          · obtain ⟨e,_,he⟩ := List.any_eq_true.mp edge
            have H : (∑ e, blockEntry G e d (x e) (.inl i) (.inl j)) = d-x e := by
              rw [Finset.sum_eq_single e]
              · simp [blockEntry,eq,he]
              · intro f _ nf
                have h : ¬pair G f i j := fun hf => nf (pairUnique G i j f e hf he)
                simp [blockEntry,eq,h]
              · simp
            have xeq : common i j = x e := by
              simp only [pair,decide_eq_true_eq] at he
              rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
              · rw [h₁,h₂]
              · rw [h₁,h₂]
                simp [x,common,rowEntry,and_comm]
            rw [H,xeq]
            simp [matrix,eq,edge,Nat.add_sub_of_le (xsmall e)]
          · have no (e : Fin p) : ¬pair G e i j := fun he => edge
                (List.any_eq_true.mpr ⟨e,Jogo.Binary.finMem e,he⟩)
            have zero : common i j = 0 := by
              unfold common total
              have eqrow (a : Row (Fin m)) (ha : a ∈ rows) : rowEntry a i j = 0 := by
                by_cases h : a.member i && a.member j
                · exact False.elim (edge (cl a ha i j eq (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2))
                · simp [rowEntry,h]
              rw [List.map_congr_left eqrow]
              simp
            simp [matrix,blockEntry,eq,edge,no,zero]
      | inr e =>
        have H : (∑ f, blockEntry G f d (x f) (.inl i) (.inr e)) = d*(incident G e i).toNat := by
          simp [blockEntry,Finset.sum_ite_eq']
        rw [H]
        simp [matrix,up,rowEntry,total]
    | inr e =>
      cases j with
      | inl j =>
        have H : (∑ f, blockEntry G f d (x f) (.inr e) (.inl j)) = d*(incident G e j).toNat := by
          simp [blockEntry,Finset.sum_ite_eq']
        rw [H]
        simp [matrix,up,rowEntry,total]
      | inr f =>
        by_cases h : e = f
        · subst f
          simp [matrix,blockEntry,up,rowEntry,total,Finset.sum_ite_eq',Nat.mul_comm]
        · have zero (g : Fin p) : (if e = g ∧ f = g then 2*d else 0) = 0 := by
            by_cases hx : e = g
            · subst g; simp [Ne.symm h]
            · simp [hx]
          simp [matrix,blockEntry,up,rowEntry,total,h,zero]


theorem exactCoverIffMass (G : Graph m p) (t : Nat) :
    Exact (adj G) t ↔ Gauge.AtMost (matrix G) (2*p+t) :=
  ⟨upper G t,lower G t⟩

theorem coverIffScaledPolytope (G : Graph m p) (t : Nat) (ht : 0 < 2*p+t) :
    Cover (adj G) t ↔ ∃ q, Polytope.Feasible (matrix G) (2*p+t) q :=
  (Jogo.FCC.normalize (List.finRange m) Jogo.Binary.finMem _ _).trans
    ((exactCoverIffMass G t).trans (Gauge.polyEquivalence _ _ ht))

/-- If rho = P/Q, the fixed-threshold output matrix has numerators
P*Gamma and denominator Q*(2p+t). Dividing by rho leaves the
denominator P*(2p+t) in the equivalent convex-membership question. -/
theorem fixedThreshold (G : Graph m p) (t P : Nat) (ht : 0 < 2*p+t) (hP : 0 < P) :
    Cover (adj G) t ↔ ∃ q, Polytope.Feasible (fun i j => P*matrix G i j) (P*(2*p+t)) q :=
  (Jogo.FCC.normalize (List.finRange m) Jogo.Binary.finMem _ _).trans
    ((exactCoverIffMass G t).trans ((Gauge.commonFactor _ _ P hP).trans
      (Gauge.polyEquivalence _ _ (Nat.mul_pos hP ht))))

private theorem singletonCover (G : Graph m p) : Exact (adj G) m := by
  classical
  let singleton := fun i : Fin m => (⟨fun j => decide (i = j),1⟩ : Row (Fin m))
  let rows := (Finset.univ.toList : List (Fin m)).map singleton
  refine ⟨1,rows,by decide,?_,?_,?_⟩
  · simp [weight,rows,listMap,listSum,singleton]
  · intro r hr i j ne hi hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    simp only [singleton,decide_eq_true_eq] at hi hj
    exact False.elim (ne (hi.symm.trans hj))
  · intro i
    simp [coverage,rows,listMap,listSum,singleton,contribution,Finset.sum_ite_eq']

/-- Cone membership of the output is independent of the FCC answer. -/
theorem conePromise (G : Graph m p) : ConeMember (matrix G) := by
  obtain ⟨d,gs,hd,_,eqn⟩ := upper G m (singletonCover G)
  exact ⟨gs.length,d,gs,hd,Nat.le_refl _,eqn⟩

theorem fixedConePromise (G : Graph m p) (P : Nat) (hP : 0 < P) :
    ConeMember (fun i j => P*matrix G i j) := by
  have H := (Gauge.commonFactor _ _ P hP).mp (upper G m (singletonCover G))
  obtain ⟨d,gs,hd,_,eqn⟩ := H
  exact ⟨gs.length,d,gs,hd,Nat.le_refl _,eqn⟩

theorem matrixOffDiagonal (G : Graph m p) (i j : Vertex m p) (ne : i ≠ j) :
    matrix G i j = 0 ∨ matrix G i j = 1 := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : i ≠ j := by simpa using ne
      cases eq : adj G i j <;> simp [matrix,h,eq]
    | inr e => cases eq : incident G e i <;> simp [matrix,eq]
  | inr e =>
    cases j with
    | inl i => cases eq : incident G e i <;> simp [matrix,eq]
    | inr f =>
      have h : e ≠ f := by simpa using ne
      simp [matrix,h]


abbrev EdgeOf (adj : Fin m → Fin m → Bool) :=
  {e : Fin m × Fin m // e.1 < e.2 ∧ adj e.1 e.2 = true}

def edgeNumber (a : Fin m → Fin m → Bool) := Fintype.card (EdgeOf a)

private noncomputable def edgeIndex (a : Fin m → Fin m → Bool) :
    Fin (edgeNumber a) ≃ EdgeOf a := (Fintype.equivFin (EdgeOf a)).symm

noncomputable def ofAdj (a : Fin m → Fin m → Bool) : Graph m (edgeNumber a) where
  left e := (edgeIndex a e).val.1
  right e := (edgeIndex a e).val.2
  different e := ne_of_lt (edgeIndex a e).property.1
  unique e f h := by
    apply (edgeIndex a).injective
    rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact Subtype.ext (Prod.ext hl hr)
    · have h₁ := (edgeIndex a e).property.1
      have h₂ := (edgeIndex a f).property.1
      change (edgeIndex a e).val.1 = (edgeIndex a f).val.2 at hl
      change (edgeIndex a e).val.2 = (edgeIndex a f).val.1 at hr
      rw [hl,hr] at h₁
      exact False.elim ((not_lt_of_ge h₂.le) h₁)

theorem ofAdjSpec (a : Fin m → Fin m → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) : adj (ofAdj a) = a := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [adj,List.any_eq_true]
  constructor
  · rintro ⟨e,_,h⟩
    have H := (edgeIndex a e).property.2
    simp only [pair,decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact H
    · exact (sym _ _).trans H
  · intro h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · let f : EdgeOf a := ⟨(i,j),hlt,h⟩
      let e := (edgeIndex a).symm f
      have eq := (edgeIndex a).apply_symm_apply f
      exact ⟨e,Jogo.Binary.finMem e,by simp [pair,ofAdj,e,eq,f]⟩
    · simp [diag] at h
    · let f : EdgeOf a := ⟨(j,i),hgt,(sym _ _).trans h⟩
      let e := (edgeIndex a).symm f
      have eq := (edgeIndex a).apply_symm_apply f
      exact ⟨e,Jogo.Binary.finMem e,by simp [pair,ofAdj,e,eq,f]⟩

theorem edgeNumberBound (a : Fin m → Fin m → Bool) : edgeNumber a ≤ m*m := by
  simpa [edgeNumber] using
    (Fintype.card_le_of_injective (f := fun e : EdgeOf a => e.val) Subtype.val_injective)

/-- The variable-threshold chain starts at Clique. Both alternatives
produce a matrix in the cone, irrespective of the Clique answer. -/
theorem cliqueIffScaled (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r) (hs : 1 < s) :
    let b := indexedProduct a r
    let G := ofAdj b
    (CliqueOfSize a (r+1) ↔ ∃ q, Polytope.Feasible (matrix G) (2*edgeNumber b+(s-1)) q) ∧
      ConeMember (matrix G) := by
  dsimp only
  let b := indexedProduct a r
  let G := ofAdj b
  have bSym (i j) : b i j = b j i := productSymmetric a sym _ _
  have bDiag (i) : b i i = false := by simp [b,indexedProduct,productAdj,diag]
  have h := coverIffScaledPolytope G (s-1) (by omega)
  rw [ofAdjSpec b bSym bDiag] at h
  refine ⟨?_,conePromise G⟩
  exact (cliqueIffProductCover a r hr (by omega)).trans
    ((coverReindex finProdFinEquiv.symm (@productAdj s r a) (s-1)).trans h)


/-- The matrix is A/D and rho is P/Q. Dividing by rho before applying
the convex checker gives the common-denominator instance (Q*A)/(D*P). -/
def ScaledMember (A : V → V → Nat) (D P Q : Nat) :=
  0 < D ∧ 0 < P ∧ 0 < Q ∧
    ∃ k, Polytope.Feasible (fun i j => Q*A i j) (D*P) k

theorem variableCase (G : Graph m p) (t : Nat) (ht : 0 < 2*p+t) :
    Cover (adj G) t ↔ ScaledMember (matrix G) 1 (2*p+t) 1 := by
  simpa [ScaledMember,ht] using coverIffScaledPolytope G t ht

theorem rationalFixedCase (G : Graph m p) (t P Q : Nat)
    (ht : 0 < 2*p+t) (hP : 0 < P) (hQ : 0 < Q) :
    Cover (adj G) t ↔ ScaledMember (fun i j => P*matrix G i j) (Q*(2*p+t)) P Q := by
  have pos := Nat.mul_pos hP ht
  have h := (Gauge.commonFactor (fun i j => P*matrix G i j) (P*(2*p+t)) Q hQ)
  have scale : Q*(P*(2*p+t)) = (Q*(2*p+t))*P := by ac_rfl
  rw [scale] at h
  have hpos := Nat.mul_pos (Nat.mul_pos hQ ht) hP
  have eq := (Gauge.polyEquivalence _ _ pos).symm.trans (h.trans (Gauge.polyEquivalence _ _ hpos))
  simpa [ScaledMember,hP,hQ,Nat.mul_pos hQ ht] using (fixedThreshold G t P ht hP).trans eq

theorem cliqueIffFixed (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r P Q : Nat) (hr : 0 < r) (hs : 1 < s)
    (hP : 0 < P) (hQ : 0 < Q) :
    let b := indexedProduct a r
    let G := ofAdj b
    (CliqueOfSize a (r+1) ↔
      ScaledMember (fun i j => P*matrix G i j) (Q*(2*edgeNumber b+(s-1))) P Q) ∧
      ConeMember (fun i j => P*matrix G i j) := by
  dsimp only
  let b := indexedProduct a r
  let G := ofAdj b
  have bSym (i j) : b i j = b j i := productSymmetric a sym _ _
  have bDiag (i) : b i i = false := by simp [b,indexedProduct,productAdj,diag]
  have h := rationalFixedCase G (s-1) P Q (by omega) hP hQ
  rw [ofAdjSpec b bSym bDiag] at h
  refine ⟨?_,fixedConePromise G P hP⟩
  exact (cliqueIffProductCover a r hr (by omega)).trans
    ((coverReindex finProdFinEquiv.symm (@productAdj s r a) (s-1)).trans h)


theorem matrixEntryBound (G : Graph m p) (x y : Vertex m p) : matrix G x y ≤ p+2 := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have degreeBound (i : Fin m) : deg G i ≤ p := by
    unfold deg
    calc
      _ ≤ ∑ _ : Fin p, (1 : Nat) := Finset.sum_le_sum (fun e _ => bit (incident G e i))
      _ = p := by simp
  cases x <;> cases y <;> simp only [matrix]
  · rename_i i j
    split
    · have := degreeBound i
      omega
    · have := bit (adj G i j)
      omega
  · rename_i i e
    have := bit (incident G e i)
    omega
  · rename_i e i
    have := bit (incident G e i)
    omega
  · split <;> omega

end Jogo.GaugeGraph
