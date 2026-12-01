import FCCConstruction
import Mathlib.Data.Finset.Card

import Mathlib.Logic.Equiv.Fin.Basic
import ConeCertificate
import UniformReduction
namespace Jogo.FCC
open JogoDegree Finset

/-- Adjacency in F square K_r as in Proposition 2.2. -/
def productAdj (adj : Fin s → Fin s → Bool) (x y : Fin s × Fin r) : Bool :=
  (decide (x.1 = y.1 ∧ x.2 ≠ y.2)) || (decide (x.2 = y.2) && adj x.1 y.1)

theorem productSymmetric (adj : Fin s → Fin s → Bool) (sym : ∀ i j, adj i j = adj j i)
    (x y : Fin s × Fin r) : productAdj adj x y = productAdj adj y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [productAdj,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rw [← sym x.1 y.1]
  grind

/-- Any clique in the product is contained in one layer or one fiber. -/
theorem layerOrFiber (adj : Fin s → Fin s → Bool) (a : Row (Fin s × Fin r))
    (cl : IsClique (productAdj adj) a) :
    (∀ x y, a.member x → a.member y → x.2 = y.2) ∨
    (∀ x y, a.member x → a.member y → x.1 = y.1) := by
  classical
  by_cases h : ∃ u v, a.member u ∧ a.member v ∧ u.1 = v.1 ∧ u.2 ≠ v.2
  · obtain ⟨u,v,hu,hv,he,hn⟩ := h
    have same (w) (hw : a.member w) : w.1 = u.1 := by
      by_contra ht
      have ne1 : u ≠ w := fun h => ht (congrArg Prod.fst h.symm)
      have ne2 : v ≠ w := fun h => ht ((congrArg Prod.fst h.symm).trans he.symm)
      have e1 := cl u w ne1 hu hw
      have e2 := cl v w ne2 hv hw
      simp only [productAdj,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e1 e2
      grind
    exact Or.inr fun x y hx hy => (same x hx).trans (same y hy).symm
  · left
    intro x y hx hy
    by_contra ne
    have xy : x ≠ y := fun h => ne (congrArg Prod.snd h)
    have edge := cl x y xy hx hy
    simp only [productAdj,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at edge
    grind

def CliqueOfSize (adj : Fin s → Fin s → Bool) (k : Nat) :=
  ∃ q : Finset (Fin s), q.card = k ∧ ∀ i ∈ q, ∀ j ∈ q, i ≠ j → adj i j

private theorem productCliqueBound (adj : Fin s → Fin s → Bool) (r : Nat)
    (noLarge : ¬ CliqueOfSize adj (r+1)) (a : Row (Fin s × Fin r))
    (cl : IsClique (productAdj adj) a) : (Finset.univ.filter (fun x => a.member x = true)).card ≤ r := by
  let supp := Finset.univ.filter (fun x => a.member x = true)
  have supported (x : Fin s × Fin r) (hx : x ∈ supp) : a.member x := (Finset.mem_filter.mp hx).2
  rcases layerOrFiber adj a cl with layer | fiber
  · let Q := supp.image Prod.fst
    have card : Q.card = supp.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy e
      exact Prod.ext e (layer _ _ (supported x hx) (supported y hy))
    by_contra! h
    change r < supp.card at h
    obtain ⟨small,sub,sz⟩ := Finset.exists_subset_card_eq (show r+1 ≤ Q.card by omega)
    apply noLarge
    refine ⟨small,sz,?_⟩
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub hi)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (sub hj)
    have edge := cl x y (fun h => ne (congrArg Prod.fst h)) (supported x hx) (supported y hy)
    simpa [productAdj,ne,layer _ _ (supported x hx) (supported y hy)] using edge
  · have eq : (supp.image Prod.snd).card = supp.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy e
      exact Prod.ext (fiber _ _ (supported x hx) (supported y hy)) e
    simpa [eq] using Finset.card_le_univ (supp.image Prod.snd)

private theorem listSwap {α β : Type} [Fintype β] (rs : List α) (f : α → β → Nat) :
    (∑ i, total rs (fun a => f a i)) = total rs (fun a => ∑ i, f a i) := by
  induction rs with
  | nil => simp [total]
  | cons a rs ih =>
    change (∑ i, (f a i + total rs (fun b => f b i))) = (∑ i, f a i) + total rs _
    rw [Finset.sum_add_distrib,ih]

private theorem weightedCard {α : Type} [Fintype α] (a : Row α) :
    (∑ i, contribution a i) = (Finset.univ.filter (fun x => a.member x = true)).card * a.weight := by
  simp [contribution,Finset.sum_ite,Finset.sum_const]

private theorem reverseProduct (adj : Fin s → Fin s → Bool) (r : Nat) (hr : 0 < r)
    (hs : 0 < s) (h : Cover (@productAdj s r adj) (s-1)) :
    CliqueOfSize adj (r+1) := by
  classical
  by_contra hn
  obtain ⟨d,rows,hd,hm,cl,cov⟩ := h
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s × Fin r)))
    (f := fun _ => d) (fun i _ => cov i)
  simp only [coverage,listSwap,weightedCard,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul] at all
  have upper (xs : List (Row (Fin s × Fin r))) (hc : ∀ a ∈ xs, IsClique (productAdj adj) a) :
      total xs (fun a => (Finset.univ.filter (fun x => a.member x = true)).card * a.weight) ≤ r * weight xs := by
    induction xs with
    | nil => simp [total,weight]
    | cons a xs ih =>
      change _ + total xs _ ≤ r * (a.weight + weight xs)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (productCliqueBound adj r hn a (hc a (by simp))))
        (ih (fun a ha => hc a (by simp [ha])))
  have H := all.trans ((upper rows cl).trans (Nat.mul_le_mul_left r hm))
  have LT : r * (d * (s-1)) < (s*r)*d := by
    calc
      _ = (r*d)*(s-1) := by ac_rfl
      _ < (r*d)*s := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hr hd)
      _ = _ := by ac_rfl
  exact (not_lt_of_ge H) LT


private theorem forwardProduct (adj : Fin s → Fin s → Bool) (r : Nat)
    (h : CliqueOfSize adj (r+1)) : Cover (@productAdj s r adj) (s-1) := by
  classical
  obtain ⟨Q,hq,cl⟩ := h
  let layer := fun a : Fin r =>
    (⟨fun p : Fin s × Fin r => decide (p.1 ∈ Q ∧ p.2 = a),1⟩ : Row (Fin s × Fin r))
  let fiber := fun u : Fin s =>
    (⟨fun p : Fin s × Fin r => decide (p.1 = u),if u ∈ Q then 0 else 1⟩ : Row (Fin s × Fin r))
  let ls := (Finset.univ.toList : List (Fin r)).map layer
  let fs := (Finset.univ.toList : List (Fin s)).map fiber
  have split (f : Row (Fin s × Fin r) → Nat) :
      total (ls ++ fs) f = (∑ a, f (layer a)) + ∑ u, f (fiber u) := by
    have aux {α : Type} (g : α → Row (Fin s × Fin r)) [Fintype α] :
        total ((Finset.univ.toList : List α).map g) f = ∑ a, f (g a) := by
      simpa [total,List.map_map,Function.comp_def] using listSum (fun a => f (g a))
    have ap : total (ls ++ fs) f = total ls f + total fs f := by simp [total]
    rw [ap,aux,aux]
  refine ⟨1,ls++fs,by decide,?_,?_,?_⟩
  · rw [weight,split,Nat.one_mul]
    have count : (∑ u : Fin s, (if u ∈ Q then 0 else 1 : Nat)) = s-Q.card := by
      have total : (∑ u : Fin s, (if u ∈ Q then 1 else 0 : Nat)) +
          (∑ u : Fin s, (if u ∈ Q then 0 else 1 : Nat)) = s := by
        rw [← Finset.sum_add_distrib]
        have eq (u : Fin s) : (if u ∈ Q then 1 else 0 : Nat) +
            (if u ∈ Q then 0 else 1 : Nat) = 1 := by by_cases h : u ∈ Q <;> simp [h]
        simp [eq]
      have inside : (∑ u : Fin s, (if u ∈ Q then 1 else 0 : Nat)) = Q.card := by
        simp [Finset.sum_ite,Finset.filter_mem_eq_inter]
      omega
    change (∑ _ : Fin r, (1 : Nat)) + (∑ u : Fin s, (if u ∈ Q then 0 else 1)) ≤ s-1
    rw [count,hq]
    have bound := Finset.card_le_univ Q
    simp at bound ⊢
    omega
  · intro a ha x y ne hx hy
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      have xx : x.1 ∈ Q ∧ x.2 = u := by simpa [layer] using hx
      have yy : y.1 ∈ Q ∧ y.2 = u := by simpa [layer] using hy
      have hn : x.1 ≠ y.1 := fun e => ne (Prod.ext e (xx.2.trans yy.2.symm))
      simp [productAdj,xx.2,yy.2,cl _ xx.1 _ yy.1 hn]
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      have xx : x.1 = u := by simpa [fiber] using hx
      have yy : y.1 = u := by simpa [fiber] using hy
      have hn : x.2 ≠ y.2 := fun e => ne (Prod.ext (xx.trans yy.symm) e)
      simp [productAdj,xx,yy,hn]
  · intro v
    rw [coverage,split]
    by_cases h : v.1 ∈ Q
    · have eq (a : Fin r) : contribution (layer a) v = if a = v.2 then 1 else 0 := by
        simp [contribution,layer,h,eq_comm (a := a)]
      have hh : (∑ a : Fin r, contribution (layer a) v) = 1 := by simp [eq,Finset.sum_ite_eq']
      rw [hh]; omega
    · have eq (u : Fin s) : contribution (fiber u) v = if u = v.1 then 1 else 0 := by
        by_cases e : u = v.1
        · subst u; simp [contribution,fiber,h]
        · simp [contribution,fiber,e,Ne.symm e]
      have hh : (∑ u : Fin s, contribution (fiber u) v) = 1 := by simp [eq,Finset.sum_ite_eq']
      rw [hh]; omega

/-- Proposition 2.2, with k = r+1 and the paper's threshold s-1. -/
theorem cliqueIffProductCover (adj : Fin s → Fin s → Bool) (r : Nat)
    (hr : 0 < r) (hs : 0 < s) :
    CliqueOfSize adj (r+1) ↔ Cover (@productAdj s r adj) (s-1) :=
  ⟨forwardProduct adj r,reverseProduct adj r hr hs⟩


private theorem totalTransport (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total,List.map_map,Function.comp_def]

private theorem coverTransport (e : U ≃ V) (adj : V → V → Bool) (t : Nat) :
    Cover adj t → Cover (fun i j => adj (e i) (e j)) t := by
  rintro ⟨d,xs,hd,hw,hcl,hcov⟩
  let f := fun a : Row V => (⟨fun i => a.member (e i),a.weight⟩ : Row U)
  refine ⟨d,xs.map f,hd,by simpa [weight,totalTransport,f] using hw,?_,?_⟩
  · intro a ha i j ne hi hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hcl x hx _ _ (fun h => ne (e.injective h)) hi hj
  · intro i
    simpa [coverage,totalTransport,f,contribution] using hcov (e i)

theorem coverReindex (e : U ≃ V) (adj : V → V → Bool) (t : Nat) :
    Cover adj t ↔ Cover (fun i j => adj (e i) (e j)) t := by
  refine ⟨coverTransport e adj t,?_⟩
  intro h
  simpa using coverTransport e.symm (fun i j => adj (e i) (e j)) t h

def indexedProduct (adj : Fin s → Fin s → Bool) (r : Nat) (i j : Fin (s*r)) : Bool :=
  @productAdj s r adj (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

theorem structuredCliqueReduction (adj : Fin s → Fin s → Bool) (sym : ∀ i j, adj i j = adj j i)
    (r : Nat) (hr : 0 < r) (hs : 0 < s) :
    CliqueOfSize adj (r+1) ↔
      ConeMember (coneMatrix (s*r) (s-1) (indexedProduct adj r)) := by
  have symmetry (i j : Fin (s*r)) : indexedProduct adj r i j = indexedProduct adj r j i :=
    productSymmetric adj sym _ _
  exact (cliqueIffProductCover adj r hr hs).trans
    ((coverReindex finProdFinEquiv.symm (@productAdj s r adj) (s-1)).trans
      (structuredReduction (s*r) (s-1) (indexedProduct adj r) symmetry))

theorem coneMatrixOffDiagonal {V : Type} [DecidableEq V] (m t : Nat) (adj : V → V → Bool)
    (i j : Option V) (ne : i ≠ j) :
    coneMatrix m t adj i j = 0 ∨ coneMatrix m t adj i j = 1 := by
  cases i with
  | none => cases j <;> simp_all [coneMatrix]
  | some i =>
    cases j with
    | none => simp [coneMatrix]
    | some j =>
      have h : i ≠ j := by simpa using ne
      cases eq : adj i j <;> simp [coneMatrix,h,eq]


private theorem coneTransport (f : U → V) (onto : ∀ v, ∃ u, f u = v)
    (A : V → V → Nat) (q : Nat) :
    Verifier.Feasible A q → Verifier.Feasible (fun i j => A (f i) (f j)) q := by
  rintro ⟨d,gs,hd,hq,eqn⟩
  let lift (g : Generator V) : Generator U :=
    ⟨⟨fun i => g.member (f i),g.weight⟩,g.positive,by
      obtain ⟨v,hv⟩ := g.nonempty
      obtain ⟨u,rfl⟩ := onto v
      exact ⟨u,hv⟩⟩
  refine ⟨d,gs.map lift,hd,by simpa using hq,?_⟩
  intro i j
  simpa [totalTransport,lift,Generator.value] using eqn (f i) (f j)

private def toOption : Fin (m+1) → Option (Fin m) := Fin.cases none some
private def fromOption : Option (Fin m) → Fin (m+1)
  | none => 0
  | some i => i.succ

def binaryConeMatrix (m t : Nat) (adj : Fin m → Fin m → Bool) (i j : Fin (m+1)) :
    Jogo.Binary.Bits :=
  let v := coneMatrix m t adj (toOption i) (toOption j)
  Jogo.Serialized.encode v (m+t+2)

theorem binaryConeMatrixSpec (m t : Nat) (adj : Fin m → Fin m → Bool) (i j : Fin (m+1)) :
    Jogo.Binary.val (binaryConeMatrix m t adj i j) = coneMatrix m t adj (toOption i) (toOption j) := by
  unfold binaryConeMatrix
  apply Jogo.Serialized.encodeValue
  apply Nat.lt_of_le_of_lt _ (Jogo.Serialized.smallPow _)
  generalize toOption i = x
  generalize toOption j = y
  cases x <;> cases y <;> simp [coneMatrix] <;> try omega
  split
  · omega
  · rename_i u v _
    cases adj u v <;> simp <;> omega

theorem binaryReindex (m t : Nat) (adj : Fin m → Fin m → Bool) :
    ConeMember (coneMatrix m t adj) ↔
      ConeMember (fun i j => Jogo.Binary.val (binaryConeMatrix m t adj i j)) := by
  have inv (x : Option (Fin m)) : toOption (fromOption x) = x := by cases x <;> rfl
  have back (i : Fin (m+1)) : fromOption (toOption i) = i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  constructor
  · rintro ⟨q,h⟩
    refine ⟨q,?_⟩
    simp only [binaryConeMatrixSpec]
    exact coneTransport toOption (fun v => ⟨_,inv v⟩) _ q h
  · rintro ⟨q,h⟩
    simp only [binaryConeMatrixSpec] at h
    exact ⟨q,by simpa only [inv] using coneTransport fromOption (fun i => ⟨_,back i⟩) _ q h⟩

/-- An uncapped cone instance can use the polynomial verifier with the
ambient dimension as a support budget. -/
theorem coneShortCheck (A : Fin n → Fin n → Jogo.Binary.Bits) (b : Nat)
    (hb : ∀ i j, Jogo.Binary.val (A i j) ≤ 2^b) :
    ConeMember (fun i j => Jogo.Binary.val (A i j)) ↔
      ∃ (d : Jogo.Binary.Bits) (ts : List (Jogo.Binary.Term n)),
        Jogo.Binary.check A (n*n) d ts = true ∧
        d.length + (ts.map (fun t => n+t.coefficient.length)).sum ≤
          let w := (n*n+b)*(n*n)+1
          w+(n*n)*(n+w) := by
  rw [← feasibleIffShortBinary A (n*n) b hb]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨d,ts,_,_,cap,_,ok⟩ := shortBinaryCertificate A q b hb h
    have ok' : Jogo.Binary.check A (n*n) d ts = true := by
      simp only [Jogo.Binary.check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
      exact ⟨⟨⟨ok.1.1.1,cap⟩,ok.1.2⟩,ok.2⟩
    rw [Jogo.Binary.checkSpec] at ok'
    exact (Verifier.correctness (List.finRange n) Jogo.Binary.finMem _ _).mpr
      ⟨Jogo.Binary.val d,ts.map Jogo.Binary.decodeTerm,ok'⟩
  · exact fun h => ⟨_,h⟩


/-- The composite reduction uses a dense matrix on sr+1 vertices with
fixed-width binary entries, and can be verified without a support cap
in the input. -/
theorem structuredCliqueCheck (adj : Fin s → Fin s → Bool)
    (sym : ∀ i j, adj i j = adj j i) (r : Nat) (hr : 0 < r) (hs : 0 < s) :
    let n := s*r+1
    let b := s*r+(s-1)+2
    let A := binaryConeMatrix (s*r) (s-1) (indexedProduct adj r)
    CliqueOfSize adj (r+1) ↔
      ∃ (d : Jogo.Binary.Bits) (ts : List (Jogo.Binary.Term n)),
        Jogo.Binary.check A (n*n) d ts = true ∧
        d.length + (ts.map (fun t => n+t.coefficient.length)).sum ≤
          let w := (n*n+b)*(n*n)+1
          w+(n*n)*(n+w) := by
  dsimp only
  refine (structuredCliqueReduction adj sym r hr hs).trans
    ((binaryReindex _ _ _).trans (coneShortCheck _ _ ?_))
  intro i j
  have H := Jogo.Binary.fits (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j)
  rw [show (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j).length = s*r+(s-1)+2 by
    simp [binaryConeMatrix]] at H
  exact Nat.le_of_lt H

theorem structuredOutputSize (adj : Fin s → Fin s → Bool) (r : Nat) (hr : r ≤ s)
    (i j : Fin (s*r+1)) :
    (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j).length ≤ s*s+s+2 := by
  have := Nat.mul_le_mul_left s hr
  simp [binaryConeMatrix]
  omega

end Jogo.FCC
