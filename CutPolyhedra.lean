import BooleanQuadric

/-! # Corollary 2.10: the covariance map and the cut polyhedra

Vertices of `K_{n+1}` are `Option V`; `none` is the root `0` and `some i`
is the vertex `i ∈ [n]`. A vector of `ℝ^{E_{n+1}}` is a function
`z : Option V → Option V → Int`, whose coordinate on the edge `{u,v}` is read
at `z u v` with `u ≠ v`. Points are rational in common-denominator form:
the point is `z/B`. -/

namespace Jogo.Cut
open JogoDegree Jogo.Maps

variable {V : Type}

/-- The cut vector `δ(T)` of a shore `T ⊆ {0,1,…,n}`. -/
def delta (T : Option V → Bool) (u v : Option V) : Nat :=
  if T u != T v then 1 else 0

/-- A positive coefficient on the cut vector of an arbitrary shore. -/
structure Term (V : Type) where
  shore : Option V → Bool
  weight : Nat
  positive : 0 < weight

def value (t : Term V) (u v : Option V) : Nat :=
  if t.shore u != t.shore v then t.weight else 0

theorem value_eq (t : Term V) (u v : Option V) : value t u v = t.weight * delta t.shore u v := by
  unfold value delta; split <;> simp

/-- The cut vector of the term is nonzero. -/
def Nonzero (t : Term V) : Prop := ∃ u v, t.shore u ≠ t.shore v

/-- `z/B` is a convex combination of at most `q` cut vectors of `K_{n+1}`. -/
def PolyFeasible (z : Option V → Option V → Int) (B q : Nat) : Prop :=
  0 < B ∧ ∃ (d : Nat) (ts : List (Term V)), 0 < d ∧ ts.length ≤ q ∧
    total ts (fun t => t.weight) = d*B ∧
    ∀ u v, u ≠ v → (total ts (fun t => value t u v) : Int) = d * z u v

/-- `z` is a conic combination of at most `q` nonzero cut vectors of `K_{n+1}`. -/
def ConeFeasible (z : Option V → Option V → Int) (q : Nat) : Prop :=
  ∃ (d : Nat) (ts : List (Term V)), 0 < d ∧ ts.length ≤ q ∧ (∀ t ∈ ts, Nonzero t) ∧
    ∀ u v, u ≠ v → (total ts (fun t => value t u v) : Int) = d * z u v

/-- `z/D ∈ ρ·CUT_poly(n+1)` with `ρ = r/s`, by at most `q` cut vectors:
the point `(z/D)/ρ = (s·z)/(D·r)` lies in the cut polytope. -/
def ScaledFeasible (z : Option V → Option V → Int) (D r s q : Nat) : Prop :=
  PolyFeasible (fun u v => (s : Int) * z u v) (D*r) q

/-- `Γ = A/D ∈ ρ·COR_poly(n)` with `ρ = r/s`, by at most `q` generators. -/
def CorScaled (A : V → V → Nat) (D r s q : Nat) : Prop :=
  Polytope.Feasible (fun i j => s * A i j) (D*r) q

/-! ## The covariance map and its inverse -/

/-- Eqs. (covariance-a)–(covariance-b). The diagonal value `0` is never read. -/
def phi (A : V → V → Int) : Option V → Option V → Int
  | none, none => 0
  | none, some i => A i i
  | some i, none => A i i
  | some i, some j => A i i + A j j - 2 * A i j

/-- The covariance map on a nonnegative integer numerator matrix. -/
def natPhi (A : V → V → Nat) : Option V → Option V → Int :=
  phi (fun i j => (A i j : Int))

/-- Twice the inverse covariance map:
`2Γ_ii = 2 z_{0i}` and `2Γ_ij = z_{0i} + z_{0j} - z_{ij}` for `i ≠ j`. -/
def psi2 [DecidableEq V] (z : Option V → Option V → Int) (i j : V) : Int :=
  if i = j then 2 * z none (some i) else z none (some i) + z none (some j) - z (some i) (some j)

theorem psi2_phi [DecidableEq V] (A : V → V → Int) (i j : V) : psi2 (phi A) i j = 2 * A i j := by
  unfold psi2 phi
  by_cases h : i = j
  · subst h; simp
  · simp [h]; omega

theorem phi_psi2 [DecidableEq V] (z : Option V → Option V → Int) (symm : ∀ u v, z u v = z v u)
    (u v : Option V) (huv : u ≠ v) : phi (psi2 z) u v = 2 * z u v := by
  cases u with
  | none => cases v with
    | none => exact absurd rfl huv
    | some j => simp [phi, psi2]
  | some i => cases v with
    | none => simp [phi, psi2, symm (some i) none]
    | some j =>
      have hij : i ≠ j := fun h => huv (h ▸ rfl)
      have hji : j ≠ i := fun h => hij h.symm
      simp [phi, psi2, hij]; omega

/-- `Φ` determines the matrix from its values on edges. -/
theorem phi_injective (M N : V → V → Int)
    (h : ∀ u v, u ≠ v → phi M u v = phi N u v) : ∀ i j, M i j = N i j := by
  have diag (i : V) : M i i = N i i := by simpa [phi] using h none (some i) (by simp)
  intro i j
  by_cases hij : i = j
  · subst hij; exact diag i
  · have e := h (some i) (some j) (by simpa using hij)
    simp only [phi] at e
    have := diag i; have := diag j
    omega

theorem phi_add (A A' : V → V → Int) (u v : Option V) :
    phi (fun i j => A i j + A' i j) u v = phi A u v + phi A' u v := by
  cases u <;> cases v <;> simp [phi] <;> omega

theorem phi_smul (k : Int) (A : V → V → Int) (u v : Option V) :
    phi (fun i j => k * A i j) u v = k * phi A u v := by
  cases u <;> cases v <;> simp [phi, Int.mul_add, Int.mul_sub, Int.mul_left_comm]

theorem psi2_smul [DecidableEq V] (k : Int) (z : Option V → Option V → Int) (i j : V) :
    psi2 (fun u v => k * z u v) i j = k * psi2 z i j := by
  unfold psi2; split <;> simp [Int.mul_add, Int.mul_sub, Int.mul_left_comm]

/-- `psi2` reads only edge coordinates. -/
theorem psi2_congr [DecidableEq V] (z z' : Option V → Option V → Int) (h : ∀ u v, u ≠ v → z u v = z' u v)
    (i j : V) : psi2 z i j = psi2 z' i j := by
  unfold psi2
  split
  · rw [h none (some i) (by simp)]
  · rename_i hij
    rw [h none (some i) (by simp), h none (some j) (by simp),
      h (some i) (some j) (by simpa using hij)]

/-! ## Generators and cut vectors -/

/-- The shore of `S ⊆ [n]` in `K_{n+1}`; it never contains the root. -/
def rooted (S : V → Bool) : Option V → Bool
  | none => false
  | some i => S i

/-- The correlation generator `X_S` as an integer matrix. -/
def gen (S : V → Bool) (i j : V) : Int := if S i && S j then 1 else 0

/-- `Φ(X_S) = δ(S)` with `0 ∉ S`. -/
theorem phi_gen (S : V → Bool) (u v : Option V) :
    phi (gen S) u v = delta (rooted S) u v := by
  cases u with
  | none => cases v with
    | none => simp [phi, delta, rooted]
    | some j => cases h : S j <;> simp [phi, delta, rooted, gen, h]
  | some i => cases v with
    | none => cases h : S i <;> simp [phi, delta, rooted, gen, h]
    | some j => cases h : S i <;> cases h' : S j <;> simp [phi, delta, rooted, gen, h, h']

/-- `S` and its complement have the same cut vector. -/
theorem delta_compl (T : Option V → Bool) : delta (fun u => !T u) = delta T := by
  funext u v; unfold delta
  have : ((!T u) != !T v) = (T u != T v) := by cases T u <;> cases T v <;> rfl
  simp only [this]

/-- Two shores give the same cut vector exactly when they are equal or complementary. -/
theorem delta_eq_iff (T T' : Option V → Bool) :
    delta T = delta T' ↔ T' = T ∨ T' = (fun u => !T u) := by
  constructor
  · intro h
    have root (u : Option V) : (T u != T none) = (T' u != T' none) := by
      have := congrFun (congrFun h u) none
      unfold delta at this
      revert this; cases T u <;> cases T none <;> cases T' u <;> cases T' none <;> simp
    cases e : (T none == T' none)
    · right; funext u
      have := root u
      revert this e; cases T u <;> cases T none <;> cases T' u <;> cases T' none <;> simp
    · left; funext u
      have := root u
      revert this e; cases T u <;> cases T none <;> cases T' u <;> cases T' none <;> simp
  · rintro (h | h) <;> subst h
    · rfl
    · exact (delta_compl T).symm

/-- Every cut vector has a unique representative shore not containing the root. -/
theorem unique_rooted (T : Option V → Bool) :
    ∃ S : V → Bool, delta (rooted S) = delta T ∧
      ∀ S' : V → Bool, delta (rooted S') = delta T → S' = S := by
  refine ⟨fun i => T (some i) != T none, ?_, ?_⟩
  · funext u v
    unfold delta rooted
    cases u <;> cases v <;> simp <;> cases T none <;> simp
  · intro S' h'
    have h : delta (rooted fun i => T (some i) != T none) = delta T := by
      funext u v
      unfold delta rooted
      cases u <;> cases v <;> simp <;> cases T none <;> simp
    rcases (delta_eq_iff _ _).mp (h'.trans h.symm) with e | e
    · funext i; exact (congrFun e (some i)).symm
    · have := congrFun e none; simp [rooted] at this

/-- The vertex map `S ↦ δ(S)` with `0 ∉ S` is injective. -/
theorem rooted_injective (S S' : V → Bool) (h : delta (rooted S) = delta (rooted S')) :
    S = S' := by
  obtain ⟨R, _, uniq⟩ := unique_rooted (rooted S')
  exact (uniq S h).trans (uniq S' rfl).symm

/-- A cut vector is nonzero exactly when its rooted shore is nonempty. -/
theorem rooted_nonzero (S : V → Bool) : (∃ u v, rooted S u ≠ rooted S v) ↔ ∃ i, S i = true := by
  constructor
  · rintro ⟨u, v, h⟩
    cases u <;> cases v
    · exact absurd rfl h
    · rename_i j; exact ⟨j, by cases e : S j <;> simp_all [rooted]⟩
    · rename_i i; exact ⟨i, by cases e : S i <;> simp_all [rooted]⟩
    · rename_i i j
      cases e : S i
      · exact ⟨j, by cases e' : S j <;> simp_all [rooted]⟩
      · exact ⟨i, e⟩
  · rintro ⟨i, hi⟩; exact ⟨some i, none, by simp [rooted, hi]⟩

/-! ## Transport of terms -/

/-- `X_S ↦ δ(S)` with the same coefficient. -/
def lift (t : Polytope.Term V) : Term V := ⟨rooted t.member, t.weight, t.positive⟩

/-- Replace a shore by the one of `δ(T)`'s two shores that avoids the root. -/
def normalize (t : Term V) : Polytope.Term V :=
  ⟨⟨fun i => t.shore (some i) != t.shore none, t.weight⟩, t.positive⟩

theorem lift_value (t : Polytope.Term V) (u v : Option V) :
    (value (lift t) u v : Int) = phi (fun i j => (Polytope.value t i j : Int)) u v := by
  have h := phi_smul (t.weight : Int) (gen t.member) u v
  have e : (fun i j => (t.weight : Int) * gen t.member i j) =
      (fun i j => (Polytope.value t i j : Int)) := by
    funext i j; unfold gen Polytope.value; split <;> simp
  rw [e, phi_gen] at h
  rw [h, value_eq]; simp [lift]

theorem normalize_value (t : Term V) (u v : Option V) :
    value (lift (normalize t)) u v = value t u v := by
  unfold value lift normalize rooted
  cases u <;> cases v <;> simp <;> cases t.shore none <;> simp

/-- Linearity of `Φ` over a list of terms: the lifted list has the image under
`Φ` of the matrix of the original list as its edge values. -/
theorem lift_total (ts : List (Polytope.Term V)) (u v : Option V) :
    (total (ts.map lift) (fun c => value c u v) : Int) =
      phi (fun i j => (total ts (fun t => Polytope.value t i j) : Int)) u v := by
  induction ts with
  | nil =>
    have : (fun (i j : V) => ((total ([] : List (Polytope.Term V))
        (fun t => Polytope.value t i j) : Nat) : Int)) = fun i j => 0 * (0 : Int) := by
      funext i j; simp [total]
    rw [this, phi_smul]; simp [total]
  | cons t ts ih =>
    rw [List.map_cons, total_cons]
    have e : (fun (i j : V) => ((total (t :: ts) (fun t => Polytope.value t i j) : Nat) : Int)) =
        fun i j => (Polytope.value t i j : Int) + (total ts (fun t => Polytope.value t i j) : Int) := by
      funext i j; rw [total_cons]; push_cast; rfl
    rw [e, phi_add, ← ih, ← lift_value]; push_cast; rfl

/-- Coefficient preservation: a list of weighted correlation generators
represents `d·A` exactly when the same weights on the corresponding cut
vectors represent `d·Φ(A)`. -/
theorem lift_equations (ts : List (Polytope.Term V)) (d : Nat) (A : V → V → Nat) :
    (∀ i j, total ts (fun t => Polytope.value t i j) = d * A i j) ↔
      ∀ u v, u ≠ v → (total (ts.map lift) (fun c => value c u v) : Int) = d * natPhi A u v := by
  constructor
  · intro h u v _
    rw [lift_total, natPhi, ← phi_smul]
    congr; funext i j; rw [h]; push_cast; rfl
  · intro h i j
    have key := phi_injective (fun i j => (total ts (fun t => Polytope.value t i j) : Int))
      (fun i j => (d : Int) * A i j) (fun u v huv => by rw [← lift_total, h u v huv, natPhi, phi_smul])
      i j
    simp only at key
    exact_mod_cast key

theorem normalize_total (cs : List (Term V)) (u v : Option V) :
    total ((cs.map normalize).map lift) (fun c => value c u v) = total cs (fun c => value c u v) := by
  rw [List.map_map, total_map]; exact total_congr _ _ _ (fun c => normalize_value c u v)

/-! ## Corollary 2.10 -/

/-- `Γ = A/B ∈ COR_poly(n)` by at most `q` generators iff
`Φ(Γ) ∈ CUT_poly(n+1)` by at most `q` cut vectors. -/
theorem polyIff (A : V → V → Nat) (B q : Nat) :
    Polytope.Feasible A B q ↔ PolyFeasible (natPhi A) B q := by
  constructor
  · rintro ⟨hB, d, ts, hd, hq, hm, eqn⟩
    refine ⟨hB, d, ts.map lift, hd, by simpa using hq, ?_, (lift_equations ts d A).mp eqn⟩
    rw [total_map]; exact hm
  · rintro ⟨hB, d, cs, hd, hq, hm, eqn⟩
    refine ⟨hB, d, cs.map normalize, hd, by simpa using hq, ?_, ?_⟩
    · rw [total_map]; exact hm
    · apply (lift_equations _ d A).mpr
      intro u v huv
      rw [normalize_total]; exact eqn u v huv

/-- The lifted generator is a nonzero cut vector. -/
def liftGen (g : Generator V) : Term V := lift (Polytope.fromCone g)

theorem liftGen_nonzero (g : Generator V) : Nonzero (liftGen g) := by
  obtain ⟨i, hi⟩ := g.nonempty
  exact ⟨some i, none, by simp [liftGen, lift, Polytope.fromCone, rooted, hi]⟩

theorem rooted_normalize (t : Term V) (u : Option V) :
    rooted (normalize t).member u = (t.shore u != t.shore none) := by
  cases u <;> simp [rooted, normalize]

theorem normalize_nonempty (t : Term V) (h : Nonzero t) : ∃ i, (normalize t).member i := by
  apply (rooted_nonzero _).mp
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v, ?_⟩
  rw [rooted_normalize, rooted_normalize]
  revert huv; cases t.shore u <;> cases t.shore v <;> cases t.shore none <;> simp

/-- The normalized shore of a nonzero cut is a nonempty generator. -/
def normGen (t : Term V) (h : Nonzero t) : Generator V :=
  ⟨(normalize t).toRow, t.positive, normalize_nonempty t h⟩

theorem normalizeGens (cs : List (Term V)) (h : ∀ t ∈ cs, Nonzero t) :
    ∃ gs : List (Generator V), gs.length = cs.length ∧
      gs.map Polytope.fromCone = cs.map normalize := by
  induction cs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨gs, hl, hm⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    refine ⟨normGen c (h c (by simp)) :: gs, by simp [hl], ?_⟩
    rw [List.map_cons, List.map_cons, hm]; rfl

/-- A conic decomposition into `q` nonempty generators maps to one into `q`
nonzero cut vectors with the same coefficients, and conversely. -/
theorem coneIff (A : V → V → Nat) (q : Nat) :
    Verifier.Feasible A q ↔ ConeFeasible (natPhi A) q := by
  constructor
  · rintro ⟨d, gs, hd, hq, eqn⟩
    refine ⟨d, gs.map liftGen, hd, by simpa using hq, ?_, ?_⟩
    · intro c hc
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hc
      exact liftGen_nonzero g
    · have h := (lift_equations (gs.map Polytope.fromCone) d A).mp (by
        intro i j; rw [total_map]; exact eqn i j)
      intro u v huv
      have := h u v huv
      rwa [List.map_map] at this
  · rintro ⟨d, cs, hd, hq, hnz, eqn⟩
    obtain ⟨gs, hl, hm⟩ := normalizeGens cs hnz
    refine ⟨d, gs, hd, by omega, ?_⟩
    have h := (lift_equations (cs.map normalize) d A).mpr (by
      intro u v huv; rw [normalize_total]; exact eqn u v huv)
    intro i j
    have := h i j
    rw [← hm, total_map] at this
    exact this

/-- Scaled polytopes: `Γ ∈ ρ·COR_poly(n)` iff `Φ(Γ) ∈ ρ·CUT_poly(n+1)`,
for `Γ = A/D` and `ρ = r/s`, with the same number of generators. -/
theorem scaledIff (A : V → V → Nat) (D r s q : Nat) :
    CorScaled A D r s q ↔ ScaledFeasible (natPhi A) D r s q := by
  unfold CorScaled ScaledFeasible
  have e : natPhi (fun i j => s * A i j) = fun u v => (s : Int) * natPhi A u v := by
    funext u v
    rw [natPhi, natPhi, ← phi_smul]
    congr
  rw [polyIff, e]

theorem polyMembership (A : V → V → Nat) (B : Nat) :
    (∃ q, Polytope.Feasible A B q) ↔ ∃ q, PolyFeasible (natPhi A) B q :=
  exists_congr fun q => polyIff A B q

theorem coneMembership (A : V → V → Nat) :
    (∃ q, Verifier.Feasible A q) ↔ ∃ q, ConeFeasible (natPhi A) q :=
  exists_congr fun q => coneIff A q

theorem scaledMembership (A : V → V → Nat) (D r s : Nat) :
    (∃ q, CorScaled A D r s q) ↔ ∃ q, ScaledFeasible (natPhi A) D r s q :=
  exists_congr fun q => scaledIff A D r s q

/-! ## Surjectivity: every rational point of `ℝ^{E_{n+1}}` -/

private theorem nonneg_of_mul (d : Nat) (hd : 0 < d) (x : Int) (M : Nat)
    (h : 2 * (M : Int) = d * x) : 0 ≤ x := by
  have h1 : (d : Int) * 0 ≤ d * x := by rw [← h]; omega
  exact Int.le_of_mul_le_mul_left h1 (by omega)

/-- Double every coefficient. -/
def dbl (t : Polytope.Term V) : Polytope.Term V :=
  ⟨⟨t.member, 2 * t.weight⟩, Nat.mul_pos (by decide) t.positive⟩

theorem dbl_value (t : Polytope.Term V) (i j : V) :
    Polytope.value (dbl t) i j = 2 * Polytope.value t i j := by
  unfold Polytope.value dbl; split <;> simp

/-- Inverse map with convex combinations. For a symmetric integer edge vector
`z` and denominator `B`, `z/B ∈ CUT_poly(n+1)` by at most `q` cut vectors iff
the matrix `Γ = Φ⁻¹(z/B) = psi2(z)/(2B)` is nonnegative and lies in
`COR_poly(n)` by at most `q` generators. -/
theorem polyInverse [DecidableEq V] (z : Option V → Option V → Int)
    (symm : ∀ u v, z u v = z v u) (B q : Nat) :
    PolyFeasible z B q ↔
      (∀ i j, 0 ≤ psi2 z i j) ∧ Polytope.Feasible (fun i j => (psi2 z i j).toNat) (2*B) q := by
  constructor
  · rintro ⟨hB, d, cs, hd, hq, hm, eqn⟩
    let ts := cs.map normalize
    have hphi : ∀ u v, u ≠ v →
        phi (fun i j => (total ts (fun t => Polytope.value t i j) : Int)) u v = d * z u v := by
      intro u v huv; rw [← lift_total, normalize_total]; exact eqn u v huv
    have two (i j : V) : 2 * (total ts (fun t => Polytope.value t i j) : Int) = d * psi2 z i j := by
      have h := psi2_phi (fun i j => ((total ts (fun t => Polytope.value t i j) : Nat) : Int)) i j
      rw [psi2_congr _ (fun u v => (d : Int) * z u v) hphi, psi2_smul] at h
      exact h.symm
    have nonneg (i j : V) : 0 ≤ psi2 z i j := nonneg_of_mul d hd _ _ (two i j)
    refine ⟨nonneg, by omega, d, ts.map dbl, hd, by simpa [ts] using hq, ?_, ?_⟩
    · rw [total_map, total_congr ts (fun x => (dbl x).weight) (fun t => 2 * t.weight) (fun _ => rfl), total_mul]
      have hm' : total cs (fun x => (normalize x).weight) = d*B := hm
      simp only [ts]; rw [total_map, hm', Nat.mul_left_comm]
    · intro i j
      rw [total_map, total_congr _ _ _ (fun t => dbl_value t i j), total_mul]
      have := two i j
      rw [← Int.toNat_of_nonneg (nonneg i j)] at this
      exact_mod_cast this
  · rintro ⟨nonneg, hB, d, ts, hd, hq, hm, eqn⟩
    refine ⟨by omega, 2*d, ts.map lift, by omega, by simpa using hq, ?_, ?_⟩
    · rw [total_map]; simp only [lift]; rw [hm, Nat.mul_left_comm, Nat.mul_assoc]
    · intro u v huv
      rw [lift_total]
      have e : (fun i j => (total ts (fun t => Polytope.value t i j) : Int)) =
          fun i j => (d : Int) * psi2 z i j := by
        funext i j; rw [eqn i j]; push_cast; rw [Int.toNat_of_nonneg (nonneg i j)]
      rw [e, phi_smul, phi_psi2 z symm u v huv]; push_cast
      rw [Int.mul_assoc, Int.mul_left_comm]

/-- Double every generator coefficient. -/
def dblGen (g : Generator V) : Generator V :=
  ⟨⟨g.member, 2 * g.weight⟩, Nat.mul_pos (by decide) g.positive, g.nonempty⟩

/-- Inverse map with conic combinations of nonzero cut vectors. -/
theorem coneInverse [DecidableEq V] (z : Option V → Option V → Int)
    (symm : ∀ u v, z u v = z v u) (q : Nat) :
    ConeFeasible z q ↔
      (∀ i j, 0 ≤ psi2 z i j) ∧ Verifier.Feasible (fun i j => (psi2 z i j).toNat) q := by
  constructor
  · rintro ⟨d, cs, hd, hq, hnz, eqn⟩
    obtain ⟨gs, hl, hmap⟩ := normalizeGens cs hnz
    have hphi : ∀ u v, u ≠ v →
        phi (fun i j => (total gs (fun g => g.value i j) : Int)) u v = d * z u v := by
      intro u v huv
      have e : (fun i j => (total gs (fun g => g.value i j) : Int)) =
          fun i j => (total (cs.map normalize) (fun t => Polytope.value t i j) : Int) := by
        funext i j; rw [← hmap, total_map]; rfl
      rw [e, ← lift_total, normalize_total]; exact eqn u v huv
    have two (i j : V) : 2 * (total gs (fun g => g.value i j) : Int) = d * psi2 z i j := by
      have h := psi2_phi (fun i j => ((total gs (fun g => g.value i j) : Nat) : Int)) i j
      rw [psi2_congr _ (fun u v => (d : Int) * z u v) hphi, psi2_smul] at h
      exact h.symm
    have nonneg (i j : V) : 0 ≤ psi2 z i j := nonneg_of_mul d hd _ _ (two i j)
    refine ⟨nonneg, d, gs.map dblGen, hd, by simp; omega, ?_⟩
    intro i j
    rw [total_map, total_congr _ _ (fun g => 2 * g.value i j)
      (fun g => by unfold Generator.value dblGen; cases h1 : g.member i <;> cases h2 : g.member j <;> simp [h1, h2]), total_mul]
    have := two i j
    rw [← Int.toNat_of_nonneg (nonneg i j)] at this
    exact_mod_cast this
  · rintro ⟨nonneg, d, gs, hd, hq, eqn⟩
    refine ⟨2*d, gs.map liftGen, by omega, by simpa using hq, ?_, ?_⟩
    · intro c hc
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hc
      exact liftGen_nonzero g
    · intro u v huv
      have h1 := lift_total (gs.map Polytope.fromCone) u v
      rw [List.map_map] at h1
      change (total (gs.map liftGen) (fun c => value c u v) : Int) = _ at h1
      rw [h1]
      have e : (fun i j => (total (gs.map Polytope.fromCone) (fun t => Polytope.value t i j) : Int)) =
          fun i j => (d : Int) * psi2 z i j := by
        funext i j; rw [total_map]
        change ((total gs (fun g => g.value i j) : Nat) : Int) = _
        rw [eqn i j]; push_cast; rw [Int.toNat_of_nonneg (nonneg i j)]
      rw [e, phi_smul, phi_psi2 z symm u v huv]; push_cast
      rw [Int.mul_assoc, Int.mul_left_comm]

end Jogo.Cut
