import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # Corollaries 2.9 and 2.10 over a field

The common-denominator statements are in `BooleanQuadric.lean` and
`CutPolyhedra.lean`. This file states the same facts with coefficients in an
arbitrary field `K` of characteristic different from two, in particular for
`K = ℝ` (the polyhedra of the paper) and `K = ℚ`.

* The coordinate map and the covariance map are `K`-linear isomorphisms
  (`coordEquiv`, `covarianceEquiv`). A vector of `K^{E_{n+1}}` is a symmetric
  function on `Option V` with zero diagonal; `none` is the root `0`.
* Both maps send the generator `X_S` to the vertex `(x_S,y_S)`, respectively to
  the cut vector `δ(S)` with `0 ∉ S`, and transport every combination with the
  same list of coefficients (`corPoly_iff_cut`, `corCone_iff_cut`,
  `corPoly_iff_bqp`).

Combinations are lists of (support, coefficient) pairs. The bound `q` limits
the length of the list, which counts repeated supports separately. -/

namespace Jogo.FieldMaps

variable {K : Type*} [Field K]

/-! ## Generators, cut vectors and combinations -/

section Defs
variable {V : Type*}

/-- The correlation generator `X_S`. -/
def gen (S : V → Bool) (i j : V) : K := if S i && S j then 1 else 0

/-- The cut vector `δ(T)` of `K_{n+1}`, with `none` the root. -/
def delta (T : Option V → Bool) (u v : Option V) : K := if T u != T v then 1 else 0

/-- `Σ_k p_k f(S_k)` for a list of pairs `(S_k, p_k)`. -/
def comb {ι α β : Type*} (l : List (ι × K)) (f : ι → α → β → K) (a : α) (b : β) : K :=
  (l.map fun x => x.2 * f x.1 a b).sum

theorem comb_cons {ι α β : Type*} (x : ι × K) (l : List (ι × K)) (f : ι → α → β → K) (a : α) (b : β) :
    comb (x :: l) f a b = x.2 * f x.1 a b + comb l f a b := by
  simp [comb]

/-- The shore of `S ⊆ [n]` in `K_{n+1}`; it avoids the root. -/
def rooted (S : V → Bool) : Option V → Bool
  | none => false
  | some i => S i

/-- The representative shore of `δ(T)` avoiding the root. -/
def normalize (T : Option V → Bool) (i : V) : Bool := T (some i) != T none

theorem rooted_normalize (T : Option V → Bool) (u : Option V) :
    rooted (normalize T) u = (T u != T none) := by
  cases u <;> simp [rooted, normalize]

theorem delta_normalize (T : Option V → Bool) (u v : Option V) :
    (delta (rooted (normalize T)) u v : K) = delta T u v := by
  unfold delta
  rw [rooted_normalize, rooted_normalize]
  cases T u <;> cases T v <;> cases T none <;> simp

theorem rooted_nonzero (S : V → Bool) : (∃ u v, rooted S u ≠ rooted S v) ↔ ∃ i, S i = true := by
  constructor
  · rintro ⟨u, v, h⟩
    cases u with
    | none => cases v with
      | none => exact absurd rfl h
      | some j => exact ⟨j, by cases e : S j <;> simp_all [rooted]⟩
    | some i =>
      cases e : S i
      · cases v with
        | none => simp_all [rooted]
        | some j => exact ⟨j, by cases e' : S j <;> simp_all [rooted]⟩
      · exact ⟨i, e⟩
  · rintro ⟨i, hi⟩; exact ⟨some i, none, by simp [rooted, hi]⟩

theorem normalize_nonzero (T : Option V → Bool) (h : ∃ u v, T u ≠ T v) :
    ∃ i, normalize T i = true := by
  apply (rooted_nonzero _).mp
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v, ?_⟩
  rw [rooted_normalize, rooted_normalize]
  revert huv; cases T u <;> cases T v <;> cases T none <;> simp

end Defs

/-! ## The covariance map -/

section Covariance
variable {V : Type*}

/-- Eqs. (covariance-a)–(covariance-b); the diagonal of the result is zero. -/
def phi (A : V → V → K) : Option V → Option V → K
  | none, none => 0
  | none, some i => A i i
  | some i, none => A i i
  | some i, some j => A i i + A j j - 2 * A i j

/-- The inverse map of the proof of Corollary 2.10. -/
def psi [DecidableEq V] (z : Option V → Option V → K) (i j : V) : K :=
  if i = j then z none (some i) else (z none (some i) + z none (some j) - z (some i) (some j)) / 2

theorem phi_add (A B : V → V → K) (u v : Option V) :
    phi (fun i j => A i j + B i j) u v = phi A u v + phi B u v := by
  cases u <;> cases v <;> simp [phi] <;> ring

theorem phi_smul (c : K) (A : V → V → K) (u v : Option V) :
    phi (fun i j => c * A i j) u v = c * phi A u v := by
  cases u <;> cases v <;> simp [phi] <;> ring

/-- `Φ(X_S) = δ(S)` with `0 ∉ S`. -/
theorem phi_gen (S : V → Bool) (u v : Option V) :
    phi (gen S) u v = (delta (rooted S) u v : K) := by
  cases u with
  | none => cases v with
    | none => simp [phi, delta, rooted]
    | some j => cases h : S j <;> simp [phi, delta, rooted, gen, h]
  | some i => cases v with
    | none => cases h : S i <;> simp [phi, delta, rooted, gen, h]
    | some j => cases h : S i <;> cases h' : S j <;> simp [phi, delta, rooted, gen, h, h'] <;> ring

/-- Linearity on combinations: `Φ(Σ p_k X_{S_k}) = Σ p_k δ(S_k)`. -/
theorem phi_comb (l : List ((V → Bool) × K)) (u v : Option V) :
    phi (comb l gen) u v = comb (l.map fun x => (rooted x.1, x.2)) delta u v := by
  induction l with
  | nil =>
    have := phi_smul (0 : K) (fun _ _ : V => (0 : K)) u v
    simpa [comb] using this
  | cons x l ih =>
    have e : comb (x :: l) gen = fun i j => x.2 * gen x.1 i j + comb l gen i j := by
      funext i j; exact comb_cons x l gen i j
    rw [e, phi_add, phi_smul, ih, phi_gen, List.map_cons, comb_cons]

/-- `Φ` determines a matrix from its edge values. -/
theorem phi_injective (h2 : (2 : K) ≠ 0) (A B : V → V → K)
    (h : ∀ u v, u ≠ v → phi A u v = phi B u v) : A = B := by
  have diag (i : V) : A i i = B i i := by simpa [phi] using h none (some i) (by simp)
  funext i j
  by_cases hij : i = j
  · subst hij; exact diag i
  · have e := h (some i) (some j) (by simpa using hij)
    simp only [phi, diag i, diag j] at e
    have : 2 * A i j = 2 * B i j := by linear_combination -e
    exact mul_left_cancel₀ h2 this

theorem psi_phi [DecidableEq V] (h2 : (2 : K) ≠ 0) (A : V → V → K) : psi (phi A) = A := by
  funext i j
  unfold psi phi
  split
  · rename_i h; subst h; rfl
  · dsimp only; field_simp

theorem phi_psi [DecidableEq V] (h2 : (2 : K) ≠ 0) (z : Option V → Option V → K)
    (symm : ∀ u v, z u v = z v u) (u v : Option V) (huv : u ≠ v) : phi (psi z) u v = z u v := by
  cases u with
  | none => cases v with
    | none => exact absurd rfl huv
    | some j => simp [phi, psi]
  | some i => cases v with
    | none => simp [phi, psi, symm (some i) none]
    | some j =>
      have hij : i ≠ j := fun h => huv (h ▸ rfl)
      simp [phi, psi, hij]
      field_simp

/-- Symmetric matrices `𝕊^n`. -/
def symMatrices (K V : Type*) [Field K] : Submodule K (V → V → K) where
  carrier := {A | ∀ i j, A i j = A j i}
  add_mem' := by intro A B hA hB i j; simp [hA i j, hB i j]
  zero_mem' := by intro i j; rfl
  smul_mem' := by intro c A hA i j; simp [hA i j]

/-- `K^{E_{n+1}}` as symmetric functions on `Option V` with zero diagonal. -/
def edgeVectors (K V : Type*) [Field K] : Submodule K (Option V → Option V → K) where
  carrier := {z | (∀ u v, z u v = z v u) ∧ ∀ u, z u u = 0}
  add_mem' := by
    rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
    exact ⟨fun u v => by simp [hA u v, hB u v], fun u => by simp [dA u, dB u]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c A ⟨hA, dA⟩
    exact ⟨fun u v => by simp [hA u v], fun u => by simp [dA u]⟩

theorem phi_mem (A : V → V → K) (hA : ∀ i j, A i j = A j i) :
    (∀ u v, phi A u v = phi A v u) ∧ ∀ u, phi A u u = 0 := by
  constructor
  · intro u v; cases u <;> cases v <;> simp [phi, hA] <;> ring
  · intro u; cases u <;> simp [phi] <;> ring

theorem psi_symm [DecidableEq V] (z : Option V → Option V → K) (hz : ∀ u v, z u v = z v u)
    (i j : V) : psi z i j = psi z j i := by
  unfold psi
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h', hz (some i) (some j)]; ring

/-- The covariance map is a `K`-linear isomorphism `𝕊^n ≃ K^{E_{n+1}}`. -/
def covarianceEquiv [DecidableEq V] (h2 : (2 : K) ≠ 0) :
    symMatrices K V ≃ₗ[K] edgeVectors K V where
  toFun A := ⟨phi A.1, phi_mem A.1 A.2⟩
  invFun z := ⟨psi z.1, psi_symm z.1 z.2.1⟩
  map_add' A B := by
    apply Subtype.ext; funext u v
    exact phi_add A.1 B.1 u v
  map_smul' c A := by
    apply Subtype.ext; funext u v
    exact phi_smul c A.1 u v
  left_inv A := by
    apply Subtype.ext
    exact psi_phi h2 A.1
  right_inv z := by
    apply Subtype.ext; funext u v
    by_cases huv : u = v
    · subst huv
      simp only
      rw [(phi_mem _ (psi_symm z.1 z.2.1)).2 u, z.2.2 u]
    · exact phi_psi h2 z.1 z.2.1 u v huv

theorem covarianceEquiv_apply [DecidableEq V] (h2 : (2 : K) ≠ 0) (A : symMatrices K V) :
    (covarianceEquiv h2 A).1 = phi A.1 := rfl

/-! ### Transport of combinations -/

/-- `Γ ∈ ρ·COR_poly(n)` by at most `q` generators: `Γ = Σ p_k X_{S_k}` with
`p_k ≥ 0` and `Σ p_k = ρ`. For `ρ = 1` this is `COR_poly(n)`. -/
def CorScaled [LE K] (ρ : K) (Γ : V → V → K) (q : Nat) : Prop :=
  ∃ l : List ((V → Bool) × K), l.length ≤ q ∧ (∀ x ∈ l, 0 ≤ x.2) ∧
    (l.map Prod.snd).sum = ρ ∧ Γ = comb l gen

/-- `Γ ∈ COR_cone(n)` by at most `q` nonzero generators. -/
def CorCone [LE K] (Γ : V → V → K) (q : Nat) : Prop :=
  ∃ l : List ((V → Bool) × K), l.length ≤ q ∧ (∀ x ∈ l, 0 ≤ x.2 ∧ ∃ i, x.1 i = true) ∧
    Γ = comb l gen

/-- `z ∈ ρ·CUT_poly(n+1)` by at most `q` cut vectors (arbitrary shores). -/
def CutScaled [LE K] (ρ : K) (z : Option V → Option V → K) (q : Nat) : Prop :=
  ∃ l : List ((Option V → Bool) × K), l.length ≤ q ∧ (∀ x ∈ l, 0 ≤ x.2) ∧
    (l.map Prod.snd).sum = ρ ∧ ∀ u v, u ≠ v → z u v = comb l delta u v

/-- `z ∈ CUT_cone(n+1)` by at most `q` nonzero cut vectors. -/
def CutCone [LE K] (z : Option V → Option V → K) (q : Nat) : Prop :=
  ∃ l : List ((Option V → Bool) × K), l.length ≤ q ∧
    (∀ x ∈ l, 0 ≤ x.2 ∧ ∃ u v, x.1 u ≠ x.1 v) ∧ ∀ u v, u ≠ v → z u v = comb l delta u v

theorem comb_normalize (l : List ((Option V → Bool) × K)) (u v : Option V) :
    comb ((l.map fun x => (normalize x.1, x.2)).map fun x => (rooted x.1, x.2)) delta u v =
      comb l delta u v := by
  simp only [comb, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [delta_normalize]

/-- Corollary 2.10, convex and scaled form: `Γ ∈ ρ·COR_poly(n)` with at most
`q` generators iff `Φ(Γ) ∈ ρ·CUT_poly(n+1)` with at most `q` cut vectors,
with the same coefficients. -/
theorem corScaled_iff_cut [LE K] (h2 : (2 : K) ≠ 0) (ρ : K) (Γ : V → V → K) (q : Nat) :
    CorScaled ρ Γ q ↔ CutScaled ρ (phi Γ) q := by
  constructor
  · rintro ⟨l, hq, hp, hs, rfl⟩
    refine ⟨l.map fun x => (rooted x.1, x.2), by simpa using hq, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hp y hy
    · simpa [List.map_map, Function.comp_def] using hs
    · intro u v _; exact phi_comb l u v
  · rintro ⟨l, hq, hp, hs, hz⟩
    let l' := l.map fun x => (normalize x.1, x.2)
    refine ⟨l', by simpa [l'] using hq, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hp y hy
    · simpa [l', List.map_map, Function.comp_def] using hs
    · apply phi_injective h2
      intro u v huv
      rw [hz u v huv, phi_comb, comb_normalize]

theorem corPoly_iff_cut [LE K] (h2 : (2 : K) ≠ 0) (Γ : V → V → K) (q : Nat) :
    CorScaled 1 Γ q ↔ CutScaled 1 (phi Γ) q :=
  corScaled_iff_cut h2 1 Γ q

/-- Corollary 2.10, conic form: at most `q` nonzero generators iff at most `q`
nonzero cut vectors, with the same coefficients. -/
theorem corCone_iff_cut [LE K] (h2 : (2 : K) ≠ 0) (Γ : V → V → K) (q : Nat) :
    CorCone Γ q ↔ CutCone (phi Γ) q := by
  constructor
  · rintro ⟨l, hq, hp, rfl⟩
    refine ⟨l.map fun x => (rooted x.1, x.2), by simpa using hq, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hp y hy).1, (rooted_nonzero y.1).mpr (hp y hy).2⟩
    · intro u v _; exact phi_comb l u v
  · rintro ⟨l, hq, hp, hz⟩
    let l' := l.map fun x => (normalize x.1, x.2)
    refine ⟨l', by simpa [l'] using hq, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨(hp y hy).1, normalize_nonzero y.1 (hp y hy).2⟩
    · apply phi_injective h2
      intro u v huv
      rw [hz u v huv, phi_comb, comb_normalize]

/-- Every edge vector of `ℝ^{E_{n+1}}` in a cut polyhedron is `Φ` of a matrix. -/
theorem cutScaled_preimage [LE K] [DecidableEq V] (h2 : (2 : K) ≠ 0) (ρ : K)
    (z : Option V → Option V → K) (symm : ∀ u v, z u v = z v u) (q : Nat) :
    CutScaled ρ z q ↔ CorScaled ρ (psi z) q := by
  rw [corScaled_iff_cut h2]
  have e : ∀ u v, u ≠ v → phi (psi z) u v = z u v := phi_psi h2 z symm
  constructor
  · rintro ⟨l, hq, hp, hs, hz⟩
    exact ⟨l, hq, hp, hs, fun u v huv => (e u v huv).trans (hz u v huv)⟩
  · rintro ⟨l, hq, hp, hs, hz⟩
    exact ⟨l, hq, hp, hs, fun u v huv => (e u v huv).symm.trans (hz u v huv)⟩

theorem cutCone_preimage [LE K] [DecidableEq V] (h2 : (2 : K) ≠ 0)
    (z : Option V → Option V → K) (symm : ∀ u v, z u v = z v u) (q : Nat) :
    CutCone z q ↔ CorCone (psi z) q := by
  rw [corCone_iff_cut h2]
  have e : ∀ u v, u ≠ v → phi (psi z) u v = z u v := phi_psi h2 z symm
  constructor
  · rintro ⟨l, hq, hp, hz⟩
    exact ⟨l, hq, hp, fun u v huv => (e u v huv).trans (hz u v huv)⟩
  · rintro ⟨l, hq, hp, hz⟩
    exact ⟨l, hq, hp, fun u v huv => (e u v huv).symm.trans (hz u v huv)⟩

end Covariance

/-! ## The coordinate map of the Boolean quadric polytope -/

section BQP
variable {n : Nat}

/-- Index set of the coordinates `y_ij`, `1 ≤ i < j ≤ n`. -/
abbrev Pairs (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

/-- The coordinate map `x_i = Γ_ii`, `y_ij = Γ_ij` (`i < j`). -/
def coord (A : Fin n → Fin n → K) : (Fin n → K) × (Pairs n → K) :=
  (fun i => A i i, fun p => A p.1.1 p.1.2)

/-- The symmetric matrix with BQP coordinates `(x,y)`. -/
def coordInv (p : (Fin n → K) × (Pairs n → K)) (i j : Fin n) : K :=
  if i = j then p.1 i
  else if h : i < j then p.2 ⟨(i, j), h⟩
  else if h' : j < i then p.2 ⟨(j, i), h'⟩ else 0

theorem coordInv_symm (p : (Fin n → K) × (Pairs n → K)) (i j : Fin n) :
    coordInv p i j = coordInv p j i := by
  unfold coordInv
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    rcases lt_or_gt_of_ne h with hl | hl
    · simp [h, h', hl, not_lt.mpr hl.le]
    · simp [h, h', hl, not_lt.mpr hl.le]

/-- The vertex `(x_S, y_S)`. -/
def vertex (S : Fin n → Bool) : (Fin n → K) × (Pairs n → K) :=
  (fun i => if S i then 1 else 0, fun p => if S p.1.1 && S p.1.2 then 1 else 0)

theorem coord_gen (S : Fin n → Bool) : coord (gen S : Fin n → Fin n → K) = vertex S := by
  unfold coord vertex gen
  congr 1
  funext i; cases S i <;> simp

theorem vertex_injective (S S' : Fin n → Bool) (h : (vertex S : (Fin n → K) × (Pairs n → K)) = vertex S') :
    S = S' := by
  funext i
  have := congrFun (congrArg Prod.fst h) i
  unfold vertex at this
  cases h1 : S i <;> cases h2 : S' i <;> simp_all

/-- The coordinate map is a `K`-linear isomorphism between `𝕊^n` and
`K^n × K^{n(n-1)/2}`. -/
def coordEquiv : symMatrices K (Fin n) ≃ₗ[K] (Fin n → K) × (Pairs n → K) where
  toFun A := coord A.1
  invFun p := ⟨coordInv p, coordInv_symm p⟩
  map_add' A B := rfl
  map_smul' c A := rfl
  left_inv A := by
    apply Subtype.ext; funext i j
    show coordInv (coord A.1) i j = A.1 i j
    unfold coordInv coord
    by_cases h : i = j
    · subst h; simp
    · rcases lt_or_gt_of_ne h with hl | hl
      · simp [h, hl]
      · simp [h, hl, not_lt.mpr hl.le, A.2 j i]
  right_inv p := by
    ext i
    · simp [coord, coordInv]
    · obtain ⟨⟨i, j⟩, h⟩ := i
      have hne : i ≠ j := ne_of_lt h
      simp [coord, coordInv, hne, h]

/-- `(x,y) ∈ ρ·BQP(n)` by at most `q` vertices. -/
def BqpScaled [LE K] (ρ : K) (p : (Fin n → K) × (Pairs n → K)) (q : Nat) : Prop :=
  ∃ l : List ((Fin n → Bool) × K), l.length ≤ q ∧ (∀ x ∈ l, 0 ≤ x.2) ∧
    (l.map Prod.snd).sum = ρ ∧ p = (l.map fun x => x.2 • (vertex x.1 : (Fin n → K) × (Pairs n → K))).sum

theorem coord_comb (l : List ((Fin n → Bool) × K)) :
    coord (comb l gen) = (l.map fun x => x.2 • (vertex x.1 : (Fin n → K) × (Pairs n → K))).sum := by
  induction l with
  | nil => simp [coord, comb]; exact ⟨rfl, rfl⟩
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, ← coord_gen]
    have e : comb (x :: l) gen = fun i j => x.2 * gen x.1 i j + comb l gen i j := by
      funext i j; exact comb_cons x l gen i j
    rw [e]; rfl

/-- Corollary 2.9: a symmetric `Γ` lies in `ρ·COR_poly(n)` with at most `q`
generators iff its coordinates lie in `ρ·BQP(n)` with at most `q` vertices,
with the same coefficients. -/
theorem corScaled_iff_bqp [LE K] (ρ : K) (Γ : symMatrices K (Fin n)) (q : Nat) :
    CorScaled ρ Γ.1 q ↔ BqpScaled ρ (coordEquiv Γ) q := by
  constructor
  · rintro ⟨l, hq, hp, hs, he⟩
    refine ⟨l, hq, hp, hs, ?_⟩
    rw [← coord_comb, ← he]; rfl
  · rintro ⟨l, hq, hp, hs, he⟩
    refine ⟨l, hq, hp, hs, ?_⟩
    have hsym : ∀ i j, comb l gen i j = comb l gen j i := by
      intro i j; simp only [comb, gen, Bool.and_comm]
    have := congrArg (coordEquiv (K := K) (n := n)).symm
      (show coordEquiv Γ = coordEquiv ⟨comb l gen, hsym⟩ from he.trans (coord_comb l).symm)
    simp only [LinearEquiv.symm_apply_apply] at this
    exact congrArg Subtype.val this

end BQP

/-! ## The real polyhedra of the paper -/

theorem real_corPoly_iff_cut {V : Type*} (Γ : V → V → ℝ) (q : Nat) :
    CorScaled 1 Γ q ↔ CutScaled 1 (phi Γ) q := corPoly_iff_cut two_ne_zero Γ q

theorem real_corCone_iff_cut {V : Type*} (Γ : V → V → ℝ) (q : Nat) :
    CorCone Γ q ↔ CutCone (phi Γ) q := corCone_iff_cut two_ne_zero Γ q

theorem real_corScaled_iff_cut {V : Type*} (ρ : ℝ) (Γ : V → V → ℝ) (q : Nat) :
    CorScaled ρ Γ q ↔ CutScaled ρ (phi Γ) q := corScaled_iff_cut two_ne_zero ρ Γ q

theorem real_corPoly_iff_bqp {n : Nat} (Γ : symMatrices ℝ (Fin n)) (q : Nat) :
    CorScaled 1 Γ.1 q ↔ BqpScaled 1 (coordEquiv Γ) q := corScaled_iff_bqp 1 Γ q

end Jogo.FieldMaps
