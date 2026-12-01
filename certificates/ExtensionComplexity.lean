import Mathlib

/-!
# Theorem 3.4: extension complexity of the correlation cone

We formalize `thm:cone-extension-complexity` of the paper

  2^{cn} ≤ xc(COR_cone(n)) ≤ 2^n - 1   for n ≥ n₀,

over the reals.  The lower bound rests on the theorem of Kaibel and Weltge that
xc(COR_poly(n)) = 2^{Ω(n)}; it is *not* proved here but enters as the explicit
hypothesis `KaibelWeltge`.  The formal result is therefore
"Kaibel–Weltge ⇒ Theorem 3.4".

## Extended formulations

For a real vector space `E` (below always `Matrix (Fin n) (Fin n) ℝ = ℝ^{n×n}`),
an extended formulation of `P ⊆ E` with `m` inequalities is a polyhedron

  Q = {(x, y) ∈ E × ℝ^k : A_j (x, y) = a_j (j < e),  B_i (x, y) ≤ b_i (i < m)}

with linear functionals `A_j, B_i` such that `P` is the projection of `Q` onto `E`.
Equations are free; only inequalities are counted.  `xc P` is the least such `m`
(`sInf`, with the convention `sInf ∅ = 0`, which never matters below because every
set we consider has an extended formulation).
-/

namespace Jogo.XC

open Matrix

/-! ## Polyhedra, extended formulations, extension complexity -/

section EF

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The polyhedron `{z | A j z = a j for all j, B i z ≤ b i for all i}` in `E × Y`. -/
def polyhedron {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {ιe ιi : Type*}
    (A : ιe → (E × Y) →ₗ[ℝ] ℝ) (a : ιe → ℝ) (B : ιi → (E × Y) →ₗ[ℝ] ℝ) (b : ιi → ℝ) :
    Set (E × Y) :=
  {z | (∀ j, A j z = a j) ∧ ∀ i, B i z ≤ b i}

/-- `P` has an extended formulation with (exactly) `m` linear inequalities and finitely
many linear equations, in `k` auxiliary real variables. -/
def HasEF (P : Set E) (m : ℕ) : Prop :=
  ∃ (k e : ℕ) (A : Fin e → (E × (Fin k → ℝ)) →ₗ[ℝ] ℝ) (a : Fin e → ℝ)
    (B : Fin m → (E × (Fin k → ℝ)) →ₗ[ℝ] ℝ) (b : Fin m → ℝ),
    P = Prod.fst '' polyhedron A a B b

/-- Extension complexity: the minimum number of inequalities in an extended formulation. -/
noncomputable def xc (P : Set E) : ℕ := sInf {m | HasEF P m}

theorem xc_le {P : Set E} {m : ℕ} (h : HasEF P m) : xc P ≤ m := Nat.sInf_le h

theorem hasEF_xc {P : Set E} {m : ℕ} (h : HasEF P m) : HasEF P (xc P) :=
  Nat.sInf_mem (s := {m | HasEF P m}) ⟨m, h⟩

/-- Any finite-dimensional auxiliary space and any finite index types may be used. -/
theorem HasEF.of_fintype {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {ιe ιi : Type*} [Fintype ιe] [Fintype ιi]
    (A : ιe → (E × Y) →ₗ[ℝ] ℝ) (a : ιe → ℝ) (B : ιi → (E × Y) →ₗ[ℝ] ℝ) (b : ιi → ℝ)
    {P : Set E} (hP : P = Prod.fst '' polyhedron A a B b) :
    HasEF P (Fintype.card ιi) := by
  classical
  let g : Y ≃ₗ[ℝ] (Fin (Module.finrank ℝ Y) → ℝ) := (Module.finBasis ℝ Y).equivFun
  let T : (E × (Fin (Module.finrank ℝ Y) → ℝ)) →ₗ[ℝ] (E × Y) :=
    LinearMap.prodMap LinearMap.id (g.symm : (Fin (Module.finrank ℝ Y) → ℝ) →ₗ[ℝ] Y)
  have hT : ∀ x w, T (x, w) = (x, g.symm w) := fun _ _ => rfl
  let eE := Fintype.equivFin ιe
  let eI := Fintype.equivFin ιi
  refine ⟨Module.finrank ℝ Y, Fintype.card ιe, fun j => (A (eE.symm j)).comp T,
    fun j => a (eE.symm j), fun i => (B (eI.symm i)).comp T, fun i => b (eI.symm i), ?_⟩
  rw [hP]
  ext x
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hA, hB⟩, rfl⟩
    refine ⟨(x', g y), ⟨fun j => ?_, fun i => ?_⟩, rfl⟩
    · simpa only [LinearMap.comp_apply, hT, LinearEquiv.symm_apply_apply] using hA (eE.symm j)
    · simpa only [LinearMap.comp_apply, hT, LinearEquiv.symm_apply_apply] using hB (eI.symm i)
  · rintro ⟨⟨x', w⟩, ⟨hA, hB⟩, rfl⟩
    refine ⟨(x', g.symm w), ⟨fun j => ?_, fun i => ?_⟩, rfl⟩
    · simpa only [LinearMap.comp_apply, hT, Equiv.symm_apply_apply] using hA (eE j)
    · simpa only [LinearMap.comp_apply, hT, Equiv.symm_apply_apply] using hB (eI i)

/-- Step (c): intersecting with an affine subspace given by finitely many linear equations
keeps the number of inequalities. -/
theorem HasEF.inter_eqns {P : Set E} {m : ℕ} (h : HasEF P m) {ι : Type*} [Fintype ι]
    (ℓ : ι → E →ₗ[ℝ] ℝ) (β : ι → ℝ) :
    HasEF (P ∩ {x | ∀ i, ℓ i x = β i}) m := by
  obtain ⟨k, e, A, a, B, b, rfl⟩ := h
  let A' : Fin e ⊕ ι → (E × (Fin k → ℝ)) →ₗ[ℝ] ℝ :=
    Sum.elim A (fun i => (ℓ i).comp (LinearMap.fst ℝ E (Fin k → ℝ)))
  let a' : Fin e ⊕ ι → ℝ := Sum.elim a β
  have hset : Prod.fst '' polyhedron A a B b ∩ {x | ∀ i, ℓ i x = β i} =
      Prod.fst '' polyhedron A' a' B b := by
    ext x
    constructor
    · rintro ⟨⟨⟨x', y⟩, ⟨hA, hB⟩, rfl⟩, hl⟩
      refine ⟨(x', y), ⟨?_, hB⟩, rfl⟩
      rintro (j | i)
      · exact hA j
      · exact hl i
    · rintro ⟨⟨x', y⟩, ⟨hA, hB⟩, rfl⟩
      exact ⟨⟨(x', y), ⟨fun j => hA (Sum.inl j), hB⟩, rfl⟩, fun i => hA (Sum.inr i)⟩
  have key := HasEF.of_fintype A' a' B b hset
  rwa [Fintype.card_fin] at key

/-- An affine map between modules is its linear part plus its value at `0`. -/
theorem affine_decomp {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (x : E) :
    f x = f.linear x + f 0 := by
  have h := f.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  exact h

/-- Step (d), backward: extended formulations pull back along affine maps
(preimage), with the same number of inequalities. -/
theorem HasEF.preimage {F : Type*} [AddCommGroup F] [Module ℝ F] {S : Set F} {m : ℕ}
    (h : HasEF S m) (f : E →ᵃ[ℝ] F) : HasEF (f ⁻¹' S) m := by
  obtain ⟨k, e, A, a, B, b, rfl⟩ := h
  let T : (E × (Fin k → ℝ)) →ₗ[ℝ] (F × (Fin k → ℝ)) := LinearMap.prodMap f.linear LinearMap.id
  have hT : ∀ (L : (F × (Fin k → ℝ)) →ₗ[ℝ] ℝ) (x : E) (y : Fin k → ℝ),
      L (f x, y) = L.comp T (x, y) + L (f 0, 0) := by
    intro L x y
    rw [LinearMap.comp_apply, ← map_add]
    congr 1
    show (f x, y) = (f.linear x + f 0, y + 0)
    rw [affine_decomp f x, add_zero]
  refine ⟨k, e, fun j => (A j).comp T, fun j => a j - A j (f 0, 0),
    fun i => (B i).comp T, fun i => b i - B i (f 0, 0), ?_⟩
  ext x
  constructor
  · rintro ⟨⟨x', y⟩, ⟨hA, hB⟩, hx⟩
    simp only at hx
    subst hx
    refine ⟨(x, y), ⟨fun j => ?_, fun i => ?_⟩, rfl⟩
    · have := hA j
      rw [hT] at this
      show (A j).comp T (x, y) = a j - A j (f 0, 0)
      linarith
    · have := hB i
      rw [hT] at this
      show (B i).comp T (x, y) ≤ b i - B i (f 0, 0)
      linarith
  · rintro ⟨⟨x', y⟩, ⟨hA, hB⟩, rfl⟩
    refine ⟨(f x', y), ⟨fun j => ?_, fun i => ?_⟩, rfl⟩
    · have := hA j
      show A j (f x', y) = a j
      rw [hT]
      change (A j).comp T (x', y) = a j - A j (f 0, 0) at this
      linarith
    · have := hB i
      show B i (f x', y) ≤ b i
      rw [hT]
      change (B i).comp T (x', y) ≤ b i - B i (f 0, 0) at this
      linarith

/-- Step (d), forward: extended formulations push forward along affine maps
between finite-dimensional spaces, with the same number of inequalities. -/
theorem HasEF.image [FiniteDimensional ℝ E] {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] {P : Set E} {m : ℕ} (h : HasEF P m) (f : E →ᵃ[ℝ] F) :
    HasEF (f '' P) m := by
  classical
  obtain ⟨k, e, A, a, B, b, rfl⟩ := h
  let bF := Module.finBasis ℝ F
  let π2 : (F × (E × (Fin k → ℝ))) →ₗ[ℝ] (E × (Fin k → ℝ)) :=
    LinearMap.snd ℝ F (E × (Fin k → ℝ))
  let D : (F × (E × (Fin k → ℝ))) →ₗ[ℝ] F :=
    LinearMap.fst ℝ F (E × (Fin k → ℝ)) -
      f.linear.comp ((LinearMap.fst ℝ E (Fin k → ℝ)).comp π2)
  have hD : ∀ z x y, D (z, (x, y)) = z - f.linear x := fun _ _ _ => rfl
  let A' : Fin e ⊕ Fin (Module.finrank ℝ F) → (F × (E × (Fin k → ℝ))) →ₗ[ℝ] ℝ :=
    Sum.elim (fun j => (A j).comp π2) (fun i => (bF.coord i).comp D)
  let a' : Fin e ⊕ Fin (Module.finrank ℝ F) → ℝ := Sum.elim a (fun i => bF.coord i (f 0))
  let B' : Fin m → (F × (E × (Fin k → ℝ))) →ₗ[ℝ] ℝ := fun i => (B i).comp π2
  have hset : f '' (Prod.fst '' polyhedron A a B b) = Prod.fst '' polyhedron A' a' B' b := by
    ext z
    constructor
    · rintro ⟨x, ⟨⟨x', y⟩, ⟨hA, hB⟩, rfl⟩, rfl⟩
      refine ⟨(f x', (x', y)), ⟨?_, fun i => hB i⟩, rfl⟩
      rintro (j | i)
      · exact hA j
      · show bF.coord i (D (f x', (x', y))) = bF.coord i (f 0)
        rw [hD, affine_decomp f x', add_sub_cancel_left]
    · rintro ⟨⟨z', x', y⟩, ⟨hA, hB⟩, rfl⟩
      refine ⟨x', ⟨(x', y), ⟨fun j => hA (Sum.inl j), fun i => hB i⟩, rfl⟩, ?_⟩
      have h1 : z' - f.linear x' = f 0 := by
        apply bF.ext_elem
        intro i
        have := hA (Sum.inr i)
        change bF.coord i (D (z', (x', y))) = bF.coord i (f 0) at this
        rw [hD] at this
        simpa only [Basis.coord_apply] using this
      show f x' = z'
      rw [affine_decomp f x', ← h1]
      abel
  have key := HasEF.of_fintype A' a' B' b hset
  rwa [Fintype.card_fin] at key

/-- Step (d), both ways: along an injective affine map, `P` and its image have
extended formulations with the same numbers of inequalities. -/
theorem hasEF_image_iff [FiniteDimensional ℝ E] {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (P : Set E) (m : ℕ) :
    HasEF (f '' P) m ↔ HasEF P m := by
  constructor
  · intro h
    have := h.preimage f
    rwa [Set.preimage_image_eq P hf] at this
  · exact fun h => h.image f

/-- Consequently the extension complexity is invariant under injective affine maps. -/
theorem xc_image [FiniteDimensional ℝ E] {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (P : Set E) :
    xc (f '' P) = xc P := by
  unfold xc
  congr 1
  ext m
  exact hasEF_image_iff f hf P m

/-- Sanity check of the definition: with no inequality, the projection is closed under
affine lines (it is an affine subspace or empty). -/
theorem HasEF.zero_affine {P : Set E} (h : HasEF P 0) {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    (2 : ℝ) • x - y ∈ P := by
  obtain ⟨k, e, A, a, B, b, rfl⟩ := h
  obtain ⟨⟨x', u⟩, ⟨hA, -⟩, rfl⟩ := hx
  obtain ⟨⟨y', v⟩, ⟨hA', -⟩, rfl⟩ := hy
  refine ⟨(2 : ℝ) • (x', u) - (y', v), ⟨fun j => ?_, fun i => i.elim0⟩, rfl⟩
  rw [map_sub, map_smul, hA j, hA' j, smul_eq_mul]
  ring

end EF

/-! ## Correlation generators, cone and polytope -/

section Cor

variable {n : ℕ}

/-- Incidence vector `x_S ∈ {0,1}^n`. -/
def incVec (S : Finset (Fin n)) : Fin n → ℝ := fun i => if i ∈ S then 1 else 0

/-- Correlation generator `X_S = x_S x_Sᵀ`. -/
def X (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (incVec S) (incVec S)

theorem X_apply (S : Finset (Fin n)) (i j : Fin n) :
    X S i j = if i ∈ S ∧ j ∈ S then 1 else 0 := by
  rw [X, Matrix.vecMulVec_apply]
  simp only [incVec]
  split_ifs <;> simp_all

theorem X_empty : X (∅ : Finset (Fin n)) = 0 := by
  ext i j
  simp [X_apply]

/-- The correlation cone, Eq. (corcone): conic combinations of the `X_S`, `S ⊆ [n]`. -/
def CORcone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Γ | ∃ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) ∧ Γ = ∑ S, p S • X S}

/-- The correlation polytope, Eq. (corpolytope): convex combinations of the `X_S`. -/
def CORpoly (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Γ | ∃ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) ∧ ∑ S, p S = 1 ∧ Γ = ∑ S, p S • X S}

theorem sum_X_apply (p : Finset (Fin n) → ℝ) (i j : Fin n) :
    (∑ S, p S • X S) i j = ∑ S, p S * X S i j := by
  simp [Matrix.sum_apply]

theorem X_mem_cone (S : Finset (Fin n)) : X S ∈ CORcone n := by
  classical
  refine ⟨fun T => if T = S then 1 else 0, fun T => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul]

theorem zero_mem_cone : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ CORcone n :=
  ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩

theorem add_mem_cone {Γ Δ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORcone n)
    (hΔ : Δ ∈ CORcone n) : Γ + Δ ∈ CORcone n := by
  obtain ⟨p, hp, rfl⟩ := hΓ
  obtain ⟨q, hq, rfl⟩ := hΔ
  exact ⟨p + q, fun S => add_nonneg (hp S) (hq S), by
    simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_cone {c : ℝ} (hc : 0 ≤ c) {Γ : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : Γ ∈ CORcone n) : c • Γ ∈ CORcone n := by
  obtain ⟨p, hp, rfl⟩ := hΓ
  exact ⟨fun S => c * p S, fun S => mul_nonneg hc (hp S), by
    simp [Finset.smul_sum, smul_smul]⟩

/-- Every finite conic combination of generators lies in the cone. -/
theorem sum_mem_cone {α : Type*} (s : Finset α) (c : α → ℝ) (T : α → Finset (Fin n))
    (hc : ∀ a ∈ s, 0 ≤ c a) : ∑ a ∈ s, c a • X (T a) ∈ CORcone n :=
  Finset.sum_induction _ (· ∈ CORcone n) (fun _ _ h1 h2 => add_mem_cone h1 h2) zero_mem_cone
    (fun a ha => smul_mem_cone (hc a ha) (X_mem_cone _))

theorem convex_poly : Convex ℝ (CORpoly n) := by
  intro Γ hΓ Δ hΔ s t hs ht hst
  obtain ⟨p, hp, hp1, rfl⟩ := hΓ
  obtain ⟨q, hq, hq1, rfl⟩ := hΔ
  refine ⟨fun S => s * p S + t * q S, fun S => add_nonneg (mul_nonneg hs (hp S))
    (mul_nonneg ht (hq S)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1, mul_one,
      mul_one, hst]
  · simp [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

theorem X_mem_poly (S : Finset (Fin n)) : X S ∈ CORpoly n := by
  classical
  refine ⟨fun T => if T = S then 1 else 0, fun T => by dsimp only; split_ifs <;> norm_num, by simp, ?_⟩
  simp [ite_smul]

/-- Every finite convex combination of generators lies in the polytope. -/
theorem sum_mem_poly {α : Type*} (s : Finset α) (w : α → ℝ) (T : α → Finset (Fin n))
    (hw : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1) : ∑ a ∈ s, w a • X (T a) ∈ CORpoly n :=
  convex_poly.sum_mem hw hw1 (fun a _ => X_mem_poly (T a))

/-- `COR_poly(n)` is the convex hull of the correlation generators. -/
theorem poly_eq_convexHull (n : ℕ) :
    CORpoly n = convexHull ℝ (Set.range (X : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ)) := by
  apply le_antisymm
  · rintro Γ ⟨p, hp, hp1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun S _ => hp S) hp1
      (fun S _ => subset_convexHull ℝ _ ⟨S, rfl⟩)
  · exact convexHull_min (by rintro _ ⟨S, rfl⟩; exact X_mem_poly S) convex_poly

theorem cone_symm {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORcone n) (i j : Fin n) :
    Γ i j = Γ j i := by
  obtain ⟨p, -, rfl⟩ := hΓ
  simp only [sum_X_apply, X_apply, and_comm]

theorem poly_diag_le_one {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORpoly n) (i : Fin n) :
    Γ i i ≤ 1 := by
  obtain ⟨p, hp, hp1, rfl⟩ := hΓ
  rw [sum_X_apply, ← hp1]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [X_apply]
  split_ifs <;> nlinarith [hp S]

/-- Non-vacuity of `HasEF`: the segment `COR_poly(1)` has no extended formulation
without inequalities. -/
theorem not_hasEF_poly_one_zero : ¬ HasEF (CORpoly 1) 0 := by
  intro h
  have h0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ∈ CORpoly 1 := by
    rw [← X_empty]; exact X_mem_poly ∅
  have h1 := h.zero_affine (X_mem_poly Finset.univ) h0
  have := poly_diag_le_one h1 0
  simp [X_apply] at this

/-! ### Step (a): the upper bound -/

/-- The equation `Γ_ij = Σ_S p_S (X_S)_ij` as a linear functional of `(Γ, p)`. -/
def coneEqn (i j : Fin n) : (Matrix (Fin n) (Fin n) ℝ × (Finset (Fin n) → ℝ)) →ₗ[ℝ] ℝ where
  toFun z := z.1 i j - ∑ S, X S i j * z.2 S
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c z := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring

/-- The inequality `-p_S ≤ 0` as a linear functional of `(Γ, p)`. -/
def coneIneq (S : Finset (Fin n)) :
    (Matrix (Fin n) (Fin n) ℝ × (Finset (Fin n) → ℝ)) →ₗ[ℝ] ℝ where
  toFun z := - z.2 S
  map_add' z w := by simp only [Prod.snd_add, Pi.add_apply]; ring
  map_smul' c z := by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem card_nonempty_subsets (n : ℕ) :
    Fintype.card {S : Finset (Fin n) // S ≠ ∅} = 2 ^ n - 1 := by
  classical
  rw [Fintype.card_subtype, Finset.filter_ne' Finset.univ ∅,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Step (a): `COR_cone(n)` has an extended formulation with `2^n - 1` inequalities,
namely `p_S ≥ 0` (`S ≠ ∅`) and `Γ = Σ_S p_S X_S`. -/
theorem cone_hasEF (n : ℕ) : HasEF (CORcone n) (2 ^ n - 1) := by
  classical
  have hP : CORcone n = Prod.fst '' polyhedron (fun ij : Fin n × Fin n => coneEqn ij.1 ij.2)
      (fun _ => 0) (fun S : {S : Finset (Fin n) // S ≠ ∅} => coneIneq S.1) (fun _ => 0) := by
    ext Γ
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(∑ S, p S • X S, p), ⟨fun ij => ?_, fun S => ?_⟩, rfl⟩
      · show (∑ S, p S • X S) ij.1 ij.2 - ∑ S, X S ij.1 ij.2 * p S = 0
        rw [sum_X_apply, sub_eq_zero]
        exact Finset.sum_congr rfl fun S _ => mul_comm _ _
      · show - p S.1 ≤ 0
        linarith [hp S.1]
    · rintro ⟨⟨Γ', p⟩, ⟨hA, hB⟩, rfl⟩
      refine ⟨fun S => if S = ∅ then 0 else p S, fun S => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · exact le_refl 0
        · have := hB ⟨S, h⟩
          change - p S ≤ 0 at this
          linarith
      · ext i j
        have := hA (i, j)
        change Γ' i j - ∑ S, X S i j * p S = 0 at this
        show Γ' i j = (∑ S, (if S = ∅ then 0 else p S) • X S) i j
        rw [sub_eq_zero] at this
        rw [this, sum_X_apply]
        refine Finset.sum_congr rfl fun S _ => ?_
        split_ifs with h
        · subst h; simp [X_empty]
        · ring
  have key := HasEF.of_fintype _ _ _ _ hP
  rwa [card_nonempty_subsets] at key

/-- Upper bound of Theorem 3.4. -/
theorem xc_cone_le (n : ℕ) : xc (CORcone n) ≤ 2 ^ n - 1 := xc_le (cone_hasEF n)

/-! ### Step (b): the section `Σ` is the image of `COR_poly(n)` under the lifting map -/

/-- The lifting map `𝓛(Γ) = [[Γ, diag Γ], [(diag Γ)ᵀ, 1]]`, Eq. (lifting-map). -/
def lift (Γ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (Fin.lastCases 1 (fun b => Γ b b) j)
    (fun a => Fin.lastCases (Γ a a) (fun b => Γ a b) j) i

@[simp] theorem lift_cc (Γ : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    lift Γ a.castSucc b.castSucc = Γ a b := by simp [lift]
@[simp] theorem lift_cl (Γ : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    lift Γ a.castSucc (Fin.last n) = Γ a a := by simp [lift]
@[simp] theorem lift_lc (Γ : Matrix (Fin n) (Fin n) ℝ) (b : Fin n) :
    lift Γ (Fin.last n) b.castSucc = Γ b b := by simp [lift]
@[simp] theorem lift_ll (Γ : Matrix (Fin n) (Fin n) ℝ) :
    lift Γ (Fin.last n) (Fin.last n) = 1 := by simp [lift]

/-- Linear part of the lifting map. -/
def liftLin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin (n+1)) (Fin (n+1)) ℝ where
  toFun Γ := lift Γ - lift 0
  map_add' Γ Δ := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp
  map_smul' c Γ := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp

/-- The lifting map as an affine map. -/
noncomputable def liftAff : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] Matrix (Fin (n+1)) (Fin (n+1)) ℝ where
  toFun := lift
  linear := liftLin
  map_vadd' Γ Δ := by
    ext i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;>
      simp [liftLin]

@[simp] theorem coe_liftAff : (liftAff : Matrix (Fin n) (Fin n) ℝ → _) = lift := rfl

theorem lift_injective : Function.Injective (lift : Matrix (Fin n) (Fin n) ℝ → _) := by
  intro Γ Δ h
  ext a b
  have := congrArg (fun M => M a.castSucc b.castSucc) h
  simpa using this

/-- The affine section `Σ` of `COR_cone(n+1)` used in the proof of Theorem 3.4. -/
def corSection (n : ℕ) : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  {Γ | Γ ∈ CORcone (n+1) ∧ (∀ i : Fin n, Γ i.castSucc i.castSucc = Γ i.castSucc (Fin.last n)) ∧
    Γ (Fin.last n) (Fin.last n) = 1}

/-- `S ∪ {n+1}` viewed in `[n+1]`. -/
def liftSet (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert (Fin.last n) (S.map Fin.castSuccEmb)

@[simp] theorem castSucc_mem_liftSet (S : Finset (Fin n)) (a : Fin n) :
    a.castSucc ∈ liftSet S ↔ a ∈ S := by
  simp [liftSet, Fin.castSucc_ne_last]

@[simp] theorem last_mem_liftSet (S : Finset (Fin n)) : Fin.last n ∈ liftSet S := by
  simp [liftSet]

/-- `T ∩ [n]` for `T ⊆ [n+1]`. -/
def restr (T : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun a => a.castSucc ∈ T

@[simp] theorem mem_restr (T : Finset (Fin (n+1))) (a : Fin n) :
    a ∈ restr T ↔ a.castSucc ∈ T := by
  simp [restr]

/-- Step (b): `Σ = 𝓛(COR_poly(n))` (via the argument of Theorem 2.1 / thm:p1). -/
theorem corSection_eq (n : ℕ) : corSection n = lift '' CORpoly n := by
  classical
  ext Γ
  constructor
  · rintro ⟨⟨p, hp, hΓ⟩, hdiag, hlast⟩
    -- the coefficients of sets `T ∌ n+1` meeting `[n]` vanish
    have key : ∀ T : Finset (Fin (n+1)), ∀ a : Fin n, a.castSucc ∈ T → Fin.last n ∉ T →
        p T = 0 := by
      intro T a haT hlT
      have h1 := hdiag a
      rw [hΓ, sum_X_apply, sum_X_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
      have h2 : ∀ U ∈ (Finset.univ : Finset (Finset (Fin (n+1)))),
          0 ≤ p U * X U a.castSucc a.castSucc - p U * X U a.castSucc (Fin.last n) := by
        intro U _
        rw [X_apply, X_apply]
        by_cases ha : a.castSucc ∈ U <;> by_cases hl : Fin.last n ∈ U <;>
          simp [ha, hl, hp U]
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 T (Finset.mem_univ _)
      rw [X_apply, X_apply] at h3
      simpa [haT, hlT] using h3
    let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => Γ a.castSucc b.castSucc
    let w : Finset (Fin (n+1)) → ℝ := fun T => p T * X T (Fin.last n) (Fin.last n)
    have hw : ∀ T ∈ (Finset.univ : Finset (Finset (Fin (n+1)))), 0 ≤ w T := by
      intro T _
      exact mul_nonneg (hp T) (by rw [X_apply]; split_ifs <;> norm_num)
    have hw1 : ∑ T, w T = 1 := by
      rw [← hlast, hΓ, sum_X_apply]
    have hB : B = ∑ T, w T • X (restr T) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      show Γ a.castSucc b.castSucc = _
      rw [hΓ, sum_X_apply]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [w, X_apply, mem_restr]
      by_cases ha : a.castSucc ∈ T
      · by_cases hb : b.castSucc ∈ T
        · by_cases hl : Fin.last n ∈ T
          · simp [ha, hb, hl]
          · simp [ha, hb, hl, key T a ha hl]
        · simp [ha, hb]
      · simp [ha]
    refine ⟨B, ?_, ?_⟩
    · rw [hB]; exact sum_mem_poly _ w restr hw hw1
    · have hsymm := cone_symm (n := n+1) ⟨p, hp, hΓ⟩
      ext i j
      refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [hlast]
      · simp only [lift_lc, B, Matrix.of_apply]
        rw [hsymm (Fin.last n) b.castSucc, hdiag b]
      · simp only [lift_cl, B, Matrix.of_apply]
        rw [hdiag a]
      · simp [B]
  · rintro ⟨Δ, ⟨p, hp, hp1, rfl⟩, rfl⟩
    refine ⟨?_, fun i => by simp, by simp⟩
    have h : lift (∑ S, p S • X S) = ∑ S, p S • X (liftSet S) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [X_apply, hp1]
      · simp [X_apply, sum_X_apply]
      · simp [X_apply, sum_X_apply]
      · simp [X_apply, sum_X_apply]
    rw [h]
    exact sum_mem_cone _ p liftSet (fun S _ => hp S)

/-! ### Steps (c)–(e): transfer of extended formulations -/

/-- Entry functional `Γ ↦ Γ_ij`. -/
def entry {k : ℕ} (i j : Fin k) : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] ℝ where
  toFun Γ := Γ i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equations defining `Σ`: `Γ_ii - Γ_{i,n+1} = 0` and `Γ_{n+1,n+1} = 1`. -/
noncomputable def secEqn : Option (Fin n) → Matrix (Fin (n+1)) (Fin (n+1)) ℝ →ₗ[ℝ] ℝ
  | none => entry (Fin.last n) (Fin.last n)
  | some a => entry a.castSucc a.castSucc - entry a.castSucc (Fin.last n)

def secRhs : Option (Fin n) → ℝ
  | none => 1
  | some _ => 0

theorem corSection_eq_inter (n : ℕ) :
    corSection n = CORcone (n+1) ∩ {Γ | ∀ o, secEqn o Γ = secRhs o} := by
  ext Γ
  constructor
  · rintro ⟨hc, hd, hl⟩
    refine ⟨hc, ?_⟩
    rintro (_ | a)
    · exact hl
    · show Γ a.castSucc a.castSucc - Γ a.castSucc (Fin.last n) = 0
      rw [hd a, sub_self]
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun a => ?_, h none⟩
    have := h (some a)
    change Γ a.castSucc a.castSucc - Γ a.castSucc (Fin.last n) = 0 at this
    linarith

/-- Step (e): every extended formulation of `COR_cone(n+1)` yields one of `COR_poly(n)`
with the same number of inequalities. -/
theorem hasEF_poly_of_cone {n m : ℕ} (h : HasEF (CORcone (n+1)) m) : HasEF (CORpoly n) m := by
  have h1 : HasEF (corSection n) m := by
    rw [corSection_eq_inter]
    exact h.inter_eqns secEqn secRhs
  rw [corSection_eq, ← coe_liftAff] at h1
  exact (hasEF_image_iff liftAff lift_injective (CORpoly n) m).1 h1

theorem xc_poly_le_xc_cone (n : ℕ) : xc (CORpoly n) ≤ xc (CORcone (n+1)) :=
  xc_le (hasEF_poly_of_cone (hasEF_xc (cone_hasEF (n+1))))

/-- `COR_poly(n)` has an extended formulation (so its `xc` is a genuine minimum). -/
theorem poly_hasEF (n : ℕ) : HasEF (CORpoly n) (2 ^ (n+1) - 1) :=
  hasEF_poly_of_cone (cone_hasEF (n+1))

/-! ### Step (f): Theorem 3.4 from the Kaibel–Weltge lower bound -/

/-- **External hypothesis** (Kaibel–Weltge): `xc(COR_poly(n)) = 2^{Ω(n)}`, stated as:
for some `c > 0` and all large `n`, every extended formulation of `COR_poly(n)` has at least
`2^{cn}` inequalities. Not proved here. -/
def KaibelWeltge : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ m : ℕ, HasEF (CORpoly n) m → (2 : ℝ) ^ (c * n) ≤ m

/-- The hypothesis is equivalent to its formulation through `xc`. -/
theorem kaibelWeltge_iff_xc :
    KaibelWeltge ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁, (2 : ℝ) ^ (c * n) ≤ xc (CORpoly n) := by
  constructor
  · rintro ⟨c, hc, n₁, h⟩
    exact ⟨c, hc, n₁, fun n hn => h n hn _ (hasEF_xc (poly_hasEF n))⟩
  · rintro ⟨c, hc, n₁, h⟩
    exact ⟨c, hc, n₁, fun n hn m hm => (h n hn).trans (by exact_mod_cast xc_le hm)⟩

/-- Lower bound of Theorem 3.4, extended-formulation form. -/
theorem cone_EF_lower (hKW : KaibelWeltge) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ,
      HasEF (CORcone n) m → (2 : ℝ) ^ (c * n) ≤ m := by
  obtain ⟨c, hc, n₁, h⟩ := hKW
  refine ⟨c / 2, by positivity, max (n₁ + 1) 2, fun n hn m hm => ?_⟩
  have hn1 : n₁ + 1 ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 := h n' (by omega) m (hasEF_poly_of_cone hm)
  have hn' : (1 : ℝ) ≤ n' := by exact_mod_cast (show 1 ≤ n' by omega)
  have h2 : (2 : ℝ) ^ (c / 2 * ((n' + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (c * (n' : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith
  exact h2.trans h1

/-- **Theorem 3.4** (thm:cone-extension-complexity), conditional on Kaibel–Weltge:
there are `c > 0` and `n₀` with `2^{cn} ≤ xc(COR_cone(n)) ≤ 2^n - 1` for all `n ≥ n₀`. -/
theorem cone_extension_complexity (hKW : KaibelWeltge) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (2 : ℝ) ^ (c * n) ≤ xc (CORcone n) ∧ xc (CORcone n) ≤ 2 ^ n - 1 := by
  obtain ⟨c, hc, n₀, h⟩ := cone_EF_lower hKW
  exact ⟨c, hc, n₀, fun n hn => ⟨h n hn _ (hasEF_xc (cone_hasEF n)), xc_cone_le n⟩⟩

end Cor

end Jogo.XC
