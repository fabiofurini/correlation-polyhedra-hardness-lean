import ExtensionComplexity

/-!
# Vertices of `COR_poly(n)` and extreme rays of `COR_cone(n)`

The introduction of the paper states (citing Deza and Laurent) that the correlation
generators `X_S`, `S ⊆ [n]`, are the vertices of `COR_poly(n)`, and that the nonzero ones
span the extreme rays of `COR_cone(n)`. This file proves both statements over `ℝ`, for the
definitions `X`, `CORpoly`, `CORcone` of `ExtensionComplexity.lean`.

* `X_injective`: the `2^n` matrices `X_S` are pairwise distinct.
* `extremePoints_poly`: the extreme points of `COR_poly(n)` are exactly the `X_S`
  (`card_extremePoints_poly`: there are `2^n` of them). Every `X_S` is a `0/1` matrix and
  `COR_poly(n) ⊆ [0,1]^{n×n}`, so it is extreme; the converse inclusion is mathlib's
  `extremePoints_convexHull_subset`.
* `ray_isExtreme`: for every `S`, the ray `{c • X_S : c ≥ 0}` is a face (`IsExtreme`) of
  `COR_cone(n)`; for `S ≠ ∅` it is a genuine ray (`X_ne_zero`), and distinct sets give
  distinct rays (`ray_injective`).
* `extremeRay_eq_ray`: conversely, every extreme ray of `COR_cone(n)` is the ray of some
  `X_S` with `S ≠ ∅`.
-/

namespace Jogo.XC

open Matrix

variable {n : ℕ}

/-! ## Entries of the generators -/

theorem X_diag (S : Finset (Fin n)) (i : Fin n) : X S i i = if i ∈ S then 1 else 0 := by
  rw [X_apply]; simp

theorem X_nonneg (S : Finset (Fin n)) (i j : Fin n) : 0 ≤ X S i j := by
  rw [X_apply]; split_ifs <;> norm_num

theorem X_le_one (S : Finset (Fin n)) (i j : Fin n) : X S i j ≤ 1 := by
  rw [X_apply]; split_ifs <;> norm_num

theorem X_le_diag (S : Finset (Fin n)) (i j : Fin n) : X S i j ≤ X S i i := by
  rw [X_apply, X_diag]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Distinct sets give distinct generators: the diagonal of `X_S` is the incidence vector. -/
theorem X_injective : Function.Injective (X : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) := by
  intro S T h
  ext i
  have := congrFun (congrFun h i) i
  rw [X_diag, X_diag] at this
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

theorem X_ne_zero {S : Finset (Fin n)} (hS : S.Nonempty) : X S ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h
  have := congrFun (congrFun h i) i
  rw [X_diag, if_pos hi] at this
  simp at this

/-! ## Vertices of the polytope -/

/-- Every point of `COR_poly(n)` lies in the cube `[0,1]^{n×n}`. -/
theorem poly_entry_mem {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORpoly n) (i j : Fin n) :
    0 ≤ Γ i j ∧ Γ i j ≤ 1 := by
  obtain ⟨p, hp, hp1, rfl⟩ := hΓ
  rw [sum_X_apply]
  constructor
  · exact Finset.sum_nonneg fun S _ => mul_nonneg (hp S) (X_nonneg S i j)
  · rw [← hp1]
    exact Finset.sum_le_sum fun S _ => mul_le_of_le_one_right (hp S) (X_le_one S i j)

/-- Every correlation generator is an extreme point (vertex) of `COR_poly(n)`: a `0/1`
matrix that is a proper convex combination of two points of `[0,1]^{n×n}` equals both. -/
theorem X_mem_extremePoints (S : Finset (Fin n)) : X S ∈ (CORpoly n).extremePoints ℝ := by
  refine ⟨X_mem_poly S, fun Y hY Z hZ ⟨a, b, ha, hb, hab, h⟩ => ?_⟩
  have key : ∀ i j, Y i j = X S i j ∧ Z i j = X S i j := by
    intro i j
    have e := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
    obtain ⟨y0, y1⟩ := poly_entry_mem hY i j
    obtain ⟨z0, z1⟩ := poly_entry_mem hZ i j
    rw [X_apply] at e ⊢
    split_ifs at e ⊢
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  exact ⟨Matrix.ext fun i j => (key i j).1, Matrix.ext fun i j => (key i j).2⟩

/-- The vertices of `COR_poly(n)` are exactly the correlation generators `X_S`, `S ⊆ [n]`. -/
theorem extremePoints_poly (n : ℕ) :
    (CORpoly n).extremePoints ℝ = Set.range (X : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) := by
  apply le_antisymm
  · rw [poly_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨S, rfl⟩
    exact X_mem_extremePoints S

/-- `COR_poly(n)` has exactly `2^n` vertices. -/
theorem card_extremePoints_poly (n : ℕ) :
    Nat.card ((CORpoly n).extremePoints ℝ) = 2 ^ n := by
  rw [extremePoints_poly, Nat.card_range_of_injective X_injective, Nat.card_eq_fintype_card,
    Fintype.card_finset, Fintype.card_fin]

/-! ## Extreme rays of the cone -/

/-- The ray spanned by `X_S`. -/
def ray (S : Finset (Fin n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Γ | ∃ c : ℝ, 0 ≤ c ∧ Γ = c • X S}

theorem ray_subset_cone (S : Finset (Fin n)) : ray S ⊆ CORcone n := by
  rintro _ ⟨c, hc, rfl⟩
  exact smul_mem_cone hc (X_mem_cone S)

theorem cone_entry_nonneg {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORcone n) (i j : Fin n) :
    0 ≤ Γ i j := by
  obtain ⟨p, hp, rfl⟩ := hΓ
  rw [sum_X_apply]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (hp S) (X_nonneg S i j)

theorem cone_entry_le_diag {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORcone n) (i j : Fin n) :
    Γ i j ≤ Γ i i := by
  obtain ⟨p, hp, rfl⟩ := hΓ
  rw [sum_X_apply, sum_X_apply]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (X_le_diag S i j) (hp S)

/-- A point of the cone whose diagonal vanishes outside `S` and whose entries `Γ_ij`,
`i, j ∈ S`, equal `Γ_ii` lies on the ray of `X_S`: every set with a positive coefficient
is contained in `S` and, if nonempty, contains `S`. -/
theorem cone_face {S : Finset (Fin n)} {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ ∈ CORcone n)
    (hout : ∀ i ∉ S, Γ i i = 0) (hin : ∀ i ∈ S, ∀ j ∈ S, Γ i j = Γ i i) : Γ ∈ ray S := by
  classical
  obtain ⟨p, hp, rfl⟩ := hΓ
  have sub : ∀ T, p T ≠ 0 → T ⊆ S := by
    intro T hT i hi
    by_contra hiS
    have h := hout i hiS
    rw [sum_X_apply] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun U _ => mul_nonneg (hp U) (X_nonneg U i i)).mp
      h T (Finset.mem_univ _)
    rw [X_diag, if_pos hi, mul_one] at this
    exact hT this
  have sup : ∀ T, p T ≠ 0 → ∀ i ∈ S, ∀ j ∈ S, i ∈ T → j ∈ T := by
    intro T hT i hi j hj hiT
    by_contra hjT
    have h := hin i hi j hj
    rw [sum_X_apply, sum_X_apply] at h
    have h' : ∑ U, (p U * X U i i - p U * X U i j) = 0 := by
      rw [Finset.sum_sub_distrib, h, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun U _ => by
      nlinarith [hp U, X_le_diag U i j]).mp h' T (Finset.mem_univ _)
    rw [X_diag, if_pos hiT, X_apply, if_neg (fun h => hjT h.2)] at this
    exact hT (by linarith)
  have term : ∀ T, p T • X T = (if T = S then p T else 0) • X S := by
    intro T
    by_cases hT : p T = 0
    · simp [hT]
    rcases T.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · split_ifs with h
      · rw [h]
      · simp [X_empty]
    · have : T = S := Finset.Subset.antisymm (sub T hT)
        (fun j hj => sup T hT k (sub T hT hk) j hj hk)
      subst this
      simp
  refine ⟨p S, hp S, ?_⟩
  rw [Finset.sum_congr rfl fun T _ => term T, ← Finset.sum_smul, Finset.sum_ite_eq']
  simp

/-- If two points of the cone add up to a point of the ray of `X_S`, both lie on it. -/
theorem cone_split {S : Finset (Fin n)} {c : ℝ} {Y Z : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y ∈ CORcone n) (hZ : Z ∈ CORcone n) (h : Y + Z = c • X S) : Y ∈ ray S := by
  have e : ∀ i j, Y i j + Z i j = c * X S i j := fun i j => by
    simpa using congrFun (congrFun h i) j
  apply cone_face hY
  · intro i hi
    have := e i i
    rw [X_diag, if_neg hi, mul_zero] at this
    linarith [cone_entry_nonneg hY i i, cone_entry_nonneg hZ i i]
  · intro i hi j hj
    have h1 := e i j
    have h2 := e i i
    rw [X_apply, if_pos ⟨hi, hj⟩] at h1
    rw [X_diag, if_pos hi] at h2
    linarith [cone_entry_le_diag hY i j, cone_entry_le_diag hZ i j]

theorem mem_ray_of_smul {S : Finset (Fin n)} {a : ℝ} (ha : 0 < a) {Y : Matrix (Fin n) (Fin n) ℝ}
    (h : a • Y ∈ ray S) : Y ∈ ray S := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨a⁻¹ * c, mul_nonneg (inv_nonneg.mpr ha.le) hc, ?_⟩
  calc Y = a⁻¹ • (a • Y) := by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    _ = (a⁻¹ * c) • X S := by rw [e, smul_smul]

/-- The ray of every `X_S` is a face of `COR_cone(n)`; for `S ≠ ∅` it is an extreme ray. -/
theorem ray_isExtreme (S : Finset (Fin n)) : IsExtreme ℝ (CORcone n) (ray S) := by
  refine ⟨ray_subset_cone S, fun Y hY Z hZ x ⟨c, _, hx⟩ ⟨a, b, ha, hb, _, h⟩ => ?_⟩
  rw [hx] at h
  have haY := smul_mem_cone ha.le hY
  have hbZ := smul_mem_cone hb.le hZ
  exact ⟨mem_ray_of_smul ha (cone_split haY hbZ h),
    mem_ray_of_smul hb (cone_split hbZ haY (by rw [add_comm]; exact h))⟩

theorem subset_of_X_mem_ray {S T : Finset (Fin n)} (h : X S ∈ ray T) : S ⊆ T := by
  obtain ⟨c, _, e⟩ := h
  intro i hi
  by_contra hiT
  have := congrFun (congrFun e i) i
  simp [X_diag, hi, hiT] at this

/-- Distinct sets span distinct rays. -/
theorem ray_injective : Function.Injective (ray : Finset (Fin n) → Set (Matrix (Fin n) (Fin n) ℝ)) := by
  intro S T h
  have hS : X S ∈ ray S := ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  have hT : X T ∈ ray T := ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  rw [h] at hS
  rw [← h] at hT
  exact Finset.Subset.antisymm (subset_of_X_mem_ray hS) (subset_of_X_mem_ray hT)

/-- Conversely, every extreme ray of `COR_cone(n)`, i.e. every face of the form
`{c • V : c ≥ 0}` with `V ≠ 0`, is the ray of some `X_S` with `S ≠ ∅`. -/
theorem extremeRay_eq_ray {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ≠ 0)
    (hR : IsExtreme ℝ (CORcone n) {Γ | ∃ c : ℝ, 0 ≤ c ∧ Γ = c • V}) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ {Γ | ∃ c : ℝ, 0 ≤ c ∧ Γ = c • V} = ray S := by
  classical
  have hVR : V ∈ {Γ | ∃ c : ℝ, 0 ≤ c ∧ Γ = c • V} := ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  obtain ⟨p, hp, hVp⟩ := hR.1 hVR
  obtain ⟨T, hT⟩ : ∃ T, p T • X T ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hV (by rw [hVp]; exact Finset.sum_eq_zero fun T _ => hall T)
  set A := p T • X T
  set W := ∑ U ∈ Finset.univ.erase T, p U • X U
  have hVAW : V = A + W := by
    rw [hVp]; exact (Finset.add_sum_erase Finset.univ (fun U => p U • X U) (Finset.mem_univ T)).symm
  have hA : (2 : ℝ) • A ∈ CORcone n := smul_mem_cone (by norm_num) (smul_mem_cone (hp T) (X_mem_cone T))
  have hW : (2 : ℝ) • W ∈ CORcone n := smul_mem_cone (by norm_num) (sum_mem_cone _ _ _ fun U _ => hp U)
  have hseg : V ∈ openSegment ℝ ((2 : ℝ) • A) ((2 : ℝ) • W) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by
      simp only [smul_smul]; norm_num; exact hVAW.symm⟩
  obtain ⟨c, hc, e⟩ := (hR.2 hA hW hVR hseg).1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at e
    exact hT (e.resolve_left (by norm_num))
  -- `V = d • X_T` with `d > 0`
  set d := c⁻¹ * (2 * p T)
  have hVd : V = d • X T := by
    calc V = c⁻¹ • (c • V) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = d • X T := by rw [← e, smul_smul, smul_smul, mul_assoc]
  have hd : 0 < d := by
    have : 0 ≤ d := mul_nonneg (inv_nonneg.mpr hc) (mul_nonneg (by norm_num) (hp T))
    rcases this.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [hVd, ← h, zero_smul]) hV
  refine ⟨T, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hV (by rw [hVd, X_empty, smul_zero])
  · ext Γ
    constructor
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c' * d, mul_nonneg hc' hd.le, by rw [hVd, smul_smul]⟩
    · rintro ⟨c', hc', rfl⟩
      exact ⟨c' / d, div_nonneg hc' hd.le, by rw [hVd, smul_smul, div_mul_cancel₀ _ hd.ne']⟩

end Jogo.XC
