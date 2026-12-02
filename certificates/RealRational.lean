import Minor
import CorrelationCone
import Polytope
import Gauge
import Lifting

/-! Sect. 1.3 of the paper (label `s:realrat`): real versus rational coefficients.

The paper states: for a rational system `∑_S p_S X_S = Γ` (and `∑_S p_S = 1` in the
convex case), a positive real solution gives a positive rational solution with the
same support. Hence the Carathéodory numbers, and membership, do not depend on
whether the coefficients are real or rational.

`exists_rat_same_support` is that statement for an arbitrary finite family of
rational columns `a i : m → ℚ` and a rational right-hand side `b`. The proof is
not the density argument of the paper but an exact one (strong induction on the
size of the support):

* if the columns of the support are linearly independent over `ℚ`, a nonsingular
  rational square minor (`existsNonsingularRows`) determines the real solution,
  which is therefore rational;
* otherwise a rational kernel vector `v` supported in the support moves the real
  solution, in direction `-v` (and `+v` when `v` has entries of both signs), until a
  coordinate vanishes; the induction hypothesis rationalizes the smaller solutions,
  and adding `v` (resp. averaging the two) restores the full support.

The second part connects the real decompositions, written with the real generators
`X S` of `CorrelationCone.lean`, to the predicates used by the computational
theorems: `Verifier.Feasible`, `Polytope.Feasible`, `Lifting.NFeasible` and
`Gauge.AtMost`. The number of generators of a real decomposition is the number of
sets `S` with a positive coefficient. -/

set_option linter.unusedSectionVars false

namespace Jogo.RealRational
open Finset Matrix

section Core

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- Independent case: if the columns on the support `T` of a real solution are
linearly independent over `ℚ`, the real solution is rational. -/
theorem rational_of_independent (a : ι → m → ℚ) (b : m → ℚ) (x : ι → ℝ) (T : Finset ι)
    (hT : ∀ i ∉ T, x i = 0) (li : LinearIndependent ℚ (fun i : T => a i))
    (hb : ∀ r, ∑ i, x i * (a i r : ℝ) = b r) :
    ∃ y : ι → ℚ, ∀ i, (y i : ℝ) = x i := by
  classical
  let A : Matrix m T ℚ := Matrix.of fun r i => a i r
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr li
  obtain ⟨pick, hdet⟩ := existsNonsingularRows A hinj
  let N : Matrix T T ℚ := A.submatrix pick id
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  let yT : T → ℚ := N⁻¹ *ᵥ (b ∘ pick)
  have hN : N *ᵥ yT = b ∘ pick := by
    simp only [yT, Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hdetR : (N.map f).det ≠ 0 := by
    rw [show N.map f = f.mapMatrix N from rfl, ← RingHom.map_det]
    exact (map_ne_zero f).mpr hdet
  have injR : Function.Injective (N.map f).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetR))
  have hx : (N.map f) *ᵥ (fun i : T => x i) = fun k => (b (pick k) : ℝ) := by
    funext k
    rw [← hb (pick k)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, N, A, Matrix.submatrix_apply,
      Matrix.of_apply, id]
    rw [Finset.sum_coe_sort T (fun i => f (a i (pick k)) * x i)]
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [hT i hi])]
    exact Finset.sum_congr rfl (fun i _ => by simp [f, mul_comm])
  have hy : (N.map f) *ᵥ (f ∘ yT) = fun k => (b (pick k) : ℝ) := by
    funext k
    rw [← RingHom.map_mulVec, hN]
    rfl
  have heq : (fun i : T => x i) = f ∘ yT := injR (hx.trans hy.symm)
  refine ⟨fun i => if h : i ∈ T then yT ⟨i, h⟩ else 0, fun i => ?_⟩
  by_cases h : i ∈ T
  · simp only [h, dif_pos]
    exact (congrFun heq ⟨i, h⟩).symm
  · simp [h, hT i h]

/-- One move along a rational kernel direction `u` with a positive entry: the
largest step keeping the solution nonnegative. -/
private theorem move (x : ι → ℝ) (u : ι → ℚ) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ i, x i = 0 → u i = 0) (hpos : ∃ j, 0 < u j) :
    ∃ t : ℝ, (∀ i, 0 ≤ x i - t * u i) ∧ (∃ j, 0 < x j ∧ x j - t * u j = 0) ∧
      (∀ i, 0 < x i → u i ≤ 0 → 0 < x i - t * u i) ∧ 0 ≤ t := by
  classical
  obtain ⟨j0, hj0⟩ := hpos
  let P := univ.filter fun i => 0 < u i
  obtain ⟨j, hjP, hmin⟩ := Finset.exists_min_image P (fun i => x i / u i) ⟨j0, by simp [P, hj0]⟩
  have uj : (0 : ℝ) < u j := by exact_mod_cast (Finset.mem_filter.mp hjP).2
  have xj : 0 < x j := by
    rcases (hx j).lt_or_eq with h | h
    · exact h
    · have := hu j h.symm; simp [this] at uj
  refine ⟨x j / u j, fun i => ?_, ⟨j, xj, by field_simp⟩, fun i hi hui => ?_, div_nonneg (hx j) uj.le⟩
  · by_cases hi : 0 < u i
    · have := hmin i (by simp [P, hi])
      have ui : (0 : ℝ) < u i := by exact_mod_cast hi
      rw [le_div_iff₀ ui] at this
      linarith
    · have : (u i : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hi
      have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx j) uj.le) this
      linarith [hx i]
  · have : (u i : ℝ) ≤ 0 := by exact_mod_cast hui
    have := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx j) uj.le) this
    linarith

/-- **Sect. 1.3, core lemma.** For a finite family of rational columns `a i` and a
rational right-hand side `b`, every nonnegative real solution of `∑ x_i a_i = b`
has a nonnegative rational counterpart with exactly the same support. -/
theorem exists_rat_same_support (a : ι → m → ℚ) (b : m → ℚ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hb : ∀ r, ∑ i, x i * (a i r : ℝ) = b r) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ i, 0 < y i ↔ 0 < x i) ∧
      ∀ r, ∑ i, y i * a i r = b r := by
  classical
  suffices H : ∀ n, ∀ x : ι → ℝ, (univ.filter fun i => 0 < x i).card = n →
      (∀ i, 0 ≤ x i) → (∀ r, ∑ i, x i * (a i r : ℝ) = b r) →
      ∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ i, 0 < y i ↔ 0 < x i) ∧
        ∀ r, ∑ i, y i * a i r = b r from H _ x rfl hx hb
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hn hx hb
  set T := univ.filter fun i => 0 < x i with hTdef
  have memT (i : ι) : i ∈ T ↔ 0 < x i := by simp [T]
  have offT (i : ι) (h : i ∉ T) : x i = 0 :=
    le_antisymm (not_lt.mp (fun hp => h ((memT i).mpr hp))) (hx i)
  by_cases li : LinearIndependent ℚ (fun i : T => a i)
  · obtain ⟨y, hy⟩ := rational_of_independent a b x T offT li hb
    refine ⟨y, fun i => ?_, fun i => ?_, fun r => ?_⟩
    · have := hx i; rw [← hy i] at this; exact_mod_cast this
    · rw [← hy i]; exact Rat.cast_pos.symm
    · apply Rat.cast_injective (α := ℝ)
      push_cast
      simp only [hy]
      exact hb r
  -- Dependent case: a rational kernel vector supported in `T`.
  obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp li
  let v0 : ι → ℚ := fun i => if h : i ∈ T then g ⟨i, h⟩ else 0
  have ker0 (r : m) : ∑ i, v0 i * a i r = 0 := by
    have := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [← this, ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [v0, hi])]
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl (fun i _ => by simp [v0, i.property])
  -- Normalize the sign so that `v` has a positive entry.
  obtain ⟨v, kerv, offv, ⟨j1, hj1⟩⟩ : ∃ v : ι → ℚ, (∀ r, ∑ i, v i * a i r = 0) ∧
      (∀ i, x i = 0 → v i = 0) ∧ ∃ j, 0 < v j := by
    have off0 (i : ι) (h : x i = 0) : v0 i = 0 := by
      have : i ∉ T := by rw [memT]; exact fun hp => hp.ne' h
      simp [v0, this]
    have vi0 : v0 i0 ≠ 0 := by simpa [v0, i0.property] using hi0
    rcases vi0.lt_or_lt with h | h
    · refine ⟨fun i => -v0 i, fun r => ?_, fun i hi => by simp [off0 i hi], i0, by simpa using h⟩
      simp only [neg_mul, Finset.sum_neg_distrib, ker0, neg_zero]
    · exact ⟨v0, ker0, off0, i0, h⟩
  -- A moved solution has smaller support, so the induction hypothesis applies.
  have shrink (u : ι → ℚ) (keru : ∀ r, ∑ i, u i * a i r = 0) (offu : ∀ i, x i = 0 → u i = 0)
      (hpos : ∃ j, 0 < u j) :
      ∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ i, 0 < y i → 0 < x i) ∧
        (∀ i, 0 < x i → u i ≤ 0 → 0 < y i) ∧ ∀ r, ∑ i, y i * a i r = b r := by
    obtain ⟨t, nn, ⟨j, xj, zj⟩, keep, -⟩ := move x u hx offu hpos
    let x' : ι → ℝ := fun i => x i - t * u i
    have sub (i : ι) (h : 0 < x' i) : 0 < x i := by
      rcases (hx i).lt_or_eq with hp | hz
      · exact hp
      · simp [x', offu i hz.symm, ← hz] at h
    have lt : (univ.filter fun i => 0 < x' i).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => (memT i).mpr (sub i (by simpa using hi)), ?_⟩
      intro he
      have : j ∈ univ.filter fun i => 0 < x' i := by rw [he]; exact (memT j).mpr xj
      have h2 := (Finset.mem_filter.mp this).2
      change 0 < x j - t * u j at h2
      rw [zj] at h2
      exact lt_irrefl _ h2
    have eq' (r : m) : ∑ i, x' i * (a i r : ℝ) = b r := by
      have hk : ∑ i, (u i : ℝ) * (a i r : ℝ) = 0 := by exact_mod_cast keru r
      simp only [x', sub_mul, Finset.sum_sub_distrib, hb r, mul_assoc, ← Finset.mul_sum, hk,
        mul_zero, sub_zero]
    obtain ⟨y, y0, ysupp, yeq⟩ := ih _ lt x' rfl nn eq'
    exact ⟨y, y0, fun i h => sub i ((ysupp i).mp h), fun i hi hu => (ysupp i).mpr (keep i hi hu), yeq⟩
  obtain ⟨y1, y10, y1s, y1k, y1e⟩ := shrink v kerv offv ⟨j1, hj1⟩
  by_cases sign : ∀ i, 0 ≤ v i
  · -- `v ≥ 0`: add `v` back.
    refine ⟨fun i => y1 i + v i, fun i => add_nonneg (y10 i) (sign i), fun i => ⟨fun h => ?_, fun h => ?_⟩,
      fun r => ?_⟩
    · refine lt_of_le_of_ne (hx i) (fun hz => ?_)
      have y1i : y1 i = 0 := le_antisymm (not_lt.mp (fun hp => (y1s i hp).ne hz)) (y10 i)
      simp [offv i hz.symm, y1i] at h
    · rcases (sign i).lt_or_eq with hv | hv
      · exact add_pos_of_nonneg_of_pos (y10 i) hv
      · show 0 < y1 i + v i
        rw [← hv, add_zero]; exact y1k i h hv.symm.le
    · simp only [add_mul, Finset.sum_add_distrib, y1e r, kerv r, add_zero]
  · -- `v` has entries of both signs: move also along `+v` and average.
    push_neg at sign
    obtain ⟨k, hk⟩ := sign
    obtain ⟨y2, y20, y2s, y2k, y2e⟩ := shrink (fun i => -v i)
      (fun r => by simp only [neg_mul, Finset.sum_neg_distrib, kerv r, neg_zero])
      (fun i hi => by simp [offv i hi]) ⟨k, by simpa using hk⟩
    refine ⟨fun i => (y1 i + y2 i) / 2, fun i => by have := y10 i; have := y20 i; positivity,
      fun i => ⟨fun h => ?_, fun h => ?_⟩, fun r => ?_⟩
    · refine lt_of_le_of_ne (hx i) (fun hz => ?_)
      have y1i : y1 i = 0 := le_antisymm (not_lt.mp (fun hp => (y1s i hp).ne hz)) (y10 i)
      have y2i : y2 i = 0 := le_antisymm (not_lt.mp (fun hp => (y2s i hp).ne hz)) (y20 i)
      simp [y1i, y2i] at h
    · by_cases hv : v i ≤ 0
      · have := y1k i h hv; have := y20 i; positivity
      · have := y2k i h (by linarith); have := y10 i; positivity
    · simp only [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib, y1e r, y2e r]
      ring

/-- **Sect. 1.3, as stated in the paper.** If the rational system on the columns of
`T` has a real solution with all coefficients on `T` strictly positive, it has a
rational solution with all coefficients on `T` strictly positive (same support `T`). -/
theorem exists_rat_pos_on (a : ι → m → ℚ) (b : m → ℚ) (T : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ T, 0 < x i) (hb : ∀ r, ∑ i ∈ T, x i * (a i r : ℝ) = b r) :
    ∃ y : ι → ℚ, (∀ i ∈ T, 0 < y i) ∧ ∀ r, ∑ i ∈ T, y i * a i r = b r := by
  classical
  let x' : ι → ℝ := fun i => if i ∈ T then x i else 0
  have hx' (i : ι) : 0 ≤ x' i := by
    simp only [x']; split
    · exact (hx i ‹_›).le
    · exact le_rfl
  have hb' (r : m) : ∑ i, x' i * (a i r : ℝ) = b r := by
    rw [← hb r, ← Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [x', hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [x', hi])
  obtain ⟨y, y0, ys, ye⟩ := exists_rat_same_support a b x' hx' hb'
  have off (i : ι) (hi : i ∉ T) : y i = 0 :=
    le_antisymm (not_lt.mp fun h => by simpa [x', hi] using (ys i).mp h) (y0 i)
  refine ⟨y, fun i hi => (ys i).mpr (by simpa [x', hi] using hx i hi), fun r => ?_⟩
  rw [← ye r, Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => by simp [off i hi])]

end Core

/-- Common denominator: nonnegative rationals become natural numerators over a
positive natural denominator. -/
theorem commonDenominator {ι : Type*} [Fintype ι] (y : ι → ℚ) (hy : ∀ i, 0 ≤ y i) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : ι → ℕ, ∀ i, (n i : ℚ) = d * y i := by
  classical
  refine ⟨∏ i, (y i).den, Finset.prod_pos (fun i _ => (y i).den_pos), ?_⟩
  have h (i : ι) : ∃ k : ℕ, (k : ℚ) = (∏ j, (y j).den : ℕ) * y i := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (y j).den) (Finset.mem_univ i)
    refine ⟨c * (y i).num.toNat, ?_⟩
    have hnum : (((y i).num.toNat : ℤ) : ℚ) = (y i).num :=
      congrArg _ (Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hy i)))
    rw [hc]
    push_cast
    rw [show ((y i).num.toNat : ℚ) = (((y i).num.toNat : ℤ) : ℚ) from rfl, hnum,
      ← Rat.mul_den_eq_num]
    ring
  choose n hn using h
  exact ⟨n, hn⟩

section Bridges
open PolyCases JogoDegree

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Real decompositions -/

/-- Number of generators of a real decomposition: the sets with positive coefficient. -/
noncomputable def count (p : Finset V → ℝ) : ℕ := (univ.filter fun S => 0 < p S).card

/-- `Γ` is a real conic combination of at most `q` nonzero correlation generators
(Eq. (kappa-cone): `κ_cone(Γ) ≤ q`). -/
def ConeLe (Γ : Matrix V V ℝ) (q : ℕ) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ p ∅ = 0 ∧ count p ≤ q ∧ Γ = ∑ S, p S • X S

/-- `Γ` is a real convex combination of at most `q` correlation generators, the zero
generator included (Eq. (kappa-poly): `κ_poly(Γ) ≤ q`). -/
def PolyLe (Γ : Matrix V V ℝ) (q : ℕ) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ ∑ S, p S = 1 ∧ count p ≤ q ∧ Γ = ∑ S, p S • X S

/-- `Γ` is a real convex combination of at most `q` nonzero correlation generators
(the normalized polytope). -/
def NPolyLe (Γ : Matrix V V ℝ) (q : ℕ) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ p ∅ = 0 ∧ ∑ S, p S = 1 ∧ count p ≤ q ∧
    Γ = ∑ S, p S • X S

/-- `Γ` is a real conic combination of correlation generators with total
coefficient mass at most `ρ` (the gauge inequality `γ(Γ) ≤ ρ`). -/
def GaugeLe (Γ : Matrix V V ℝ) (ρ : ℝ) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ ∑ S, p S ≤ ρ ∧ Γ = ∑ S, p S • X S

/-! ### From lists of rows to real coefficients -/

/-- The support of a Boolean row. -/
def rowSupport (r : Row V) : Finset V := univ.filter fun i => r.member i = true

/-- The entry of a row, as in `Generator.value` and `Polytope.value`. -/
def rowVal (r : Row V) (i j : V) : ℕ := if r.member i && r.member j then r.weight else 0

/-- Real coefficients of a list of rows over the denominator `c`: the weights of the
rows with support `S`, added up. -/
noncomputable def coeff (rs : List (Row V)) (c : ℝ) (S : Finset V) : ℝ :=
  (rs.map fun r => if rowSupport r = S then (r.weight : ℝ) else 0).sum / c

private theorem total_cast {α : Type*} (l : List α) (F : α → ℕ) :
    ((total l F : ℕ) : ℝ) = (l.map fun a => (F a : ℝ)).sum := by
  simp [total, Nat.cast_list_sum, List.map_map, Function.comp_def]

private theorem total_map {α β : Type*} (l : List α) (f : α → β) (F : β → ℕ) :
    total (l.map f) F = total l (fun a => F (f a)) := by
  simp [total, List.map_map, Function.comp_def]

private theorem coeff_mul (rs : List (Row V)) (c : ℝ) (f : Finset V → ℝ) :
    ∑ S, coeff rs c S * f S = (rs.map fun r => (r.weight : ℝ) * f (rowSupport r)).sum / c := by
  simp only [coeff, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem rowVal_cast (r : Row V) (i j : V) :
    (rowVal r i j : ℝ) = r.weight * (if i ∈ rowSupport r ∧ j ∈ rowSupport r then 1 else 0) := by
  unfold rowVal rowSupport
  cases hi : r.member i <;> cases hj : r.member j <;> simp [hi, hj]

/-- A list of rows over a positive denominator `c` gives nonnegative real
coefficients with at most `rs.length` positive ones, whose matrix and mass are
the list totals divided by `c`. -/
theorem ofRows (rs : List (Row V)) (c : ℝ) (hc : 0 < c) :
    (∀ S, 0 ≤ coeff rs c S) ∧ count (coeff rs c) ≤ rs.length ∧
      (∀ i j, (∑ S, coeff rs c S • X S) i j = (total rs (fun r => rowVal r i j) : ℝ) / c) ∧
      ∑ S, coeff rs c S = (total rs (fun r => r.weight) : ℝ) / c := by
  refine ⟨fun S => div_nonneg (List.sum_nonneg (fun x hx => ?_)) hc.le, ?_, fun i j => ?_, ?_⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    split <;> positivity
  · calc count (coeff rs c) ≤ (rs.map rowSupport).toFinset.card := by
          apply Finset.card_le_card
          intro S hS
          have hp : 0 < coeff rs c S := (Finset.mem_filter.mp hS).2
          rw [List.mem_toFinset]
          refine Classical.byContradiction fun hn => ?_
          have : (rs.map fun r => if rowSupport r = S then (r.weight : ℝ) else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
            have : rowSupport r ≠ S := fun h => hn (List.mem_map.mpr ⟨r, hr, h⟩)
            simp [this]
          simp [coeff, this] at hp
      _ ≤ (rs.map rowSupport).length := List.toFinset_card_le _
      _ = rs.length := by simp
  · rw [corCone_apply, coeff_mul, total_cast]
    simp only [rowVal_cast]
  · have := coeff_mul rs c (fun _ => 1)
    simp only [mul_one] at this
    rw [this, total_cast]

private theorem coeff_empty (rs : List (Row V)) (c : ℝ) (h : ∀ r ∈ rs, ∃ i, r.member i = true) :
    coeff rs c ∅ = 0 := by
  unfold coeff
  rw [List.sum_eq_zero, zero_div]
  intro z hz
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  obtain ⟨i, hi⟩ := h r hr
  have : rowSupport r ≠ ∅ := Finset.ne_empty_of_mem (a := i) (by simp [rowSupport, hi])
  simp [this]

/-! ### From natural numerators to lists of generators and terms -/

private def gen (S : Finset V) (w : ℕ) (h : 0 < w ∧ S.Nonempty) : Generator V :=
  ⟨⟨fun i => decide (i ∈ S), w⟩, h.1, by obtain ⟨i, hi⟩ := h.2; exact ⟨i, by simpa using hi⟩⟩

private def term (S : Finset V) (w : ℕ) (h : 0 < w) : Polytope.Term V :=
  ⟨⟨fun i => decide (i ∈ S), w⟩, h⟩

/-- The generators `n S · X S` with `n S > 0`, `S ≠ ∅`. -/
private noncomputable def genList (n : Finset V → ℕ) : List (Generator V) :=
  (univ.filter fun S => 0 < n S ∧ S.Nonempty).toList.pmap (fun S h => gen S (n S) h)
    (fun _ hS => (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2)

/-- The terms `n S · X S` with `n S > 0`, the empty support included. -/
private noncomputable def termList (n : Finset V → ℕ) : List (Polytope.Term V) :=
  (univ.filter fun S => 0 < n S).toList.pmap (fun S h => term S (n S) h)
    (fun _ hS => (Finset.mem_filter.mp (Finset.mem_toList.mp hS)).2)

private theorem total_pmap {α β : Type*} {P : α → Prop} (l : List α) (f : ∀ a, P a → β)
    (H : ∀ a ∈ l, P a) (F : β → ℕ) (G : α → ℕ) (hG : ∀ a h, F (f a h) = G a) :
    total (l.pmap f H) F = (l.map G).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.pmap, total, List.map_cons, List.sum_cons] at ih ⊢
    rw [hG, ih]

/-- Entry of the matrix `∑ n S X S` (natural numbers). -/
private def natEntry (n : Finset V → ℕ) (i j : V) : ℕ :=
  ∑ S, if i ∈ S ∧ j ∈ S then n S else 0

private theorem genList_value (n : Finset V → ℕ) (i j : V) :
    total (genList n) (fun g => g.value i j) = natEntry n i j := by
  unfold genList natEntry
  rw [total_pmap _ _ _ _ (fun S => if i ∈ S ∧ j ∈ S then n S else 0)
    (fun S h => by simp [gen, Generator.value])]
  rw [Finset.sum_map_toList]
  apply Finset.sum_filter_of_ne
  intro S _ hS
  by_cases h : i ∈ S ∧ j ∈ S
  · simp only [h, and_self, if_true] at hS
    exact ⟨Nat.pos_of_ne_zero hS, ⟨i, h.1⟩⟩
  · simp [h] at hS

private theorem genList_weight (n : Finset V → ℕ) :
    total (genList n) (fun g => g.weight) = ∑ S ∈ univ.filter (fun S => 0 < n S ∧ S.Nonempty), n S := by
  unfold genList
  rw [total_pmap _ _ _ _ n (fun S h => by rfl), Finset.sum_map_toList]

private theorem genList_length (n : Finset V → ℕ) :
    (genList n).length = (univ.filter fun S => 0 < n S ∧ S.Nonempty).card := by
  simp [genList]

private theorem termList_value (n : Finset V → ℕ) (i j : V) :
    total (termList n) (fun t => Polytope.value t i j) = natEntry n i j := by
  unfold termList natEntry
  rw [total_pmap _ _ _ _ (fun S => if i ∈ S ∧ j ∈ S then n S else 0)
    (fun S h => by simp [term, Polytope.value])]
  rw [Finset.sum_map_toList]
  apply Finset.sum_filter_of_ne
  intro S _ hS
  by_cases h : i ∈ S ∧ j ∈ S
  · simp only [h, and_self, if_true] at hS
    exact Nat.pos_of_ne_zero hS
  · simp [h] at hS

private theorem termList_weight (n : Finset V → ℕ) :
    total (termList n) (fun t => t.weight) = ∑ S, n S := by
  unfold termList
  rw [total_pmap _ _ _ _ n (fun S h => by rfl), Finset.sum_map_toList]
  exact Finset.sum_filter_of_ne (fun S _ hS => Nat.pos_of_ne_zero hS)

private theorem termList_length (n : Finset V → ℕ) :
    (termList n).length = (univ.filter fun S => 0 < n S).card := by
  simp [termList]

/-! ### Rationalizing a real decomposition -/

/-- The 0/1 entries of `X S`, as rationals. -/
def ind (S : Finset V) (i j : V) : ℚ := if i ∈ S ∧ j ∈ S then 1 else 0

private theorem ind_cast (S : Finset V) (i j : V) :
    ((ind S i j : ℚ) : ℝ) = if i ∈ S ∧ j ∈ S then 1 else 0 := by
  unfold ind; split <;> simp

/-- A real decomposition `∑ x S X S = A` with real mass `∑ x S = c` (`c` rational,
`mass = true`), or without a mass equation (`mass = false`), has natural numerators
`n` over a positive denominator `d` with the same support, `∑ n S X S = d A`, and
`∑ n S = d c` when `mass = true`. -/
private theorem integerize (A : V → V → ℕ) (c : ℚ) (mass : Bool) (x : Finset V → ℝ)
    (hx : ∀ S, 0 ≤ x S) (hA : ∀ i j, ∑ S, x S * (if i ∈ S ∧ j ∈ S then 1 else 0) = (A i j : ℝ))
    (hm : mass = true → ∑ S, x S = c) :
    ∃ d : ℕ, 0 < d ∧ ∃ n : Finset V → ℕ, (∀ S, 0 < n S ↔ 0 < x S) ∧
      (∀ i j, natEntry n i j = d * A i j) ∧ (mass = true → (∑ S, n S : ℚ) = d * c) := by
  classical
  -- Rows: the entries `(i,j)`, plus the mass row `none` when `mass = true`.
  let a : Finset V → Option (V × V) → ℚ := fun S r =>
    match r with
    | none => if mass then 1 else 0
    | some (i, j) => ind S i j
  let b : Option (V × V) → ℚ := fun r =>
    match r with
    | none => if mass then c else 0
    | some (i, j) => A i j
  have hb : ∀ r, ∑ S, x S * (a S r : ℝ) = b r := by
    intro r
    rcases r with _ | ⟨i, j⟩
    · cases mass
      · simp [a, b]
      · simp [a, b, hm rfl]
    · simp only [a, b, ind_cast]
      rw [hA i j]
      simp
  obtain ⟨y, y0, ysupp, yeq⟩ := exists_rat_same_support a b x hx hb
  obtain ⟨d, hd, n, hn⟩ := commonDenominator y y0
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  refine ⟨d, hd, n, fun S => ?_, fun i j => ?_, fun h => ?_⟩
  · rw [← ysupp S]
    constructor
    · intro h
      have : (0 : ℚ) < n S := by exact_mod_cast h
      rw [hn S] at this
      exact pos_of_mul_pos_right this hdq.le
    · intro h
      have : (0 : ℚ) < n S := by rw [hn S]; exact mul_pos hdq h
      exact_mod_cast this
  · have e := yeq (some (i, j))
    simp only [a, b, ind] at e
    have : ((natEntry n i j : ℕ) : ℚ) = d * A i j := by
      simp only [natEntry, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hn]
      rw [← e, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      split <;> simp
    exact_mod_cast this
  · have e := yeq none
    simp only [a, b, h, if_true, mul_one] at e
    simp only [hn, ← Finset.mul_sum, e]

/-! ### The bridges -/

/-- Entrywise form of a real decomposition. -/
private theorem entries_of_eq {Γ : Matrix V V ℝ} {p : Finset V → ℝ} (h : Γ = ∑ S, p S • X S)
    (i j : V) : ∑ S, p S * (if i ∈ S ∧ j ∈ S then 1 else 0) = Γ i j := by
  rw [h, corCone_apply]

private theorem count_le {x : Finset V → ℝ} {n : Finset V → ℕ} (h : ∀ S, 0 < n S ↔ 0 < x S)
    (P : Finset V → Prop) [DecidablePred P] :
    (univ.filter fun S => 0 < n S ∧ P S).card ≤ count x :=
  Finset.card_le_card (fun S hS => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact (h S).mp hS.1)

/-- **Cone.** A real conic decomposition of the natural matrix `A` with at most `q`
nonzero generators exists iff the conic verifier's rational predicate holds. -/
theorem cone_iff (A : V → V → ℕ) (q : ℕ) :
    ConeLe (realMatrix A) q ↔ Verifier.Feasible A q := by
  constructor
  · rintro ⟨p, p0, -, pc, hΓ⟩
    obtain ⟨d, hd, n, hn, hent, -⟩ := integerize A 0 false p p0
      (fun i j => entries_of_eq hΓ i j) (fun h => by simp at h)
    refine ⟨d, genList n, hd, ?_, fun i j => by rw [genList_value, hent]⟩
    rw [genList_length]
    exact (count_le hn _).trans pc
  · rintro ⟨d, gs, hd, hq, eqn⟩
    have hc : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨p0, pc, pm, -⟩ := ofRows (gs.map (·.toRow)) d hc
    refine ⟨coeff (gs.map (·.toRow)) d, p0,
      coeff_empty _ _ (fun r hr => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr
        exact g.nonempty), le_trans pc (by rw [List.length_map]; exact hq), ?_⟩
    refine Matrix.ext fun i j => ?_
    rw [pm, total_map]
    change (A i j : ℝ) = (total gs (fun g => g.value i j) : ℝ) / d
    rw [eqn]
    push_cast
    field_simp

/-- **Polytope.** For `B > 0`, a real convex decomposition of `A/B` with at most
`q` generators (the zero generator allowed) exists iff `Polytope.Feasible A B q`. -/
theorem poly_iff (A : V → V → ℕ) (B : ℕ) (hB : 0 < B) (q : ℕ) :
    PolyLe ((B : ℝ)⁻¹ • realMatrix A) q ↔ Polytope.Feasible A B q := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  constructor
  · rintro ⟨p, p0, psum, pc, hΓ⟩
    obtain ⟨d, hd, n, hn, hent, hmass⟩ := integerize A B true (fun S => B * p S)
      (fun S => mul_nonneg hBr.le (p0 S))
      (fun i j => by
        have := entries_of_eq hΓ i j
        simp only [Matrix.smul_apply, realMatrix, smul_eq_mul] at this
        simp only [mul_assoc, ← Finset.mul_sum, this]
        field_simp)
      (fun _ => by rw [← Finset.mul_sum, psum]; push_cast; ring)
    have hn' (S : Finset V) : 0 < n S ↔ 0 < p S := (hn S).trans
      ⟨fun h => pos_of_mul_pos_right h hBr.le, fun h => mul_pos hBr h⟩
    refine ⟨hB, d, termList n, hd, ?_, ?_, fun i j => by rw [termList_value, hent]⟩
    · rw [termList_length]
      have := count_le hn' (fun _ => True)
      simp only [and_true] at this
      exact this.trans pc
    · rw [termList_weight]
      exact_mod_cast hmass rfl
  · rintro ⟨-, d, ts, hd, hq, hw, eqn⟩
    have hc : (0 : ℝ) < d * B := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                    positivity
    obtain ⟨p0, pc, pm, psum⟩ := ofRows (ts.map (·.toRow)) (d * B) hc
    refine ⟨coeff (ts.map (·.toRow)) (d * B), p0, ?_, le_trans pc (by rw [List.length_map]; exact hq), ?_⟩
    · rw [psum, total_map]
      change (total ts (fun t => t.weight) : ℝ) / (d * B) = 1
      rw [hw]; push_cast
      exact div_self hc.ne'
    · refine Matrix.ext fun i j => ?_
      rw [pm, total_map]
      change ((B : ℝ)⁻¹ • realMatrix A) i j = (total ts (fun t => Polytope.value t i j) : ℝ) / (d * B)
      rw [eqn]
      simp only [Matrix.smul_apply, realMatrix, smul_eq_mul]
      push_cast
      field_simp
      ring

/-- **Normalized polytope.** For `B > 0`, a real convex decomposition of `A/B` into
at most `q` nonzero generators exists iff `Lifting.NFeasible A B q`. -/
theorem npoly_iff (A : V → V → ℕ) (B : ℕ) (hB : 0 < B) (q : ℕ) :
    NPolyLe ((B : ℝ)⁻¹ • realMatrix A) q ↔ Lifting.NFeasible A B q := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  constructor
  · rintro ⟨p, p0, pe, psum, pc, hΓ⟩
    obtain ⟨d, hd, n, hn, hent, hmass⟩ := integerize A B true (fun S => B * p S)
      (fun S => mul_nonneg hBr.le (p0 S))
      (fun i j => by
        have := entries_of_eq hΓ i j
        simp only [Matrix.smul_apply, realMatrix, smul_eq_mul] at this
        simp only [mul_assoc, ← Finset.mul_sum, this]
        field_simp)
      (fun _ => by rw [← Finset.mul_sum, psum]; push_cast; ring)
    have hn' (S : Finset V) : 0 < n S ↔ 0 < p S := (hn S).trans
      ⟨fun h => pos_of_mul_pos_right h hBr.le, fun h => mul_pos hBr h⟩
    have n0 : n ∅ = 0 := Nat.eq_zero_of_not_pos fun h => lt_irrefl (0 : ℝ) (by simpa [pe] using (hn' ∅).mp h)
    refine ⟨hB, d, genList n, hd, ?_, ?_, fun i j => by rw [genList_value, hent]⟩
    · rw [genList_length]
      exact (count_le hn' _).trans pc
    · rw [genList_weight]
      have : ∑ S ∈ univ.filter (fun S => 0 < n S ∧ S.Nonempty), n S = ∑ S, n S :=
        Finset.sum_filter_of_ne (fun S _ hS => ⟨Nat.pos_of_ne_zero hS,
          Finset.nonempty_iff_ne_empty.mpr (fun he => hS (he ▸ n0))⟩)
      rw [this]
      exact_mod_cast hmass rfl
  · rintro ⟨-, d, gs, hd, hq, hw, eqn⟩
    have hc : (0 : ℝ) < d * B := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                    positivity
    obtain ⟨p0, pc, pm, psum⟩ := ofRows (gs.map (·.toRow)) (d * B) hc
    refine ⟨coeff (gs.map (·.toRow)) (d * B), p0,
      coeff_empty _ _ (fun r hr => by
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr
        exact g.nonempty), ?_, le_trans pc (by rw [List.length_map]; exact hq), ?_⟩
    · rw [psum, total_map]
      change (total gs (fun g => g.weight) : ℝ) / (d * B) = 1
      rw [hw]; push_cast
      exact div_self hc.ne'
    · refine Matrix.ext fun i j => ?_
      rw [pm, total_map]
      change ((B : ℝ)⁻¹ • realMatrix A) i j = (total gs (fun g => g.value i j) : ℝ) / (d * B)
      rw [eqn]
      simp only [Matrix.smul_apply, realMatrix, smul_eq_mul]
      push_cast
      field_simp
      ring

/-- **Gauge.** A real conic decomposition of the natural matrix `A` with total mass
at most the natural number `T` exists iff `Gauge.AtMost A T`. -/
theorem gauge_iff (A : V → V → ℕ) (T : ℕ) :
    GaugeLe (realMatrix A) T ↔ Gauge.AtMost A T := by
  classical
  constructor
  · rintro ⟨p, p0, pm, hΓ⟩
    -- Put the slack `T - ∑ p` on the zero generator.
    let x : Finset V → ℝ := fun S => p S + if S = ∅ then (T - ∑ S, p S) else 0
    have x0 (S : Finset V) : 0 ≤ x S := by
      have := p0 S
      simp only [x]; split <;> linarith
    obtain ⟨d, hd, n, -, hent, hmass⟩ := integerize A T true x x0
      (fun i j => by
        rw [show ((A i j : ℕ) : ℝ) = realMatrix A i j from rfl, ← entries_of_eq hΓ i j]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : S = ∅
        · subst hS; simp
        · simp [x, hS])
      (fun _ => by
        simp only [x, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        push_cast; ring)
    refine ⟨d, genList n, hd, ?_, fun i j => by rw [genList_value, hent]⟩
    rw [genList_weight]
    have h1 : ∑ S ∈ univ.filter (fun S => 0 < n S ∧ S.Nonempty), n S ≤ ∑ S, n S :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ∑ S, n S = d * T := by exact_mod_cast hmass rfl
    omega
  · rintro ⟨d, gs, hd, hm, eqn⟩
    have hc : (0 : ℝ) < d := by exact_mod_cast hd
    obtain ⟨p0, -, pm, psum⟩ := ofRows (gs.map (·.toRow)) d hc
    refine ⟨coeff (gs.map (·.toRow)) d, p0, ?_, ?_⟩
    · rw [psum, total_map, div_le_iff₀ hc]
      change (total gs (fun g => g.weight) : ℝ) ≤ T * d
      have : (total gs (fun g => g.weight) : ℝ) ≤ (d * T : ℕ) := by exact_mod_cast hm
      push_cast at this
      linarith
    · refine Matrix.ext fun i j => ?_
      rw [pm, total_map]
      change (A i j : ℝ) = (total gs (fun g => g.value i j) : ℝ) / d
      rw [eqn]
      push_cast
      field_simp

/-- `GaugeLe Γ ρ` is membership in the scaled polytope `ρ · COR_poly`, Eq. (gauge):
the slack goes to the zero generator. -/
theorem gaugeLe_iff_scaledPoly (Γ : Matrix V V ℝ) (ρ : ℝ) :
    GaugeLe Γ ρ ↔ ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ ∑ S, p S = ρ ∧ Γ = ∑ S, p S • X S := by
  classical
  constructor
  · rintro ⟨p, p0, pm, rfl⟩
    refine ⟨fun S => p S + if S = ∅ then ρ - ∑ S, p S else 0, fun S => ?_, ?_, ?_⟩
    · have := p0 S; dsimp only; split <;> linarith
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
    · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
      rw [Finset.sum_ite_eq' univ (∅ : Finset V)]
      have : X (∅ : Finset V) = 0 := by ext i j; simp [X]
      simp [this]
  · rintro ⟨p, p0, pm, rfl⟩
    exact ⟨p, p0, pm.le, rfl⟩

/-! ### Rational inputs `A/D` -/

theorem coneLe_smul {Γ : Matrix V V ℝ} {q : ℕ} {c : ℝ} (hc : 0 < c) :
    ConeLe (c • Γ) q ↔ ConeLe Γ q := by
  have key (c : ℝ) (hc : 0 < c) (Γ : Matrix V V ℝ) : ConeLe Γ q → ConeLe (c • Γ) q := by
    rintro ⟨p, p0, pe, pc, rfl⟩
    refine ⟨fun S => c * p S, fun S => mul_nonneg hc.le (p0 S), by simp [pe], ?_, ?_⟩
    · simpa [count, mul_pos_iff_of_pos_left hc] using pc
    · simp only [Finset.smul_sum, smul_smul]
  refine ⟨fun h => ?_, key c hc Γ⟩
  have := key c⁻¹ (inv_pos.mpr hc) _ h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

theorem gaugeLe_smul {Γ : Matrix V V ℝ} {ρ c : ℝ} (hc : 0 < c) :
    GaugeLe (c • Γ) (c * ρ) ↔ GaugeLe Γ ρ := by
  have key (c ρ : ℝ) (hc : 0 < c) (Γ : Matrix V V ℝ) : GaugeLe Γ ρ → GaugeLe (c • Γ) (c * ρ) := by
    rintro ⟨p, p0, pm, rfl⟩
    refine ⟨fun S => c * p S, fun S => mul_nonneg hc.le (p0 S), ?_, ?_⟩
    · rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left pm hc.le
    · simp only [Finset.smul_sum, smul_smul]
  refine ⟨fun h => ?_, key c ρ hc Γ⟩
  have := key c⁻¹ (c * ρ) (inv_pos.mpr hc) _ h
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← mul_assoc, inv_mul_cancel₀ hc.ne',
    one_mul] at this

/-- **Cone, rational input `A/D`.** -/
theorem cone_iff_div (A : V → V → ℕ) (D : ℕ) (hD : 0 < D) (q : ℕ) :
    ConeLe ((D : ℝ)⁻¹ • realMatrix A) q ↔ Verifier.Feasible A q := by
  rw [coneLe_smul (inv_pos.mpr (by exact_mod_cast hD)), cone_iff]

/-- **Gauge, rational input `A/D` and rational threshold `T/D`.** -/
theorem gauge_iff_div (A : V → V → ℕ) (D T : ℕ) (hD : 0 < D) :
    GaugeLe ((D : ℝ)⁻¹ • realMatrix A) ((T : ℝ) / D) ↔ Gauge.AtMost A T := by
  rw [div_eq_inv_mul, gaugeLe_smul (inv_pos.mpr (by exact_mod_cast hD)), gauge_iff]

end Bridges

end Jogo.RealRational
