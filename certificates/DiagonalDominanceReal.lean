import DiagonalDominance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Proposition 3.2 (prop:diagonal-dominance) over the reals.

`DiagonalDominance.lean` proves the proposition for numerator matrices over a
common denominator. Here Γ is a real symmetric, entrywise nonnegative,
diagonally dominant matrix, and the cone is `CorCone` of Proposition 3.1
(coefficients p : Finset V → ℝ, all subsets). The gauge μ(Γ) is the infimum of
Σ_{S≠∅} p_S over conic decompositions (`gaugeValues`).

* `realGaugeIdentity`: Σ_{S≠∅} p_S = tr Γ − Σ_{i<j} Γ_ij + Σ_S C(|S|−1,2) p_S
  for every decomposition (no hypothesis on Γ);
* `realDominant`: membership with the pair and singleton coefficients,
  the support bound, and μ(Γ) = tr Γ − Σ_{i<j} Γ_ij as the least value. -/

set_option linter.unusedSectionVars false

namespace Jogo.PolyCases
open Finset

variable {V : Type} [Fintype V] [LinearOrder V]

/-- `tr Γ`. -/
def rTrace (Γ : Matrix V V ℝ) : ℝ := ∑ i, Γ i i
/-- `∑_{i<j} Γ_ij`. -/
def rOffSum (Γ : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, if i < j then Γ i j else 0
/-- `∑_{j≠i} Γ_ij`. -/
def rOffRow (Γ : Matrix V V ℝ) (i : V) : ℝ := ∑ j, if j ≠ i then Γ i j else 0

/-- `Σ_{S≠∅} p_S`. -/
def mass (p : Finset V → ℝ) : ℝ := ∑ S, if S.Nonempty then p S else 0

/-- The values Σ_{S≠∅} p_S of all conic decompositions; μ(Γ) is their infimum. -/
def gaugeValues (Γ : Matrix V V ℝ) : Set ℝ :=
  {t | ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ Γ = ∑ S, p S • X S ∧ mass p = t}

/-- `#{ {i,j} : i<j, Γ_ij > 0 }`. -/
noncomputable def rPosPairs (Γ : Matrix V V ℝ) : ℕ :=
  (univ.filter (fun p : V × V => p.1 < p.2 ∧ 0 < Γ p.1 p.2)).card
/-- `#{ i : Γ_ii > ∑_{j≠i} Γ_ij }`. -/
noncomputable def rPosSlack (Γ : Matrix V V ℝ) : ℕ := (univ.filter (fun i => rOffRow Γ i < Γ i i)).card

private theorem sum_mem (S : Finset V) (f : V → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The identity -/

/-- `tr Γ = Σ_S |S| p_S`. -/
theorem traceComb (p : Finset V → ℝ) : rTrace (∑ S, p S • X S) = ∑ S, (S.card : ℝ) * p S := by
  simp only [rTrace, corCone_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e (i : V) : p S * (if i ∈ S ∧ i ∈ S then (1:ℝ) else 0) = if i ∈ S then p S else 0 := by
    by_cases h : i ∈ S <;> simp [h]
  simp only [e, ← sum_mem, Finset.sum_const, nsmul_eq_mul]

/-- `Σ_{i<j} Γ_ij = Σ_S C(|S|,2) p_S`. -/
theorem offSumComb (p : Finset V → ℝ) :
    rOffSum (∑ S, p S • X S) = ∑ S, ((S.card.choose 2 : ℕ) : ℝ) * p S := by
  simp only [rOffSum, corCone_apply]
  have e (i j : V) : (if i < j then ∑ S, p S * (if i ∈ S ∧ j ∈ S then (1:ℝ) else 0) else 0) =
      ∑ S, p S * (if i ∈ S then if j ∈ S then if i < j then 1 else 0 else 0 else 0) := by
    by_cases h : i < j
    · simp only [h, if_true]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    · simp [h]
  simp only [e]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [← Finset.mul_sum]
  rw [mul_comm, ← pairCount_choose S]
  congr 1
  push_cast
  rw [sum_mem S]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, if_true]; rw [sum_mem S]
  · simp [hi]

/-- **Identity of Proposition 3.2**, for every conic decomposition:
`Σ_{S≠∅} p_S = tr Γ − Σ_{i<j} Γ_ij + Σ_S C(|S|−1,2) p_S`. -/
theorem realGaugeIdentity (Γ : Matrix V V ℝ) (p : Finset V → ℝ) (h : Γ = ∑ S, p S • X S) :
    mass p = rTrace Γ - rOffSum Γ + ∑ S, (((S.card - 1).choose 2 : ℕ) : ℝ) * p S := by
  rw [h, traceComb, offSumComb, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mass]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S.Nonempty
  · have hc : (1:ℝ) + (S.card.choose 2 : ℕ) = S.card + ((S.card - 1).choose 2 : ℕ) := by
      exact_mod_cast choose_identity S.card (Finset.card_pos.mpr hS)
    rw [if_pos hS]
    linear_combination (p S) * hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Lower bound: `μ(Γ) ≥ tr Γ − Σ_{i<j} Γ_ij` for every matrix. -/
theorem realGaugeLower (Γ : Matrix V V ℝ) : ∀ t ∈ gaugeValues Γ, rTrace Γ - rOffSum Γ ≤ t := by
  rintro t ⟨p, hp, h, rfl⟩
  rw [realGaugeIdentity Γ p h]
  have : 0 ≤ ∑ S, (((S.card - 1).choose 2 : ℕ) : ℝ) * p S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hp S)
  linarith

/-! ### The pair and singleton decomposition -/

/-- `Γ_ii − ∑_{j≠i} Γ_ij`. -/
def slack (Γ : Matrix V V ℝ) (i : V) : ℝ := Γ i i - rOffRow Γ i

/-- The coefficients of the proof: `p_{i} = Γ_ii − ∑_{j≠i} Γ_ij`, `p_{ij} = Γ_ij`
for i < j, and 0 for every other set. -/
def pairCoeff (Γ : Matrix V V ℝ) (S : Finset V) : ℝ :=
  ∑ i, ((if S = {i} then slack Γ i else 0) +
    ∑ j, if S = {i, j} then (if i < j then Γ i j else 0) else 0)

variable {Γ : Matrix V V ℝ}

theorem pairCoeff_nonneg (nonneg : ∀ i j, 0 ≤ Γ i j) (dom : ∀ i, rOffRow Γ i ≤ Γ i i)
    (S : Finset V) : 0 ≤ pairCoeff Γ S := by
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ (Finset.sum_nonneg fun j _ => ?_)
  · split_ifs
    · exact sub_nonneg.mpr (dom i)
    · exact le_refl 0
  · split_ifs
    · exact nonneg i j
    · exact le_refl 0
    · exact le_refl 0

private theorem pairComb (a b : V) : (∑ S, pairCoeff Γ S • X S) a b =
    ∑ i, (slack Γ i * (if a ∈ ({i} : Finset V) ∧ b ∈ ({i} : Finset V) then 1 else 0) +
      ∑ j, (if i < j then Γ i j else 0) *
        (if a ∈ ({i, j} : Finset V) ∧ b ∈ ({i, j} : Finset V) then 1 else 0)) := by
  rw [corCone_apply]
  simp only [pairCoeff, Finset.sum_mul, add_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem singleSum (a b : V) :
    ∑ i, slack Γ i * (if a ∈ ({i} : Finset V) ∧ b ∈ ({i} : Finset V) then 1 else 0) =
      if a = b then slack Γ a else 0 := by
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ (a ∈ ({i} : Finset V) ∧ b ∈ ({i} : Finset V)) := fun ⟨h1, h2⟩ =>
      hab ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    rw [if_neg this, mul_zero]

private theorem pairSum (symm : ∀ i j, Γ i j = Γ j i) (a b : V) :
    ∑ i, ∑ j, (if i < j then Γ i j else 0) *
        (if a ∈ ({i, j} : Finset V) ∧ b ∈ ({i, j} : Finset V) then 1 else 0) =
      if a = b then rOffRow Γ a else Γ a b := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have e (i j : V) : (if i < j then Γ i j else 0) *
        (if a ∈ ({i, j} : Finset V) ∧ a ∈ ({i, j} : Finset V) then (1:ℝ) else 0) =
        (if i = a then (if a < j then Γ a j else 0) else 0) +
          (if j = a then (if i < a then Γ i a else 0) else 0) := by
      by_cases hi : i = a <;> by_cases hj : j = a
      · subst hi hj; simp
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]
    simp only [e, Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single a (fun i hi => Finset.sum_eq_zero fun j _ => by simp [hi])]
    rw [Finset.sum_congr rfl fun i _ => Fintype.sum_eq_single a (fun j hj => by simp [hj])]
    simp only [if_true, rOffRow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy a j with h | h | h
    · simp [h, ne_of_gt h, not_lt_of_lt h]
    · subst h; simp
    · simp [h, ne_of_lt h, not_lt_of_lt h, symm a j]
  · rw [if_neg hab]
    have e (i j : V) : (if i < j then Γ i j else 0) *
        (if a ∈ ({i, j} : Finset V) ∧ b ∈ ({i, j} : Finset V) then (1:ℝ) else 0) =
        (if i = a then (if j = b then (if a < b then Γ a b else 0) else 0) else 0) +
          (if i = b then (if j = a then (if b < a then Γ b a else 0) else 0) else 0) := by
      by_cases p1 : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := p1; simp [hab]
      by_cases p2 : i = b ∧ j = a
      · obtain ⟨rfl, rfl⟩ := p2; simp [hab, Ne.symm hab]
      have hn : ¬ (a ∈ ({i, j} : Finset V) ∧ b ∈ ({i, j} : Finset V)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨ha | ha, hb | hb⟩
        · exact hab (ha.trans hb.symm)
        · exact p1 ⟨ha.symm, hb.symm⟩
        · exact p2 ⟨hb.symm, ha.symm⟩
        · exact hab (ha.trans hb.symm)
      rw [if_neg hn, mul_zero]
      have z1 : (if i = a then (if j = b then (if a < b then Γ a b else 0) else 0) else 0) = 0 := by
        by_cases x : i = a
        · rw [if_pos x, if_neg fun y => p1 ⟨x, y⟩]
        · rw [if_neg x]
      have z2 : (if i = b then (if j = a then (if b < a then Γ b a else 0) else 0) else 0) = 0 := by
        by_cases x : i = b
        · rw [if_pos x, if_neg fun y => p2 ⟨x, y⟩]
        · rw [if_neg x]
      rw [z1, z2, add_zero]
    simp only [e, Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single a (fun i hi => Finset.sum_eq_zero fun j _ => by simp [hi]),
      Fintype.sum_eq_single b (fun i hi => Finset.sum_eq_zero fun j _ => by simp [hi]),
      Fintype.sum_eq_single b (fun j hj => by simp [hj]),
      Fintype.sum_eq_single a (fun j hj => by simp [hj])]
    rcases lt_trichotomy a b with h | h | h
    · simp [h, not_lt_of_lt h]
    · exact absurd h hab
    · simp [h, not_lt_of_lt h, symm a b]

/-- The pair and singleton decomposition of the proof. -/
theorem pairDecomposition (symm : ∀ i j, Γ i j = Γ j i) : Γ = ∑ S, pairCoeff Γ S • X S := by
  ext a b
  rw [pairComb, Finset.sum_add_distrib, singleSum, pairSum symm]
  by_cases hab : a = b
  · subst hab; simp [slack]
  · simp [hab]

/-- Only singletons and pairs `{i,j}` with i < j and Γ_ij ≠ 0 occur. -/
theorem pairCoeff_support (S : Finset V) (h : pairCoeff Γ S ≠ 0) :
    (∃ i, S = {i} ∧ slack Γ i ≠ 0) ∨ (∃ i j, S = {i, j} ∧ i < j ∧ Γ i j ≠ 0) := by
  by_contra hn
  push_neg at hn
  apply h
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · by_cases hS : S = {i}
    · rw [if_pos hS, hn.1 i hS]
    · rw [if_neg hS]
  · by_cases hS : S = {i, j}
    · by_cases hij : i < j
      · rw [if_pos hS, if_pos hij, hn.2 i j hS hij]
      · rw [if_pos hS, if_neg hij]
    · rw [if_neg hS]

theorem pairCoeff_small (S : Finset V) (h : pairCoeff Γ S ≠ 0) : S.card ≤ 2 := by
  rcases pairCoeff_support S h with ⟨i, rfl, -⟩ | ⟨i, j, rfl, -, -⟩
  · simp
  · exact Finset.card_le_two

/-- **Proposition 3.2 over the reals.** A real symmetric, entrywise
nonnegative, diagonally dominant matrix lies in `COR_cone(n)` with the
pair and singleton coefficients, at most
`#{i<j : Γ_ij > 0} + #{i : Γ_ii > ∑_{j≠i} Γ_ij}` of them nonzero, and
`μ(Γ) = tr Γ − ∑_{i<j} Γ_ij` is the least coefficient sum over all conic
decompositions. -/
theorem realDominant (symm : ∀ i j, Γ i j = Γ j i) (nonneg : ∀ i j, 0 ≤ Γ i j)
    (dom : ∀ i, rOffRow Γ i ≤ Γ i i) :
    (∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ Γ = ∑ S, p S • X S ∧
      (∀ S, p S ≠ 0 → S.card ≤ 2) ∧
      (univ.filter (fun S => p S ≠ 0)).card ≤ rPosPairs Γ + rPosSlack Γ) ∧
    IsLeast (gaugeValues Γ) (rTrace Γ - rOffSum Γ) := by
  have dec := pairDecomposition symm
  have pos := pairCoeff_nonneg nonneg dom
  refine ⟨⟨pairCoeff Γ, pos, dec, pairCoeff_small, ?_⟩, ⟨⟨pairCoeff Γ, pos, dec, ?_⟩,
    fun t ht => realGaugeLower Γ t ht⟩⟩
  · calc _ ≤ ((univ.filter (fun p : V × V => p.1 < p.2 ∧ 0 < Γ p.1 p.2)).image
            (fun p => ({p.1, p.2} : Finset V)) ∪
          (univ.filter (fun i => rOffRow Γ i < Γ i i)).image (fun i => ({i} : Finset V))).card := by
          apply Finset.card_le_card
          intro S hS
          rcases pairCoeff_support S (Finset.mem_filter.mp hS).2 with
            ⟨i, rfl, hs⟩ | ⟨i, j, rfl, hij, hg⟩
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, ?_, rfl⟩)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (dom i) fun e => hs ?_⟩
            simp only [slack, e, sub_self]
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, lt_of_le_of_ne (nonneg i j) (Ne.symm hg)⟩, rfl⟩)
      _ ≤ _ := (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  · rw [realGaugeIdentity Γ _ dec, add_eq_left]
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hz : pairCoeff Γ S = 0
    · rw [hz, mul_zero]
    · have := pairCoeff_small S hz
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

/-- Membership part of Proposition 3.2 over the reals, in the form of Eq. (corcone). -/
theorem realDominantCorCone (symm : ∀ i j, Γ i j = Γ j i) (nonneg : ∀ i j, 0 ≤ Γ i j)
    (dom : ∀ i, rOffRow Γ i ≤ Γ i i) : CorCone Γ :=
  ⟨pairCoeff Γ, pairCoeff_nonneg nonneg dom, pairDecomposition symm⟩

end Jogo.PolyCases
