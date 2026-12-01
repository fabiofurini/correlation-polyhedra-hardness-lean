import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Gauge
import Construction
import Verifier
import CorrelationCone

/-! Proposition 3.2 (prop:diagonal-dominance), Corollary 3.3
(cor:sum-vs-support) and the clique remark of Section 3.1 of the
paper, in the common-denominator representation of the conic verifier.

A matrix is a numerator matrix `A : V → V → ℕ` in units of `1/D` for an
arbitrary positive common denominator `D`; entrywise nonnegativity is thus
built into the representation. `Gauge.AtMost A B` says that the correlation
gauge of `A/D` is at most `B/D`, and `Verifier.Feasible A q` that `A/D` is a
conic combination of at most `q` nonzero generators. The order on `V` is used
only to state the sums over `i < j`. -/

set_option linter.unusedSectionVars false

namespace Jogo.PolyCases
open Finset JogoDegree

variable {V : Type} [Fintype V] [LinearOrder V] {α : Type}

/-- `tr Γ`. -/
def trace (A : V → V → ℕ) : ℕ := ∑ i, A i i

/-- `∑_{i<j} Γ_ij`. -/
def offSum (A : V → V → ℕ) : ℕ := ∑ i, ∑ j, if i < j then A i j else 0

/-- `∑_{j ≠ i} Γ_ij`. -/
def offRow (A : V → V → ℕ) (i : V) : ℕ := ∑ j, if j ≠ i then A i j else 0

def Symm (A : V → V → ℕ) : Prop := ∀ i j, A i j = A j i

/-- Diagonal dominance: `Γ_ii ≥ ∑_{j≠i} Γ_ij` for every `i`. -/
def DiagDominant (A : V → V → ℕ) : Prop := ∀ i, offRow A i ≤ A i i

/-- `#{ {i,j} : i<j, Γ_ij > 0 }`. -/
def posPairs (A : V → V → ℕ) : ℕ :=
  (univ.filter (fun p : V × V => p.1 < p.2 ∧ 0 < A p.1 p.2)).card

/-- `#{ i : Γ_ii > ∑_{j≠i} Γ_ij }`. -/
def posSlack (A : V → V → ℕ) : ℕ := (univ.filter (fun i => offRow A i < A i i)).card

/-- Support of a generator. -/
def supp (g : Generator V) : Finset V := univ.filter (fun i => g.member i = true)

/-! ### List sums -/

theorem total_cons (x : α) (xs : List α) (f : α → ℕ) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_append (xs ys : List α) (f : α → ℕ) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_add' (xs : List α) (f g : α → ℕ) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_sum {ι : Type} (s : Finset ι) (xs : List α) (f : α → ι → ℕ) :
    total xs (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, total xs (fun x => f x i) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total_cons, ih, Finset.sum_add_distrib]

theorem total_map_toList {β : Type} (s : Finset β) (f : β → α) (h : α → ℕ) :
    total (s.toList.map f) h = ∑ x ∈ s, h (f x) := by
  simp only [total, List.map_map]
  exact Finset.sum_map_toList s (h ∘ f)

theorem total_zero (xs : List α) (f : α → ℕ) (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_ite (c : Prop) [Decidable c] (xs : List α) (f : α → ℕ) :
    (if c then total xs f else 0) = total xs (fun x => if c then f x else 0) := by
  by_cases hc : c
  · simp [hc]
  · simp only [hc, if_false]
    exact (total_zero xs _ (fun _ _ => rfl)).symm

theorem le_total (xs : List α) (f : α → ℕ) (x : α) (hx : x ∈ xs) : f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h; omega

theorem countP_total (xs : List α) (p : α → Bool) :
    xs.countP p = total xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.countP_cons, total_cons, ih, Nat.add_comm]

/-! ### Counting pairs -/

/-- `2 · #{(i,j) ∈ S² : i<j} + |S| = |S|²`. -/
theorem pairCount (S : Finset V) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if i < j then 1 else 0) + S.card = S.card * S.card := by
  have tri : ∀ i j : V, (1 : ℕ) =
      (if i < j then 1 else 0) + (if j < i then 1 else 0) + (if i = j then 1 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_lt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_lt h]
  have total1 : S.card * S.card = ∑ i ∈ S, ∑ j ∈ S, (1 : ℕ) := by simp
  have expand : ∑ i ∈ S, ∑ j ∈ S, (1:ℕ) = ∑ i ∈ S, ∑ j ∈ S,
      ((if i < j then 1 else 0) + (if j < i then 1 else 0) + (if i = j then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tri i j
  rw [total1, expand]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then (1:ℕ) else 0)]
  have diag : ∑ i ∈ S, ∑ j ∈ S, (if i = j then (1:ℕ) else 0) = S.card := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [Finset.sum_ite_eq, if_pos hi])]
    simp
  rw [diag]
  ring

theorem pairCount_choose (S : Finset V) :
    (∑ i ∈ S, ∑ j ∈ S, if i < j then 1 else 0) = S.card.choose 2 := by
  have h := pairCount S
  rw [Nat.choose_two_right]
  generalize (∑ i ∈ S, ∑ j ∈ S, if i < j then 1 else 0) = P at h ⊢
  generalize S.card = n at h ⊢
  have e : n * (n - 1) = 2 * P := by
    rw [Nat.mul_sub_one]; omega
  rw [e]; omega

theorem choose_identity (k : ℕ) (hk : 1 ≤ k) : 1 + k.choose 2 = k + (k - 1).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := Nat.choose_succ_succ' m 1
  rw [Nat.choose_one_right] at h
  rw [show (2 : ℕ) = 1 + 1 from rfl, h, Nat.add_sub_cancel]
  omega

/-! ### Per-generator traces -/

theorem mem_supp (g : Generator V) (i : V) : i ∈ supp g ↔ g.member i = true := by
  simp [supp]

theorem supp_pos (g : Generator V) : 1 ≤ (supp g).card := by
  obtain ⟨x, hx⟩ := g.nonempty
  exact Finset.card_pos.mpr ⟨x, (mem_supp g x).mpr hx⟩

theorem diagGen (g : Generator V) : ∑ i, g.value i i = (supp g).card * g.weight := by
  have : ∀ i, g.value i i = if i ∈ supp g then g.weight else 0 := by
    intro i
    by_cases h : g.member i = true <;> simp [Generator.value, mem_supp, h]
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Nat.nsmul_eq_mul]

theorem pairGen (g : Generator V) :
    ∑ i, ∑ j, (if i < j then g.value i j else 0) = (supp g).card.choose 2 * g.weight := by
  rw [← pairCount_choose, supp]
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  by_cases hi : g.member i = true
  · simp only [hi, if_true, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : g.member j = true <;> by_cases hij : i < j <;>
      simp [Generator.value, hi, hj, hij]
  · simp [hi, Generator.value]

/-! ### The identity in the proof of Proposition 3.2 -/

/-- For every conic decomposition (numerators `d·Γ`, weights `p_S`):
`∑ p_S + ∑_{i<j} Γ_ij = tr Γ + ∑ C(|S|-1,2) p_S`, written without subtraction. -/
theorem gaugeIdentity (A : V → V → ℕ) (d : ℕ) (gs : List (Generator V))
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d * A i j) :
    total gs (fun g => g.weight) + d * offSum A =
      d * trace A + total gs (fun g => ((supp g).card - 1).choose 2 * g.weight) := by
  have tr : d * trace A = total gs (fun g => (supp g).card * g.weight) := by
    rw [trace, Finset.mul_sum]
    simp_rw [← eqn]
    rw [← total_sum]
    simp_rw [diagGen]
  have off : d * offSum A = total gs (fun g => (supp g).card.choose 2 * g.weight) := by
    rw [offSum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero, ← eqn, total_ite]
    simp_rw [← total_sum, pairGen]
  rw [tr, off, ← total_add', ← total_add']
  congr 1
  funext g
  have := choose_identity _ (supp_pos g)
  calc g.weight + (supp g).card.choose 2 * g.weight
      = (1 + (supp g).card.choose 2) * g.weight := by ring
    _ = ((supp g).card + ((supp g).card - 1).choose 2) * g.weight := by rw [this]
    _ = _ := by ring

/-- Lower bound of Proposition 3.2: `μ(Γ) ≥ tr Γ - ∑_{i<j} Γ_ij`, for every matrix. -/
theorem gaugeLowerBound {A : V → V → ℕ} {B : ℕ} (h : Gauge.AtMost A B) :
    trace A ≤ B + offSum A := by
  obtain ⟨d, gs, hd, hm, eqn⟩ := h
  have id := gaugeIdentity A d gs eqn
  have : d * trace A ≤ d * (B + offSum A) := by rw [Nat.mul_add]; omega
  exact Nat.le_of_mul_le_mul_left this hd

/-! ### The decomposition into singletons and pairs -/

def rval (r : Row V) (i j : V) : ℕ := if r.member i && r.member j then r.weight else 0

theorem ofRows (rs : List (Row V)) (ne : ∀ r ∈ rs, 0 < r.weight → ∃ x, r.member x = true) :
    ∃ gs : List (Generator V), gs.length = rs.countP (fun r => 0 < r.weight) ∧
      (∀ i j, total gs (fun g => g.value i j) = total rs (fun r => rval r i j)) ∧
      ∀ g ∈ gs, g.toRow ∈ rs := by
  induction rs with
  | nil => exact ⟨[], rfl, fun _ _ => rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨gs, hl, hv, hm⟩ := ih (fun x hx => ne x (by simp [hx]))
    by_cases hp : 0 < r.weight
    · refine ⟨⟨r, hp, ne r (by simp) hp⟩ :: gs, ?_, ?_, ?_⟩
      · simp [List.countP_cons, hp, hl]
      · intro i j
        rw [total_cons, total_cons, hv]
        rfl
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | h
        · simp
        · simp [hm g h]
    · have hz : r.weight = 0 := by omega
      refine ⟨gs, ?_, ?_, ?_⟩
      · simp [List.countP_cons, hz, hl]
      · intro i j
        rw [total_cons, hv]
        simp [rval, hz]
      · intro g hg; simp [hm g hg]

def pairRow (A : V → V → ℕ) (p : V × V) : Row V :=
  ⟨fun k => decide (k = p.1 ∨ k = p.2), if p.1 < p.2 then A p.1 p.2 else 0⟩

def singleRow (A : V → V → ℕ) (i : V) : Row V :=
  ⟨fun k => decide (k = i), A i i - offRow A i⟩

noncomputable def rows (A : V → V → ℕ) : List (Row V) :=
  (univ : Finset (V × V)).toList.map (pairRow A) ++ (univ : Finset V).toList.map (singleRow A)

theorem rows_total (A : V → V → ℕ) (h : Row V → ℕ) :
    total (rows A) h = (∑ i, ∑ j, h (pairRow A (i, j))) + ∑ i, h (singleRow A i) := by
  rw [rows, total_append, total_map_toList, total_map_toList, Fintype.sum_prod_type]

theorem singleValue (A : V → V → ℕ) (a b : V) :
    ∑ i, rval (singleRow A i) a b = if a = b then A a a - offRow A a else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [rval, singleRow]
  · simp only [hab, if_false]
    apply Finset.sum_eq_zero
    intro i _
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [rval, singleRow]

theorem pairValue_lt (A : V → V → ℕ) {a b : V} (hab : a < b) :
    ∑ i, ∑ j, rval (pairRow A (i, j)) a b = A a b := by
  have key : ∀ i j, rval (pairRow A (i, j)) a b = if i = a then (if j = b then A a b else 0) else 0 := by
    intro i j
    have nab : a ≠ b := ne_of_lt hab
    by_cases hi : i = a
    · subst hi
      by_cases hj : j = b
      · subst hj; simp [rval, pairRow, hab]
      · have : ¬ (b = i ∨ b = j) := by
          rintro (h | h)
          · exact nab h.symm
          · exact hj h.symm
        simp [rval, pairRow, hj, this]
    · by_cases hj : j = a
      · subst hj
        by_cases hb : b = i
        · subst hb; simp [rval, pairRow, hi, not_lt_of_lt hab]
        · simp [rval, pairRow, hi, hb, Ne.symm nab]
      · have : ¬ (a = i ∨ a = j) := by
          rintro (h | h)
          · exact hi h.symm
          · exact hj h.symm
        simp [rval, pairRow, hi, this]
  simp_rw [key]
  simp

theorem pairValue_diag (A : V → V → ℕ) (symm : Symm A) (a : V) :
    ∑ i, ∑ j, rval (pairRow A (i, j)) a a = offRow A a := by
  have key : ∀ i j, rval (pairRow A (i, j)) a a =
      (if i = a then (if a < j then A a j else 0) else 0) +
        (if j = a then (if i < a then A a i else 0) else 0) := by
    intro i j
    by_cases hi : i = a <;> by_cases hj : j = a
    · subst hi; subst hj; simp [rval, pairRow]
    · subst hi; simp [rval, pairRow, hj]
    · subst hj; simp [rval, pairRow, hi, symm i j]
    · have : ¬ (a = i ∨ a = j) := by
        rintro (h | h)
        · exact hi h.symm
        · exact hj h.symm
      simp [rval, pairRow, hi, hj, this]
  simp_rw [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = a then (if a < j then A a j else 0) else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [offRow, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy a j with h | h | h
  · simp [h, not_lt_of_lt h, ne_of_gt h]
  · subst h; simp
  · simp [h, not_lt_of_lt h, ne_of_lt h]

theorem rowsValue (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) (a b : V) :
    total (rows A) (fun r => rval r a b) = A a b := by
  have sym (x y : V) : total (rows A) (fun r => rval r x y) = total (rows A) (fun r => rval r y x) := by
    congr 1; funext r; simp [rval, Bool.and_comm]
  rcases lt_trichotomy a b with h | h | h
  · rw [rows_total, pairValue_lt A h, singleValue, if_neg (ne_of_lt h)]; rfl
  · subst h
    rw [rows_total, pairValue_diag A symm, singleValue, if_pos rfl]
    have := dom a
    omega
  · rw [sym, rows_total, pairValue_lt A h, singleValue, if_neg (ne_of_lt h), symm]; rfl

theorem rows_count (A : V → V → ℕ) :
    (rows A).countP (fun r => 0 < r.weight) = posPairs A + posSlack A := by
  rw [countP_total, rows_total, posPairs, posSlack, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : i < j <;> simp [pairRow, h]
  · apply Finset.sum_congr rfl; intro i _
    simp [singleRow]

theorem rows_nonempty (A : V → V → ℕ) : ∀ r ∈ rows A, 0 < r.weight → ∃ x, r.member x = true := by
  intro r hr _
  simp only [rows, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨p, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact ⟨p.1, by simp [pairRow]⟩
  · exact ⟨i, by simp [singleRow]⟩

theorem rows_small (A : V → V → ℕ) (g : Generator V) (hg : g.toRow ∈ rows A) :
    (supp g).card ≤ 2 := by
  simp only [rows, List.mem_append, List.mem_map] at hg
  rcases hg with ⟨p, -, e⟩ | ⟨i, -, e⟩
  · have sub : supp g ⊆ {p.1, p.2} := by
      intro k hk
      rw [mem_supp, ← e] at hk
      simpa [pairRow] using hk
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  · have sub : supp g ⊆ {i} := by
      intro k hk
      rw [mem_supp, ← e] at hk
      simpa [singleRow] using hk
    exact (Finset.card_le_card sub).trans (by simp)

/-- The decomposition `Γ = ∑_{i<j} Γ_ij X_{ij} + ∑_i (Γ_ii - ∑_{j≠i} Γ_ij) X_{i}`. -/
theorem dominantDecomposition (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) :
    ∃ gs : List (Generator V), gs.length = posPairs A + posSlack A ∧
      (∀ i j, total gs (fun g => g.value i j) = A i j) ∧
      total gs (fun g => g.weight) + offSum A = trace A := by
  obtain ⟨gs, hl, hv, hm⟩ := ofRows (rows A) (rows_nonempty A)
  have eqn : ∀ i j, total gs (fun g => g.value i j) = 1 * A i j := by
    intro i j; rw [hv, rowsValue A symm dom, Nat.one_mul]
  refine ⟨gs, hl.trans (rows_count A), fun i j => (eqn i j).trans (Nat.one_mul _), ?_⟩
  have id := gaugeIdentity A 1 gs eqn
  have zero : total gs (fun g => ((supp g).card - 1).choose 2 * g.weight) = 0 := by
    apply total_zero
    intro g hg
    have := rows_small A g (hm g hg)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.zero_mul]
  omega

/-- **Proposition 3.2, membership and Carathéodory bound.** An entrywise
nonnegative, symmetric, diagonally dominant matrix lies in the cone, with
`κ(Γ) ≤ #{i<j : Γ_ij>0} + #{i : Γ_ii > ∑_{j≠i} Γ_ij}`. -/
theorem dominantFeasible (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) :
    Verifier.Feasible A (posPairs A + posSlack A) := by
  obtain ⟨gs, hl, hv, -⟩ := dominantDecomposition A symm dom
  exact ⟨1, gs, Nat.one_pos, hl.le, fun i j => (hv i j).trans (Nat.one_mul _).symm⟩

/-- **Proposition 3.2, gauge.** For such a matrix and every threshold `B`,
`μ(Γ) ≤ B ↔ tr Γ - ∑_{i<j} Γ_ij ≤ B`. -/
theorem dominantAtMost_iff (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) (B : ℕ) :
    Gauge.AtMost A B ↔ trace A ≤ B + offSum A := by
  refine ⟨gaugeLowerBound, fun hB => ?_⟩
  obtain ⟨gs, -, hv, hw⟩ := dominantDecomposition A symm dom
  exact ⟨1, gs, Nat.one_pos, by omega, fun i j => (hv i j).trans (Nat.one_mul _).symm⟩

/-- **Proposition 3.2, gauge as a minimum.** `μ(Γ) = tr Γ - ∑_{i<j} Γ_ij`. -/
theorem dominantGauge (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) :
    Minimum (Gauge.AtMost A) (trace A - offSum A) := by
  refine ⟨(dominantAtMost_iff A symm dom _).mpr (by omega), fun t ht => ?_⟩
  have := gaugeLowerBound ht
  omega

/-- Proposition 3.2 over the reals: the real matrix of a symmetric diagonally
dominant numerator matrix is a point of `COR_cone(n)` (Eq. (corcone)). -/
theorem dominantCorCone (A : V → V → ℕ) (symm : Symm A) (dom : DiagDominant A) :
    CorCone (realMatrix A) :=
  feasibleCorCone (dominantFeasible A symm dom)

/-! ### Corollary 3.3 -/

/-- The matrix of Theorem 2.5 in units of `1/B`: diagonal `B + deg_w(i)`,
off-diagonal `w_ij`. It is the entry formula of `Jogo.target` (`Jogo.targetEntry`). -/
def ewcdMatrix (vs : List V) (B : ℕ) (w : V → V → ℕ) (i j : V) : ℕ :=
  if i = j then B + degree vs w i else w i j

theorem targetEntry' (vs : List V) (B : ℕ) (w : V → V → ℕ) (r c : Fin vs.length) :
    ((target vs B w)[r.val]'(by simp [target]))[c.val]? = some (ewcdMatrix vs B w vs[r] vs[c]) :=
  targetEntry vs B w r c

theorem degree_eq (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (w : V → V → ℕ) (i : V) :
    degree vs w i = ∑ j, if j ≠ i then w i j else 0 := by
  have huniv : vs.toFinset = univ := by
    ext x; simp [allV]
  rw [degree, total, ← List.sum_toFinset _ nd, huniv]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem ewcd_offRow (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (B : ℕ) (w : V → V → ℕ)
    (i : V) : offRow (ewcdMatrix vs B w) i = degree vs w i := by
  rw [degree_eq vs nd allV, offRow]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h]
  · simp [h, ewcdMatrix, Ne.symm h]

theorem ewcd_symm (vs : List V) (B : ℕ) (w : V → V → ℕ) (symm : Symm w) :
    Symm (ewcdMatrix vs B w) := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · simp [ewcdMatrix, h, Ne.symm h, symm i j]

/-- Off-diagonal row sums of a symmetric matrix count every pair twice. -/
theorem offRow_sum (A : V → V → ℕ) (symm : Symm A) : ∑ i, offRow A i = 2 * offSum A := by
  have tri : ∀ i j, (if j ≠ i then A i j else 0) =
      (if i < j then A i j else 0) + (if j < i then A j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_gt h, not_lt_of_lt h]
    · simp [h]
    · simp [h, ne_of_lt h, not_lt_of_lt h, symm i j]
  simp_rw [offRow, tri, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then A j i else 0), offSum]
  ring

theorem ewcd_offSum (vs : List V) (B : ℕ) (w : V → V → ℕ) :
    offSum (ewcdMatrix vs B w) = offSum w := by
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases h : i < j
  · simp [h, ewcdMatrix, ne_of_lt h]
  · simp [h]

/-- **Corollary 3.3, structure.** The matrix is strictly diagonally dominant,
with `Γ_ii - ∑_{j≠i} Γ_ij = 1` in units of `1/B`. Entries are natural numbers,
hence nonnegative. -/
theorem ewcdDominant (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (B : ℕ) (hB : 0 < B)
    (w : V → V → ℕ) (i : V) :
    offRow (ewcdMatrix vs B w) i < ewcdMatrix vs B w i i ∧
      ewcdMatrix vs B w i i - offRow (ewcdMatrix vs B w) i = B := by
  rw [ewcd_offRow vs nd allV]
  simp only [ewcdMatrix, eq_self_iff_true, ite_true]
  constructor <;> omega

/-- **Corollary 3.3, gauge.** In units of `1/B`,
`μ(Γ) = n + ∑_{i<j} w_ij`, i.e. `n·B + ∑_{i<j} w_ij` numerators. -/
theorem ewcdGauge (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (B : ℕ) (hB : 0 < B)
    (w : V → V → ℕ) (symm : Symm w) :
    Minimum (Gauge.AtMost (ewcdMatrix vs B w)) (vs.length * B + offSum w) := by
  have dom : DiagDominant (ewcdMatrix vs B w) :=
    fun i => (ewcdDominant vs nd allV B hB w i).1.le
  have h := dominantGauge _ (ewcd_symm vs B w symm) dom
  have tr : trace (ewcdMatrix vs B w) = vs.length * B + 2 * offSum w := by
    have hcard : vs.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup nd, ← Finset.card_univ]
      congr 1; ext x; simp [allV]
    have diag : ∀ i, ewcdMatrix vs B w i i = B + offRow w i := fun i => by
      simp [ewcdMatrix, degree_eq vs nd allV, offRow]
    simp only [trace, diag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul, offRow_sum w symm, hcard]
  rw [tr, ewcd_offSum] at h
  have e : vs.length * B + 2 * offSum w - offSum w = vs.length * B + offSum w := by omega
  rwa [e] at h

/-- Conic certificates for the EWCD matrix are exactly the `RawCone` certificates. -/
theorem rawCone_iff (vs : List V) (B : ℕ) (w : V → V → ℕ) (q : ℕ) :
    RawCone vs B w q ↔ Verifier.Feasible (ewcdMatrix vs B w) q := by
  have e : ∀ d : ℕ, ∀ i j, d * ewcdMatrix vs B w i j =
      if i = j then d * (B + degree vs w i) else d * w i j := by
    intro d i j; by_cases h : i = j <;> simp [ewcdMatrix, h]
  simp only [RawCone, Verifier.Feasible, e]

/-- **Corollary 3.3, hardness** (Theorem 2.5, `Jogo.reduction`): deciding
`κ(Γ) ≤ q` on this family encodes EWCD with `q = n + k`. -/
theorem ewcdHardness (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) (B : ℕ) (hB : 0 < B)
    (w : V → V → ℕ) (k : ℕ) :
    EWCD w k ↔ Verifier.Feasible (ewcdMatrix vs B w) (vs.length + k) :=
  (reduction vs nd allV B hB w k).trans (rawCone_iff vs B w _)

/-- Edge-list weights are symmetric, so Corollary 3.3 applies to every EWCD
instance produced from an edge list. -/
theorem graphWeight_symm (es : List (Edge V)) : Symm (graphWeight es) := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · simp only [graphWeight, h, Ne.symm h, if_false, mass]
    congr 1; funext a
    simp [entry, Bool.and_comm]

/-! ### Supports of positive generators are cliques -/

/-- Every generator with a positive coefficient in a conic decomposition has
a support which is a clique of the support graph `G_Γ`. -/
theorem supportClique {A : V → V → ℕ} {d : ℕ} {gs : List (Generator V)}
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d * A i j) :
    ∀ g ∈ gs, ∀ i j, g.member i = true → g.member j = true → 0 < A i j := by
  intro g hg i j hi hj
  have h := le_total gs (fun g => g.value i j) g hg
  rw [eqn] at h
  simp [Generator.value, hi, hj] at h
  have := g.positive
  exact Nat.pos_of_ne_zero (fun hz => by rw [hz, Nat.mul_zero] at h; omega)

/-- With clique number at most `ω₀`, every positive generator has at most
`ω₀` vertices, so all candidate supports lie among the vertex sets of size at
most `ω₀`. -/
theorem boundedClique {A : V → V → ℕ} {q ω₀ : ℕ} (h : Verifier.Feasible A q)
    (clique : ∀ S : Finset V, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < A i j) → S.card ≤ ω₀) :
    ∃ (d : ℕ) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
      (∀ i j, total gs (fun g => g.value i j) = d * A i j) ∧ ∀ g ∈ gs, (supp g).card ≤ ω₀ := by
  obtain ⟨d, gs, hd, hq, eqn⟩ := h
  refine ⟨d, gs, hd, hq, eqn, fun g hg => clique _ ?_⟩
  intro i hi j hj _
  exact supportClique eqn g hg i j ((mem_supp g i).mp hi) ((mem_supp g j).mp hj)

end Jogo.PolyCases
