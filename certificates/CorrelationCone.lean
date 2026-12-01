import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.StarOrdered
import Mathlib.Data.Matrix.Notation
import Verifier

/-! Proposition 3.1 (prop:cp) of the paper.

`CorCone Γ` is Eq. (corcone): a real matrix is a nonnegative combination of
all correlation generators `X S = x_S x_Sᵀ`, `S ⊆ V`. Every such matrix is
completely positive, hence positive semidefinite and entrywise nonnegative,
and every off-diagonal entry is at most both diagonal entries. The matrix
[[1,2],[2,4]] is completely positive but violates the last inequality.
`feasibleCorCone` connects the conic verifier representation (integer
numerators over a common denominator) to the real cone. -/

set_option linter.unusedSectionVars false

namespace Jogo.PolyCases
open Matrix Finset JogoDegree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The correlation generator `X_S = x_S x_Sᵀ`. -/
def X (S : Finset V) : Matrix V V ℝ := fun i j => if i ∈ S ∧ j ∈ S then 1 else 0

/-- `COR_cone(n)`, Eq. (corcone): nonnegative combinations of all generators. -/
def CorCone (Γ : Matrix V V ℝ) : Prop :=
  ∃ p : Finset V → ℝ, (∀ S, 0 ≤ p S) ∧ Γ = ∑ S, p S • X S

/-- Complete positivity: `Γ = M Mᵀ` with an entrywise nonnegative `n × k` matrix `M`. -/
def CompletelyPositive (Γ : Matrix V V ℝ) : Prop :=
  ∃ (k : ℕ) (M : Matrix V (Fin k) ℝ), (∀ i c, 0 ≤ M i c) ∧ Γ = M * Mᵀ

theorem corCone_apply (p : Finset V → ℝ) (i j : V) :
    (∑ S, p S • X S) i j = ∑ S, p S * (if i ∈ S ∧ j ∈ S then 1 else 0) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, X, smul_eq_mul]

/-- First claim of Proposition 3.1: the paper's matrix with columns `√p_S x_S`. -/
theorem completelyPositive {Γ : Matrix V V ℝ} (h : CorCone Γ) : CompletelyPositive Γ := by
  obtain ⟨p, hp, rfl⟩ := h
  let e := Fintype.equivFin (Finset V)
  let col (S : Finset V) (i : V) : ℝ := Real.sqrt (p S) * (if i ∈ S then 1 else 0)
  refine ⟨Fintype.card (Finset V), fun i c => col (e.symm c) i, ?_, ?_⟩
  · intro i c
    apply mul_nonneg (Real.sqrt_nonneg _)
    split <;> norm_num
  · ext i j
    rw [corCone_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Eq.trans ?_ (Equiv.sum_comp e.symm (fun S => col S i * col S j)).symm
    apply Finset.sum_congr rfl
    intro S _
    have hs := Real.mul_self_sqrt (hp S)
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [col, hi, hj, hs]

theorem CompletelyPositive.posSemidef {Γ : Matrix V V ℝ} (h : CompletelyPositive Γ) :
    Γ.PosSemidef := by
  obtain ⟨k, M, -, rfl⟩ := h
  have := Matrix.posSemidef_self_mul_conjTranspose M
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem CompletelyPositive.nonneg {Γ : Matrix V V ℝ} (h : CompletelyPositive Γ) (i j : V) :
    0 ≤ Γ i j := by
  obtain ⟨k, M, hM, rfl⟩ := h
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (hM i c) (hM j c)

/-- Eq. (entries): an off-diagonal entry sums over fewer generators than a diagonal one. -/
theorem entry_le_diag {Γ : Matrix V V ℝ} (h : CorCone Γ) (i j : V) : Γ i j ≤ Γ i i := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [corCone_apply, corCone_apply]
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (hp S)
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

theorem corCone_symm {Γ : Matrix V V ℝ} (h : CorCone Γ) (i j : V) : Γ i j = Γ j i := by
  obtain ⟨p, hp, rfl⟩ := h
  rw [corCone_apply, corCone_apply]
  apply Finset.sum_congr rfl
  intro S _
  simp only [and_comm]

/-- **Proposition 3.1.** Every matrix of the correlation cone is completely
positive, positive semidefinite, entrywise nonnegative, and satisfies
`Γ_ij ≤ min(Γ_ii, Γ_jj)`. -/
theorem prop_cp {Γ : Matrix V V ℝ} (h : CorCone Γ) :
    CompletelyPositive Γ ∧ Γ.PosSemidef ∧ (∀ i j, 0 ≤ Γ i j) ∧
      ∀ i j, Γ i j ≤ min (Γ i i) (Γ j j) := by
  have cp := completelyPositive h
  refine ⟨cp, cp.posSemidef, cp.nonneg, fun i j => le_min (entry_le_diag h i j) ?_⟩
  rw [corCone_symm h i j]
  exact entry_le_diag h j i

/-- The counterexample `[[1,2],[2,4]]` in the proof of Proposition 3.1. -/
def cpExample : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]

/-- `[[1,2],[2,4]] = v vᵀ` with `v = (1,2) ≥ 0` is completely positive, yet
its off-diagonal entry exceeds a diagonal entry, so it is not in the cone. -/
theorem cpExample_spec :
    CompletelyPositive cpExample ∧ cpExample 0 0 < cpExample 0 1 ∧ ¬ CorCone cpExample := by
  have cp : CompletelyPositive cpExample := by
    refine ⟨1, !![1; 2], ?_, ?_⟩
    · intro i c
      fin_cases i <;> fin_cases c <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [cpExample, Matrix.mul_apply]
  have lt : cpExample 0 0 < cpExample 0 1 := by norm_num [cpExample]
  exact ⟨cp, lt, fun h => absurd (entry_le_diag h 0 1) (not_le.mpr lt)⟩

/-! Closure properties of the cone, used to transport conic certificates. -/

theorem corCone_zero : CorCone (0 : Matrix V V ℝ) :=
  ⟨fun _ => 0, fun _ => le_refl _, by simp⟩

theorem corCone_add {Γ Δ : Matrix V V ℝ} (h : CorCone Γ) (k : CorCone Δ) : CorCone (Γ + Δ) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := k
  refine ⟨p + q, fun S => add_nonneg (hp S) (hq S), ?_⟩
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem corCone_smul {Γ : Matrix V V ℝ} (h : CorCone Γ) {c : ℝ} (hc : 0 ≤ c) :
    CorCone (c • Γ) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨fun S => c * p S, fun S => mul_nonneg hc (hp S), ?_⟩
  simp only [Finset.smul_sum, smul_smul]

theorem corCone_generator (S : Finset V) : CorCone (X S) := by
  refine ⟨fun T => if T = S then 1 else 0, fun T => by dsimp only; split <;> norm_num, ?_⟩
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The support of a generator of the conic verifier as a finite set. -/
def support (g : Generator V) : Finset V := univ.filter (fun i => g.member i = true)

/-- Real matrix of a numerator matrix. -/
def realMatrix (A : V → V → ℕ) : Matrix V V ℝ := fun i j => (A i j : ℝ)

private theorem listCone (gs : List (Generator V)) :
    CorCone ((gs.map (fun g => (g.weight : ℝ) • X (support g))).sum) ∧
      ∀ i j, ((gs.map (fun g => (g.weight : ℝ) • X (support g))).sum) i j =
        (total gs (fun g => g.value i j) : ℝ) := by
  induction gs with
  | nil => exact ⟨by simpa using corCone_zero, fun i j => by simp [total]⟩
  | cons g gs ih =>
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact corCone_add (corCone_smul (corCone_generator _) (Nat.cast_nonneg _)) ih.1
    · intro i j
      have tc : total (g :: gs) (fun g => g.value i j) =
          g.value i j + total gs (fun g => g.value i j) := by simp [total]
      rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih.2 i j, tc, Nat.cast_add]
      congr 1
      by_cases hi : g.member i = true <;> by_cases hj : g.member j = true <;>
        simp [X, support, Generator.value, hi, hj]

/-- Every matrix accepted by the conic verifier (numerators over a common
denominator) is a point of the real correlation cone. -/
theorem feasibleCorCone {A : V → V → ℕ} {q : ℕ} (h : Verifier.Feasible A q) :
    CorCone (realMatrix A) := by
  obtain ⟨d, gs, hd, -, eqn⟩ := h
  obtain ⟨cone, entries⟩ := listCone gs
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  convert corCone_smul cone (inv_nonneg.mpr hd'.le) using 1
  ext i j
  have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
  rw [Matrix.smul_apply, entries, eqn, smul_eq_mul, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ hd0, one_mul]
  rfl

/-- Proposition 3.1 for the project's notion of cone membership. -/
theorem prop_cp_feasible {A : V → V → ℕ} {q : ℕ} (h : Verifier.Feasible A q) :
    CompletelyPositive (realMatrix A) ∧ (realMatrix A).PosSemidef ∧
      ∀ i j, A i j ≤ min (A i i) (A j j) := by
  obtain ⟨cp, psd, -, le⟩ := prop_cp (feasibleCorCone h)
  refine ⟨cp, psd, fun i j => ?_⟩
  have := le i j
  simp only [realMatrix, le_min_iff, Nat.cast_le] at this
  exact le_min this.1 this.2

end Jogo.PolyCases
