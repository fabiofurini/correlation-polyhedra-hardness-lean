import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace Jogo
open Matrix

/-- An injective matrix-vector map has a nonsingular square row minor. -/
theorem existsNonsingularRows {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (hA : Function.Injective A.mulVec) :
    ∃ pick : n → m, (A.submatrix pick id).det ≠ 0 := by
  classical
  let R := Set.range A.row
  have emptyIndependent : LinearIndepOn K id (∅ : Set (n → K)) := linearIndepOn_empty K id
  have subset : (∅ : Set (n → K)) ⊆ R := Set.empty_subset _
  let basisRows := emptyIndependent.extend subset
  have basisSub : basisRows ⊆ R := emptyIndependent.extend_subset subset
  have spans : R ⊆ Submodule.span K basisRows := emptyIndependent.subset_span_extend subset
  have li : LinearIndependent K (fun v : basisRows => (v : n → K)) :=
    emptyIndependent.linearIndepOn_extend subset
  have finite : Set.Finite basisRows := (Set.finite_range A.row).subset basisSub
  letI : Fintype basisRows := finite.fintype
  let B : Matrix basisRows n K := Matrix.of (fun v => v.val)
  have binj : Function.Injective B.mulVec := by
    rw [← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply hA
    rw [Matrix.mulVec_zero]
    have bx : B.mulVec x = 0 := hx
    -- Every row lies in the span of rows that annihilate x.
    ext i
    change dotProduct (A.row i) x = 0
    have mem : A.row i ∈ Submodule.span K basisRows := spans ⟨i,rfl⟩
    have zeroDot (v : n → K) (hv : v ∈ Submodule.span K basisRows) : dotProduct v x = 0 := by
      induction hv using Submodule.span_induction with
      | mem r hr => exact congrFun bx ⟨r,hr⟩
      | zero => simp
      | add a b _ _ ha hb => simp [add_dotProduct,ha,hb]
      | smul a b _ hb => simp [smul_dotProduct,hb]
    exact zeroDot _ mem
  have low : Fintype.card n ≤ Fintype.card basisRows := by
    have h := LinearMap.finrank_le_finrank_of_injective (f := B.mulVecLin) binj
    simpa [Module.finrank_pi_fintype] using h
  have high : Fintype.card basisRows ≤ Fintype.card n := by
    simpa [Module.finrank_pi_fintype] using li.fintype_card_le_finrank
  let e : n ≃ basisRows := Fintype.equivOfCardEq (Nat.le_antisymm low high)
  have repr (i : n) : ∃ j, A.row j = (e i).val := basisSub (e i).property
  choose pick h using repr
  refine ⟨pick,?_⟩
  have sur : Function.Injective (A.submatrix pick id).mulVec := by
    intro x y he
    apply binj
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    have hhe := congrFun he i
    change dotProduct (A.row (pick i)) x = dotProduct (A.row (pick i)) y at hhe
    rw [h] at hhe
    exact hhe
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp sur))
end Jogo
