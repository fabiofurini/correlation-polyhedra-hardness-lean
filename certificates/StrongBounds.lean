import GaugeGraph
import UnitWeight

/-! Numerical bounds behind the strong NP-completeness paragraph after
Theorem 2.7, for the families of Problems 1 and 4. Problems 2 and 5 are
in `UnitWeight.lean` (`Jogo.Serialized.problem2Bounds`,
`Jogo.Polytope.problem5Bounds`). -/

namespace Jogo.FCC
open Jogo.Binary

/-- Problem 1 (Proposition 2.2 followed by Theorem 2.3). The output of
`structuredCliqueCheck` is the integer matrix `binaryConeMatrix (s*r) (s-1) _`
of dimension n = s*r+1. Its off-diagonal entries are 0 or 1, the diagonal
of every original vertex is n, and the distinguished vertex (index 0 in the
Lean ordering, n in the paper) has diagonal t = s-1 < n. -/
theorem problem1Bounds (adj : Fin s → Fin s → Bool) (r : Nat) (hr : 0 < r) :
    let n := s*r+1
    let A := fun i j => val (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j)
    (∀ i j : Fin n, i ≠ j → A i j = 0 ∨ A i j = 1) ∧
      (∀ i : Fin n, i ≠ 0 → A i i = n) ∧
      A 0 0 = s-1 ∧ s-1 < n ∧
      (∀ i j : Fin n, A i j ≤ n) := by
  dsimp only
  have hs : s ≤ s*r := Nat.le_mul_of_pos_right s hr
  have off (i j : Fin (s*r+1)) (ne : i ≠ j) :
      val (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j) = 0 ∨
        val (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i j) = 1 := by
    rw [binaryConeMatrixSpec]
    apply coneMatrixOffDiagonal
    revert ne
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro ne
    · exact absurd rfl ne
    · show (none : Option (Fin (s*r))) ≠ some j; simp
    · show some i ≠ none; simp
    · show some i ≠ some j
      intro h; exact ne (congrArg Fin.succ (Option.some.inj h))
  have diag (i : Fin (s*r+1)) (ne : i ≠ 0) :
      val (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) i i) = s*r+1 := by
    rw [binaryConeMatrixSpec]
    revert ne
    refine Fin.cases ?_ (fun i => ?_) i
    · intro ne; exact absurd rfl ne
    · intro _; show coneMatrix (s*r) (s-1) (indexedProduct adj r) (some i) (some i) = _
      simp [coneMatrix]
  have corner : val (binaryConeMatrix (s*r) (s-1) (indexedProduct adj r) 0 0) = s-1 := by
    rw [binaryConeMatrixSpec]; rfl
  refine ⟨off,diag,corner,by omega,fun i j => ?_⟩
  by_cases e : i = j
  · subst e
    by_cases z : i = 0
    · subst z; rw [corner]; omega
    · rw [diag i z]
  · rcases off i j e with h | h <;> rw [h] <;> omega

end Jogo.FCC

namespace Jogo.GaugeGraph
open Jogo.FCC

/-- Every entry of the Theorem 2.6 matrix is at most its dimension m+p. -/
theorem matrixLeDim (G : Graph m p) (x y : Vertex m p) : matrix G x y ≤ m + p := by
  have bit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have degreeBound (i : Fin m) : deg G i ≤ p := by
    unfold deg
    calc
      _ ≤ ∑ _ : Fin p, (1 : Nat) := Finset.sum_le_sum (fun e _ => bit (incident G e i))
      _ = p := by simp
  cases x with
  | inl i =>
    have := i.isLt
    cases y with
    | inl j =>
      simp only [matrix]
      split
      · have := degreeBound i; omega
      · have := bit (adj G i j); omega
    | inr e => have := bit (incident G e i); have := e.isLt; simp only [matrix]; omega
  | inr e =>
    have := e.isLt
    have := (G.left e).isLt
    cases y with
    | inl i => have := bit (incident G e i); simp only [matrix]; omega
    | inr f => simp only [matrix]; split <;> omega

/-- Problem 4, case (i) (Theorem 2.6 on the instances of Proposition 2.2).
The matrix of `cliqueIffScaled` has dimension n = s*r + |E| (|E| =
`edgeNumber b`), integer entries at most n with off-diagonal entries 0 or 1,
and the threshold rho = 2|E| + (s-1) is at most 3n. -/
theorem problem4VariableBounds (a : Fin s → Fin s → Bool) (r : Nat) (hr : 0 < r) :
    let b := indexedProduct a r
    let G := ofAdj b
    let n := s*r + edgeNumber b
    (∀ x y, matrix G x y ≤ n) ∧ (∀ x y, x ≠ y → matrix G x y = 0 ∨ matrix G x y = 1) ∧
      2*edgeNumber b + (s-1) ≤ 3*n := by
  dsimp only
  have hs : s ≤ s*r := Nat.le_mul_of_pos_right s hr
  exact ⟨fun x y => matrixLeDim _ x y,fun x y ne => matrixOffDiagonal _ x y ne,by omega⟩

/-- Problem 4, case (ii). For a fixed rho = P/Q, the instance of
`cliqueIffFixed` is the matrix (P*M)/(Q*(2|E|+s-1)) with threshold P/Q.
Its numerators are at most P*n and its common denominator at most 3*Q*n,
so the scaling factor rho/(2|E|+t) = P/(Q*(2|E|+t)) has numerator P and
denominator at most 3Qn. -/
theorem problem4FixedBounds (a : Fin s → Fin s → Bool) (r P Q : Nat) (hr : 0 < r) :
    let b := indexedProduct a r
    let G := ofAdj b
    let n := s*r + edgeNumber b
    (∀ x y, P * matrix G x y ≤ P * n) ∧ Q * (2*edgeNumber b + (s-1)) ≤ 3*Q*n := by
  dsimp only
  obtain ⟨le,_,rho⟩ := problem4VariableBounds a r hr
  refine ⟨fun x y => Nat.mul_le_mul_left P (le x y),?_⟩
  have := Nat.mul_le_mul_left Q rho
  have e : Q * (3 * (s*r + edgeNumber (indexedProduct a r))) =
      3 * Q * (s*r + edgeNumber (indexedProduct a r)) := by
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
  exact this.trans (Nat.le_of_eq e)

end Jogo.GaugeGraph
