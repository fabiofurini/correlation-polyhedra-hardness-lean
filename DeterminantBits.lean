import Std
namespace Jogo.Bits

/-- Laplace expansion of the signed determinant on ordered row and column
indices. The sign alternates with the position of the chosen column. -/
def alternating : List Int → Int
  | [] => 0
  | a :: xs => a - alternating xs

def det (a : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | i :: is, js => alternating (js.zipIdx.map fun (j,t) =>
      a i j * det a is (js.eraseIdx t))

private theorem alternatingBound (xs : List Int) (M : Nat)
    (bound : ∀ x ∈ xs, x.natAbs ≤ M) : (alternating xs).natAbs ≤ xs.length * M := by
  induction xs with
  | nil => simp [alternating]
  | cons x xs ih =>
    have h := ih (fun y hy => bound y (by simp [hy]))
    have h' := bound x (by simp)
    exact Nat.le_trans (Int.natAbs_sub_le x (alternating xs)) (by simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add h' h)

theorem detBound (a : Nat → Nat → Int) (rows cols : List Nat) (r M : Nat)
    (width : cols.length ≤ r) (entry : ∀ i j, (a i j).natAbs ≤ M) :
    (det a rows cols).natAbs ≤ (r * M) ^ rows.length := by
  induction rows generalizing cols with
  | nil => simp [det]
  | cons i rows ih =>
    unfold det
    apply Nat.le_trans (alternatingBound _ (M * (r*M)^rows.length) ?_)
    · simp [Nat.pow_succ]
      calc
        _ ≤ r * (M * (r * M) ^ rows.length) := Nat.mul_le_mul_right _ width
        _ = _ := by ac_rfl
    · intro x hx
      obtain ⟨⟨j,t⟩,_,rfl⟩ := List.mem_map.mp hx
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (entry i j) (ih _ (Nat.le_trans (List.length_eraseIdx_le _ _) width))

/-- If the width and all entries fit under powers of two, a square
minor has at most r*(s+b)+1 binary digits, including the zero case.
This applies to both the coefficient and replaced-column matrices. -/
theorem detMagnitude (a : Nat → Nat → Int) (rows cols : List Nat) (r s b : Nat)
    (hr : rows.length = r) (hc : cols.length = r) (rs : r ≤ 2^s)
    (entry : ∀ i j, (a i j).natAbs ≤ 2^b) :
    (det a rows cols).natAbs ≤ 2 ^ ((s+b)*r) := by
  have h := detBound a rows cols r (2^b) (by omega) entry
  rw [hr] at h
  apply Nat.le_trans h
  rw [Nat.pow_mul,Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ rs) _
end Jogo.Bits
