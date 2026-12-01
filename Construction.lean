import Generators
namespace Jogo
open JogoDegree
variable {V : Type} [DecidableEq V]

/-- Row-major dense target, computing the diagonal numerator once per row. -/
def target (vs : List V) (B : Nat) (w : V → V → Nat) :=
  vs.map fun i =>
    let diagonal := B + degree vs w i
    vs.map fun j => if i = j then diagonal else w i j

theorem targetEntry (vs : List V) (B : Nat) (w : V → V → Nat) (r c : Fin vs.length) :
    ((target vs B w)[r.val]'(by simp [target]))[c.val]? =
    some (if vs[r] = vs[c] then B + degree vs w vs[r] else w vs[r] vs[c]) := by
  simp [target]

private theorem sumBound (xs : List α) (f : α → Nat) (M : Nat)
    (bound : ∀ i ∈ xs, f i ≤ M) : total xs f ≤ xs.length * M := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have h := ih (fun j hj => bound j (by simp [hj]))
    have h' := bound i (by simp)
    simpa [total,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add h' h

theorem diagonalBound (vs : List V) (B M : Nat) (w : V → V → Nat)
    (bound : ∀ i j, w i j ≤ M) (i : V) :
    B + degree vs w i ≤ B + vs.length * M := by
  apply Nat.add_le_add_left
  apply sumBound
  intro j _
  split <;> simp [bound]

end Jogo
