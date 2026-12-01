import Std

/-! Local double count at a fixed vertex i (proof of Theorem 2.5).
Enumerate its distinct neighbors in ns. Keep only the indexed cliques
containing i. Each row c marks the neighbors in C minus {i}, so its
countP is |C|-1. Weights are nonnegative rationals expressed in units
of 1/D for any common positive denominator D. -/
namespace JogoDegree

structure Row (V : Type) where
  member : V → Bool
  weight : Nat

def total (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

private theorem oneRow (ns : List V) (c : Row V) :
    total ns (fun j => if c.member j then c.weight else 0) =
      ns.countP c.member * c.weight := by
  induction ns with
  | nil => simp [total]
  | cons j ns ih =>
    cases h : c.member j <;> simp [total, List.countP_cons, h, Nat.succ_mul,
      Nat.add_comm] at * <;> exact ih

def edgeWeight (cs : List (Row V)) (j : V) :=
  total cs (fun c => if c.member j then c.weight else 0)

theorem weightedDegree (ns : List V) (cs : List (Row V)) :
    total ns (edgeWeight cs) = total cs (fun c => ns.countP c.member * c.weight) := by
  induction cs with
  | nil => induction ns <;> simp_all [total, edgeWeight]
  | cons c cs ih =>
    change total ns (fun j => (if c.member j then c.weight else 0) + edgeWeight cs j) = _
    rw [total_add, oneRow, ih]
    rfl

/-- D is the numerator of the unit 1 after clearing denominators.
The diagonal equation forces at least that much singleton mass. -/
theorem singletonLowerBound (ns : List V) (cs : List (Row V)) (D singleton : Nat)
    (nonsingleton : ∀ c ∈ cs, 1 ≤ ns.countP c.member)
    (diagonal : singleton + total cs Row.weight = D + total ns (edgeWeight cs)) :
    D ≤ singleton := by
  have bound : total cs Row.weight ≤ total cs (fun c => ns.countP c.member * c.weight) := by
    clear diagonal
    induction cs with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      have hc := nonsingleton c (by simp)
      have ht := ih (fun r hr => nonsingleton r (by simp [hr]))
      have hw := Nat.mul_le_mul_right c.weight hc
      simpa [total] using Nat.add_le_add (by simpa using hw : c.weight ≤ _) ht
  rw [weightedDegree] at diagonal
  omega

end JogoDegree
