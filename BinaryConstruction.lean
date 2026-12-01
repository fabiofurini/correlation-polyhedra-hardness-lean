import BitCost
import Construction
namespace Jogo.Binary

def diagonal (B : Bits) (W : Fin n → Fin n → Bits) (i : Fin n) :=
  plus B (sum ((List.finRange n).map fun j => if i = j then [] else W i j))

def targetBits (B : Bits) (W : Fin n → Fin n → Bits) (i j : Fin n) :=
  if i = j then diagonal B W i else W i j

theorem targetBitsSpec (B : Bits) (W : Fin n → Fin n → Bits) (i j : Fin n) :
    val (targetBits B W i j) =
      if i = j then val B + Jogo.degree (List.finRange n) (fun u v => val (W u v)) i
      else val (W i j) := by
  by_cases e : i = j
  · have eqn (k : Fin n) : val (if j = k then [] else W j k) =
        if j = k then 0 else val (W j k) := by split <;> rfl
    simp [targetBits,e,diagonal,plusSpec,sumSpec,Jogo.degree,JogoDegree.total,List.map_map,Function.comp_def,eqn]
  · simp [targetBits,e]

def diagonalGates (B : Bits) (W : Fin n → Fin n → Bits) (i : Fin n) :=
  let terms := (List.finRange n).map fun j => if i = j then [] else W i j
  sumGates terms + addGates (max B.length (sum terms).length)

theorem diagonalGatesBound (B : Bits) (W : Fin n → Fin n → Bits) (i : Fin n)
    (w : Nat) (hb : B.length ≤ w) (hw : ∀ j, (W i j).length ≤ w) :
    diagonalGates B W i ≤ 5*n*(w+n) + 5*(w+n) := by
  let terms := (List.finRange n).map fun j => if i = j then [] else W i j
  have ht : ∀ t ∈ terms, t.length ≤ w := by
    intro t h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    split <;> simp [hw]
  have len : terms.length = n := by simp [terms]
  have s := sumGatesBound terms w ht
  have l := sumWidth terms w ht
  rw [len] at s l
  change sumGates terms + addGates (max B.length (sum terms).length) ≤ _
  rw [addGatesExact]
  omega

/-- Construct the dense matrix using one addition network per row.
Off-diagonal entries and the common denominator are copied as wires. -/
theorem targetGatesBound (B : Bits) (W : Fin n → Fin n → Bits) (w : Nat)
    (hb : B.length ≤ w) (hw : ∀ i j, (W i j).length ≤ w) :
    ((List.finRange n).map (diagonalGates B W)).sum ≤ n*(5*n*(w+n)+5*(w+n)) := by
  have h (xs : List (Fin n)) :
      (xs.map (diagonalGates B W)).sum ≤ xs.length * (5*n*(w+n)+5*(w+n)) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have bound := diagonalGatesBound B W i w hb (hw i)
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add bound ih
  simpa using h (List.finRange n)


/-- Count occurrences of an unordered edge in a list of encoded endpoints.
The list can contain shared edges and private edges, with each edge listed once. -/
def edgeHit (x y : Bits) (e : Bits × Bits) :=
  (equal x e.1 && equal y e.2) || (equal y e.1 && equal x e.2)

def edgeListWeight (es : List (Bits × Bits)) (x y : Bits) :=
  sum (es.map fun e => [edgeHit x y e])

theorem edgeListWeightSpec (es : List (Bits × Bits)) (x y : Bits) :
    val (edgeListWeight es x y) = es.countP (fun e => decide
      ((val x = val e.1 ∧ val y = val e.2) ∨ (val y = val e.1 ∧ val x = val e.2))) := by
  rw [edgeListWeight,sumSpec]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : edgeHit x y e = decide
        ((val x = val e.1 ∧ val y = val e.2) ∨ (val y = val e.1 ∧ val x = val e.2)) := by
      apply Bool.eq_iff_iff.mpr
      simp [edgeHit,equalSpec]
    simp only [List.map_cons,List.sum_cons,List.countP_cons,h]
    rw [ih]
    split <;> rename_i hh <;> simp only [hh,Bool.toNat_true,Bool.toNat_false,Binary.val] <;> omega

/-- Four padded equality checks and three gates combine the two orientations.
The popcount uses one-bit summands. -/
def edgeListWeightGates (es : List (Bits × Bits)) (x y : Bits) (vertexWidth : Nat) :=
  es.length * (8*vertexWidth+7) + sumGates (es.map fun e => [edgeHit x y e])

theorem edgeListWeightGatesBound (es : List (Bits × Bits)) (x y : Bits) (v : Nat) :
    edgeListWeightGates es x y v ≤ es.length*(8*v+7) + 5*es.length*(1+es.length) := by
  unfold edgeListWeightGates
  apply Nat.add_le_add_left
  simpa using sumGatesBound (es.map fun e => [edgeHit x y e]) 1 (by
    intro b hb
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    simp)


/-- The budget used by the composite X3C reduction, in binary. -/
def budgetBits (n m nu : Bits) :=
  plus n (plus (mul [false,true,true] m) nu)

theorem budgetBitsSpec (n m nu : Bits) : val (budgetBits n m nu) =
    val n + (6 * val m + val nu) := by
  simp [budgetBits,plusSpec,mulSpec,val]

end Jogo.Binary
