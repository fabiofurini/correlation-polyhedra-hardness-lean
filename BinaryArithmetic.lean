import Std
namespace Jogo.Binary

/-- Least significant bit first. -/
def val : List Bool → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 * val xs

def sumBit (a b carry : Bool) := xor (xor a b) carry
def carryBit (a b carry : Bool) := (a && b) || (carry && xor a b)

private theorem fullAdder (a b c : Bool) :
    (sumBit a b c).toNat + 2*(carryBit a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Fixed width, returning the final carry as one extra wire. Inputs of the
same width are used by the multiplier and the certificate circuits. -/
def add : List Bool → List Bool → Bool → List Bool
  | a :: as, b :: bs, c => sumBit a b c :: add as bs (carryBit a b c)
  | _, _, c => [c]

theorem addSpec (xs ys : List Bool) (same : xs.length = ys.length) (c : Bool) :
    val (add xs ys c) = val xs + val ys + c.toNat := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [add,val]
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      have h := ih ys (by simpa using same) (carryBit a b c)
      have := fullAdder a b c
      simp only [add,val]
      omega

theorem addWidth (xs ys : List Bool) (h : xs.length = ys.length) (c : Bool) :
    (add xs ys c).length = xs.length + 1 := by
  induction xs generalizing ys c with
  | nil => rfl
  | cons a xs ih => cases ys with
    | nil => simp at h
    | cons b ys => simp only [add,List.length_cons]; rw [ih ys (by simpa using h)]

def zeros (n : Nat) := List.replicate n false
private theorem zeroVal (n : Nat) : val (zeros n) = 0 := by
  induction n <;> simp_all [zeros,List.replicate_succ,val]

/-- Masked addend followed by zero extension. -/
def partialRow (x : Bool) (ys : List Bool) (k : Nat) :=
  (ys.map (x && ·)) ++ zeros (k+1)

private theorem valAppendZeros (xs : List Bool) (k : Nat) :
    val (xs ++ zeros k) = val xs := by
  induction xs <;> simp_all [val,zeroVal]

private theorem partialSpec (x : Bool) (ys : List Bool) (k : Nat) :
    val (partialRow x ys k) = x.toNat * val ys := by
  rw [partialRow,valAppendZeros]
  cases x <;> induction ys <;> simp_all [val]

/-- Schoolbook multiplication. Each stage adds two equal-width bitstrings.
The final carry is provably zero, since the partial product fits. -/
def mul (xs ys : List Bool) : List Bool :=
  match xs with
  | [] => zeros ys.length
  | x :: rest =>
    let high := false :: mul rest ys
    (add high (partialRow x ys rest.length) false).take high.length

theorem mulWidth (xs ys : List Bool) : (mul xs ys).length = xs.length + ys.length := by
  induction xs with
  | nil => simp [mul,zeros]
  | cons x xs ih =>
    have same : (false :: mul xs ys).length = (partialRow x ys xs.length).length := by
      simp [partialRow,zeros,ih]; omega
    simp [mul,addWidth _ _ same,ih]; omega

theorem fits (xs : List Bool) : val xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp [val,Nat.pow_succ] <;> omega

private theorem takeSpec (bits : List Bool) (k : Nat) (h : val bits < 2^k) :
    val (bits.take k) = val bits := by
  induction k generalizing bits with
  | zero => simp [val] at *; omega
  | succ k ih =>
    cases bits with
    | nil => rfl
    | cons a bits =>
      simp [val,Nat.pow_succ] at h
      simp [val,ih bits (by omega)]

theorem mulSpec (xs ys : List Bool) : val (mul xs ys) = val xs * val ys := by
  induction xs with
  | nil => simp [mul,zeroVal,val]
  | cons x xs ih =>
    have same : (false :: mul xs ys).length = (partialRow x ys xs.length).length := by
      simp [partialRow,zeros,mulWidth]; omega
    have eqn := addSpec _ _ same false
    simp [val,ih,partialSpec] at eqn
    have calcVal : 2 * (val xs * val ys) + x.toNat * val ys = val (x::xs) * val ys := by
      simp [val,Nat.add_mul,Nat.mul_assoc,Nat.add_comm]
    rw [calcVal] at eqn
    unfold mul
    rw [takeSpec,eqn]
    rw [eqn]
    have h' : val (x :: xs) * val ys < 2^(x :: xs).length * 2^ys.length :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt (fits ys)))
        (Nat.mul_lt_mul_of_pos_right (fits (x :: xs)) (Nat.two_pow_pos _))
    simpa [Nat.pow_add,List.length_cons,mulWidth,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h'

end Jogo.Binary
