import BinaryArithmetic
import Verifier

namespace Jogo.Binary

abbrev Bits := List Bool
@[simp] theorem finMem (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simpa only [List.length_finRange] using i.isLt
  exact List.mem_iff_getElem.mpr ⟨i.val,h,by simp⟩

private theorem padValue (xs : Bits) (k : Nat) : val (xs ++ zeros k) = val xs := by
  have zero : val (zeros k) = 0 := by
    induction k <;> simp_all [zeros,List.replicate_succ,val]
  induction xs <;> simp_all [val]

def pad (xs : Bits) (w : Nat) := xs ++ zeros (w - xs.length)

theorem padWidth (xs : Bits) (w : Nat) (h : xs.length ≤ w) : (pad xs w).length = w := by
  simp [pad,zeros]; omega

theorem padSpec (xs : Bits) (w : Nat) : val (pad xs w) = val xs := padValue xs _

def plus (xs ys : Bits) : Bits :=
  let w := max xs.length ys.length
  add (pad xs w) (pad ys w) false

theorem plusSpec (xs ys : Bits) : val (plus xs ys) = val xs + val ys := by
  unfold plus
  rw [addSpec _ _ (by rw [padWidth _ _ (Nat.le_max_left ..),padWidth _ _ (Nat.le_max_right ..)]),
    padSpec,padSpec]
  simp

theorem plusWidth (xs ys : Bits) : (plus xs ys).length = max xs.length ys.length + 1 := by
  unfold plus
  rw [addWidth _ _ (by rw [padWidth _ _ (Nat.le_max_left ..),padWidth _ _ (Nat.le_max_right ..)]),
    padWidth _ _ (Nat.le_max_left ..)]

private theorem injectiveAtWidth (xs ys : Bits) (len : xs.length = ys.length)
    (value : val xs = val ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have ht : xs.length = ys.length := by simpa using len
      cases x <;> cases y <;> simp [val] at value ⊢ <;>
        first | omega | exact ih _ ht (by omega)

def equal (xs ys : Bits) : Bool :=
  let w := max xs.length ys.length
  pad xs w == pad ys w

theorem equalSpec (xs ys : Bits) : equal xs ys = true ↔ val xs = val ys := by
  unfold equal
  rw [beq_iff_eq]
  constructor
  · intro h
    simpa [padSpec] using congrArg val h
  · intro h
    apply injectiveAtWidth
    · rw [padWidth _ _ (Nat.le_max_left ..),padWidth _ _ (Nat.le_max_right ..)]
    · simpa [padSpec] using h

def sum : List Bits → Bits
  | [] => []
  | x :: xs => plus x (sum xs)

theorem sumSpec (xs : List Bits) : val (sum xs) = (xs.map val).sum := by
  induction xs <;> simp_all [sum,plusSpec,val]

theorem sumWidth (xs : List Bits) (w : Nat) (bound : ∀ x ∈ xs, x.length ≤ w) :
    (sum xs).length ≤ w + xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    have hx := bound x (by simp)
    have ht := ih (fun y hy => bound y (by simp [hy]))
    simp only [sum,plusWidth,List.length_cons]
    omega

/-- Each certificate term provides one vertex mask and one binary coefficient. -/
structure Term (n : Nat) where
  mask : Fin n → Bool
  coefficient : Bits

def contribution (t : Term n) (i j : Fin n) : Bits :=
  if t.mask i && t.mask j then t.coefficient else []

def rowCheck (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) (i j : Fin n) :=
  equal (sum (ts.map (contribution · i j))) (mul d (A i j))

def decodeTerm (t : Term n) : Jogo.Verifier.Term (Fin n) :=
  ⟨(List.finRange n).filter t.mask,val t.coefficient⟩

theorem rowCheckSpec (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) (i j : Fin n) :
    rowCheck A d ts i j = true ↔
      JogoDegree.total (ts.map decodeTerm) (fun t => Jogo.Verifier.value t i j) =
        val d * val (A i j) := by
  rw [rowCheck,equalSpec,sumSpec,mulSpec]
  have entry (t : Term n) :
      val (contribution t i j) = Jogo.Verifier.value (decodeTerm t) i j := by
    simp [contribution,decodeTerm,Jogo.Verifier.value,List.contains_iff_mem,finMem]
    split <;> rfl
  simp [JogoDegree.total,List.map_map,Function.comp_def,entry]

def check (A : Fin n → Fin n → Bits) (q : Nat) (d : Bits) (ts : List (Term n)) :=
  (!equal d []) && decide (ts.length ≤ q) &&
    ts.all (fun t => (List.finRange n).any t.mask && !equal t.coefficient []) &&
    (List.finRange n).all (fun i => (List.finRange n).all (rowCheck A d ts i))

theorem checkSpec (A : Fin n → Fin n → Bits) (q : Nat) (d : Bits) (ts : List (Term n)) :
    check A q d ts = Jogo.Verifier.check (List.finRange n)
      (fun i j => val (A i j)) q (val d) (ts.map decodeTerm) := by
  apply Bool.eq_iff_iff.mpr
  have pos (x : Bits) : (!equal x []) = true ↔ 0 < val x := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, equalSpec]; simp [val]; omega
  have valid (t : Term n) :
      ((List.finRange n).any t.mask && !equal t.coefficient []) = true ↔
        Jogo.Verifier.valid (List.finRange n) (decodeTerm t) = true := by
    have nonempty : (List.finRange n).any t.mask = true ↔
        ((List.finRange n).filter t.mask).isEmpty = false := by
      simp [List.any_eq_true,List.filter_eq_nil_iff]
    simp [Jogo.Verifier.valid,decodeTerm,pos,nonempty,List.all_eq_true,finMem]
  simp [check,Jogo.Verifier.check,List.all_eq_true,pos,valid,rowCheckSpec]
end Jogo.Binary
