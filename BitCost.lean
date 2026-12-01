import BinaryVerifier

namespace Jogo.Binary

/-- Boolean gate count for the ripple adder, excluding wires and literals.
Each full-adder stage uses two XOR gates, two AND gates and one OR gate. -/
def addGates : Nat → Nat
  | 0 => 0
  | k+1 => 5 + addGates k

theorem addGatesExact (k : Nat) : addGates k = 5*k := by
  induction k <;> simp [addGates,Nat.mul_succ, *] <;> omega

/-- One mask gate per bit of the multiplicand and a ripple adder for
each partial row. Zero-extension, shifts and truncations are wires. -/
def mulGates : Nat → Nat → Nat
  | 0, _ => 0
  | a+1, b => b + addGates (a+1+b) + mulGates a b

theorem mulGatesBound (a b : Nat) : mulGates a b ≤ 6*a*(a+b) := by
  induction a with
  | zero => simp [mulGates]
  | succ a ih =>
    rw [mulGates,addGatesExact]
    have h := Nat.mul_le_mul_left (6*a) (show a+b ≤ a+1+b by omega)
    rw [Nat.mul_succ 6 a,Nat.add_mul]
    omega

def sumGates : List Bits → Nat
  | [] => 0
  | x :: xs => addGates (max x.length (sum xs).length) + sumGates xs

theorem sumGatesBound (xs : List Bits) (w : Nat) (hw : ∀ x ∈ xs, x.length ≤ w) :
    sumGates xs ≤ 5*xs.length*(w+xs.length) := by
  induction xs with
  | nil => simp [sumGates]
  | cons x xs ih =>
    have hx := hw x (by simp)
    have htail : ∀ y ∈ xs, List.length y ≤ w := fun y hy => hw y (by simp [hy])
    have hwidth := sumWidth xs w htail
    have hg := ih htail
    have hm := Nat.mul_le_mul_left (5*xs.length) (show w+xs.length ≤ w+(xs.length+1) by omega)
    rw [sumGates,addGatesExact,List.length_cons,Nat.mul_succ 5 xs.length,Nat.add_mul]
    omega

/-- For a fixed row the contribution selection uses one AND for the two
support bits, followed by one gate per coefficient bit. The empty branch
is represented by a zero vector of that coefficient's width. -/
def masked (t : Term n) (i j : Fin n) : Bits :=
  t.coefficient.map fun x => (t.mask i && t.mask j) && x

theorem maskedSpec (t : Term n) (i j : Fin n) :
    val (masked t i j) = val (contribution t i j) := by
  unfold masked contribution
  cases h : t.mask i && t.mask j
  · simp [h]
    induction t.coefficient <;> simp_all [val]
  · simp [h]

def paddedRowCheck (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) (i j : Fin n) :=
  equal (sum (ts.map (masked · i j))) (mul d (A i j))

theorem paddedRowSpec (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) (i j : Fin n) :
    paddedRowCheck A d ts i j = rowCheck A d ts i j := by
  apply Bool.eq_iff_iff.mpr
  simp [paddedRowCheck,rowCheck,equalSpec,sumSpec,List.map_map,Function.comp_def,maskedSpec]

/-- Comparison uses at most two gates per position (one XOR and a
running OR), and one final inversion. The counts apply to fixed input
field widths, with the dimensions and coefficient slots known. -/
def rowGates (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) (i j : Fin n) :=
  (ts.map (fun t => 1+t.coefficient.length)).sum +
  sumGates (ts.map (masked · i j)) +
  mulGates d.length (A i j).length +
  2 * max (sum (ts.map (masked · i j))).length (d.length + (A i j).length) + 1

theorem rowGatesBound (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n))
    (i j : Fin n) (w : Nat) (hd : d.length ≤ w) (ha : (A i j).length ≤ w)
    (ht : ∀ t ∈ ts, t.coefficient.length ≤ w) :
    rowGates A d ts i j ≤
      ts.length * (1+w) + 5*ts.length*(w+ts.length) + 6*w*(2*w) +
      2*(3*w+ts.length) + 1 := by
  have coeff (xs : List (Term n)) (h : ∀ t ∈ xs, t.coefficient.length ≤ w) :
      (xs.map (fun t => 1+t.coefficient.length)).sum ≤ xs.length * (1+w) := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      have h1 := h t (by simp)
      have h2 := ih (fun s hs => h s (by simp [hs]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have maskedBound : ∀ x ∈ ts.map (masked · i j), x.length ≤ w := by
    intro x hx
    obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hx
    simpa [masked] using ht t hm
  have s := sumGatesBound _ w maskedBound
  have l := sumWidth _ w maskedBound
  have m := mulGatesBound d.length (A i j).length
  have mm : 6*d.length*(d.length+(A i j).length) ≤ 6*w*(2*w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 6 hd) (by omega)
  have c := coeff ts ht
  simp only [List.length_map] at s l
  unfold rowGates
  omega


private theorem sumConstantBound (xs : List α) (f : α → Nat) (k : Nat)
    (bound : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := bound x (by simp)
    have ht := ih (fun y hy => bound y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Gate count for the fixed-width verifier circuit. Each term needs an OR
over its support and an OR over its coefficient, plus a conjunction.
The denominator and all the checks are combined with AND gates. The
slot count is part of the circuit shape and is compared to q separately. -/
def verifierGates (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n)) :=
  d.length + (ts.map (fun t => n + t.coefficient.length + 2)).sum +
    ((List.finRange n).map (fun i =>
      ((List.finRange n).map (fun j => rowGates A d ts i j + 1)).sum)).sum + 2

theorem verifierGatesBound (A : Fin n → Fin n → Bits) (d : Bits) (ts : List (Term n))
    (w : Nat) (hd : d.length ≤ w) (ha : ∀ i j, (A i j).length ≤ w)
    (ht : ∀ t ∈ ts, t.coefficient.length ≤ w) :
    let r := ts.length
    verifierGates A d ts ≤ w + r*(n+w+2) +
      n*n*(r*(1+w) + 5*r*(w+r) + 6*w*(2*w) + 2*(3*w+r) + 2) + 2 := by
  dsimp
  let row := ts.length*(1+w) + 5*ts.length*(w+ts.length) + 6*w*(2*w) +
    2*(3*w+ts.length) + 2
  have hc := sumConstantBound ts (fun t => n+t.coefficient.length+2) (n+w+2) (by
    intro t h; have := ht t h; dsimp; omega)
  have he (i : Fin n) : ((List.finRange n).map (fun j => rowGates A d ts i j + 1)).sum ≤ n*row := by
    simpa using sumConstantBound (List.finRange n) (fun j => rowGates A d ts i j + 1) row
      (fun j _ => Nat.add_le_add_right (rowGatesBound A d ts i j w hd (ha i j) ht) 1)
  have hg := sumConstantBound (List.finRange n)
    (fun i => ((List.finRange n).map (fun j => rowGates A d ts i j + 1)).sum) (n*row) (fun i _ => he i)
  simp only [List.length_finRange,← Nat.mul_assoc] at hg
  unfold verifierGates
  dsimp [row] at hg
  omega

end Jogo.Binary
