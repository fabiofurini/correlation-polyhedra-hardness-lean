import Polytope

/-! # Corollary 2.9: the Boolean quadric polytope

Helper facts on list totals are in `Jogo.Maps`. A point of
`ℝ^n × ℝ^{n(n-1)/2}` is a pair `x : Fin n → Int`, `y : Fin n → Fin n → Int`
whose coordinate `y_{ij}` is read at `y i j` with `i < j`. Points are
rational in common-denominator form: the point is `(x,y)/B`. -/

namespace Jogo.Maps
open JogoDegree

theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_map (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  simp [total, List.map_map, Function.comp_def]

theorem total_congr (xs : List α) (f g : α → Nat) (h : ∀ x, f x = g x) :
    total xs f = total xs g := by
  have : f = g := funext h
  rw [this]

theorem total_mul (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons, total_cons, ih, Nat.mul_add]

theorem value_symm (t : Polytope.Term V) (i j : V) :
    Polytope.value t i j = Polytope.value t j i := by
  unfold Polytope.value; rw [Bool.and_comm]

end Jogo.Maps

namespace Jogo.BQP
open JogoDegree Jogo.Maps

variable {n : Nat}

/-- The vertex `(x_S, y_S)` of the Boolean quadric polytope. -/
def vx (S : Fin n → Bool) (i : Fin n) : Int := if S i then 1 else 0

def vy (S : Fin n → Bool) (i j : Fin n) : Int := if S i && S j then 1 else 0

/-- The x-coordinate of a weighted vertex. -/
def xValue (t : Polytope.Term (Fin n)) (i : Fin n) : Nat := if t.member i then t.weight else 0

/-- `(x,y)/B` is a convex combination of at most `q` vertices `(x_S,y_S)`,
`S ⊆ [n]`. The coefficient of a term is its weight over `d·B`. -/
def Feasible (x : Fin n → Int) (y : Fin n → Fin n → Int) (B q : Nat) : Prop :=
  0 < B ∧ ∃ (d : Nat) (ts : List (Polytope.Term (Fin n))), 0 < d ∧ ts.length ≤ q ∧
    total ts (fun t => t.weight) = d*B ∧
    (∀ i, (total ts (fun t => xValue t i) : Int) = d * x i) ∧
    (∀ i j, i < j → (total ts (fun t => Polytope.value t i j) : Int) = d * y i j)

/-- The coordinate map `x_i = Γ_ii`, `y_ij = Γ_ij` (`i < j`). -/
def coordX (A : Fin n → Fin n → Int) (i : Fin n) : Int := A i i

def coordY (A : Fin n → Fin n → Int) (i j : Fin n) : Int := A i j

/-- Its inverse, which fills the lower triangle by symmetry. -/
def coordInv (x : Fin n → Int) (y : Fin n → Fin n → Int) (i j : Fin n) : Int :=
  if i = j then x i else if i < j then y i j else y j i

/-- The correlation generator `X_S`. -/
def gen (S : Fin n → Bool) (i j : Fin n) : Int := if S i && S j then 1 else 0

theorem coord_gen (S : Fin n → Bool) : coordX (gen S) = vx S ∧ coordY (gen S) = vy S := by
  constructor
  · funext i; unfold coordX gen vx; cases S i <;> rfl
  · rfl

/-- Distinct sets give distinct vertices. -/
theorem vertex_injective (S S' : Fin n → Bool) (h : vx S = vx S') : S = S' := by
  funext i
  have := congrFun h i
  unfold vx at this
  revert this; cases S i <;> cases S' i <;> simp

theorem coordInv_coord (A : Fin n → Fin n → Int) (symm : ∀ i j, A i j = A j i) :
    coordInv (coordX A) (coordY A) = A := by
  funext i j
  unfold coordInv coordX coordY
  split
  · rename_i h; subst h; rfl
  · split
    · rfl
    · exact symm j i

theorem coord_coordInv (x : Fin n → Int) (y : Fin n → Fin n → Int) :
    coordX (coordInv x y) = x ∧ ∀ i j, i < j → coordY (coordInv x y) i j = y i j := by
  constructor
  · funext i; simp [coordX, coordInv]
  · intro i j h
    have hne : i ≠ j := fun e => by subst e; exact Nat.lt_irrefl _ h
    simp [coordY, coordInv, hne, h]

theorem coordInv_symm (x : Fin n → Int) (y : Fin n → Fin n → Int) (i j : Fin n) :
    coordInv x y i j = coordInv x y j i := by
  unfold coordInv
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    rcases Nat.lt_or_gt_of_ne (fun e => h (Fin.ext e)) with hl | hl
    · have : ¬ j < i := Nat.not_lt.mpr (Nat.le_of_lt hl)
      simp [h, h', this, show i < j from hl]
    · have : ¬ i < j := Nat.not_lt.mpr (Nat.le_of_lt hl)
      simp [h, h', this, show j < i from hl]

/-- Linearity of the coordinate map. -/
theorem coord_linear (a b : Int) (A A' : Fin n → Fin n → Int) :
    coordX (fun i j => a * A i j + b * A' i j) = (fun i => a * coordX A i + b * coordX A' i) ∧
    coordY (fun i j => a * A i j + b * A' i j) = (fun i j => a * coordY A i j + b * coordY A' i j) :=
  ⟨rfl, rfl⟩

theorem xValue_eq (t : Polytope.Term (Fin n)) (i : Fin n) : xValue t i = Polytope.value t i i := by
  unfold xValue Polytope.value; cases t.member i <;> rfl

/-- Coefficient preservation: the same weighted list of sets represents `d·A`
in `𝕊^n` exactly when it represents `d·(coordinates of A)`. -/
theorem sameCoefficients (ts : List (Polytope.Term (Fin n))) (d : Nat)
    (A : Fin n → Fin n → Nat) (symm : ∀ i j, A i j = A j i) :
    (∀ i j, total ts (fun t => Polytope.value t i j) = d * A i j) ↔
      (∀ i, (total ts (fun t => xValue t i) : Int) = d * coordX (fun i j => (A i j : Int)) i) ∧
      (∀ i j, i < j →
        (total ts (fun t => Polytope.value t i j) : Int) = d * coordY (fun i j => (A i j : Int)) i j) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · rw [total_congr _ _ _ (fun t => xValue_eq t i), h]; simp [coordX]
    · rw [h]; simp [coordY]
  · rintro ⟨hx, hy⟩ i j
    have diag (i : Fin n) : total ts (fun t => Polytope.value t i i) = d * A i i := by
      have := hx i
      rw [total_congr _ _ _ (fun t => xValue_eq t i)] at this
      simp [coordX] at this; exact_mod_cast this
    rcases Nat.lt_trichotomy i.1 j.1 with hl | he | hl
    · have := hy i j hl; simp [coordY] at this; exact_mod_cast this
    · have : i = j := Fin.ext he
      subst this; exact diag i
    · have := hy j i hl; simp [coordY] at this
      rw [total_congr _ _ _ (fun t => value_symm t i j), symm]; exact_mod_cast this

/-- Corollary 2.9 (forward map): for a symmetric `A`, the matrix `A/B` is a
convex combination of at most `q` correlation generators iff its BQP
coordinates are a convex combination of at most `q` vertices of the Boolean
quadric polytope. -/
theorem bqpIff (A : Fin n → Fin n → Nat) (symm : ∀ i j, A i j = A j i) (B q : Nat) :
    Polytope.Feasible A B q ↔
      Feasible (coordX (fun i j => (A i j : Int))) (coordY (fun i j => (A i j : Int))) B q := by
  constructor
  · rintro ⟨hB, d, ts, hd, hq, hm, eqn⟩
    obtain ⟨hx, hy⟩ := (sameCoefficients ts d A symm).mp eqn
    exact ⟨hB, d, ts, hd, hq, hm, hx, hy⟩
  · rintro ⟨hB, d, ts, hd, hq, hm, hx, hy⟩
    exact ⟨hB, d, ts, hd, hq, hm, (sameCoefficients ts d A symm).mpr ⟨hx, hy⟩⟩

/-- Corollary 2.9 (inverse map): every rational point `(x,y)/B` of
`ℝ^n × ℝ^{n(n-1)/2}` lies in the Boolean quadric polytope with at most `q`
vertices iff the symmetric matrix with these coordinates is nonnegative and
lies in `COR_poly(n)` with at most `q` generators. -/
theorem bqpInverse (x : Fin n → Int) (y : Fin n → Fin n → Int) (B q : Nat) :
    Feasible x y B q ↔
      (∀ i j, 0 ≤ coordInv x y i j) ∧
        Polytope.Feasible (fun i j => (coordInv x y i j).toNat) B q := by
  have symm : ∀ i j, (coordInv x y i j).toNat = (coordInv x y j i).toNat := by
    intro i j; rw [coordInv_symm]
  constructor
  · rintro ⟨hB, d, ts, hd, hq, hm, hx, hy⟩
    have diag (i : Fin n) : (total ts (fun t => Polytope.value t i i) : Int) = d * coordInv x y i i := by
      rw [← total_congr _ _ _ (fun t => xValue_eq t i), hx]; simp [coordInv]
    have upper (i j : Fin n) (h : i < j) :
        (total ts (fun t => Polytope.value t i j) : Int) = d * coordInv x y i j := by
      rw [hy i j h, (coord_coordInv x y).2 i j h |>.symm]; rfl
    have all (i j : Fin n) : (total ts (fun t => Polytope.value t i j) : Int) = d * coordInv x y i j := by
      rcases Nat.lt_trichotomy i.1 j.1 with hl | he | hl
      · exact upper i j hl
      · have : i = j := Fin.ext he
        subst this; exact diag i
      · rw [total_congr _ _ _ (fun t => value_symm t i j), coordInv_symm]; exact upper j i hl
    have nonneg (i j : Fin n) : 0 ≤ coordInv x y i j := by
      have h1 : (d : Int) * 0 ≤ d * coordInv x y i j := by rw [← all i j]; omega
      exact Int.le_of_mul_le_mul_left h1 (by omega)
    refine ⟨nonneg, hB, d, ts, hd, hq, hm, fun i j => ?_⟩
    have := all i j
    rw [← Int.toNat_of_nonneg (nonneg i j)] at this
    exact_mod_cast this
  · rintro ⟨nonneg, hB, d, ts, hd, hq, hm, eqn⟩
    have h := (bqpIff _ symm B q).mp ⟨hB, d, ts, hd, hq, hm, eqn⟩
    have e : (fun i j => (((coordInv x y i j).toNat : Nat) : Int)) = coordInv x y := by
      funext i j; exact Int.toNat_of_nonneg (nonneg i j)
    rw [e, (coord_coordInv x y).1] at h
    obtain ⟨hB, d, ts, hd, hq, hm, hx, hy⟩ := h
    refine ⟨hB, d, ts, hd, hq, hm, hx, fun i j hij => ?_⟩
    rw [hy i j hij, (coord_coordInv x y).2 i j hij]

/-- Membership versions (the first claim of Corollary 2.9). -/
theorem bqpMembership (A : Fin n → Fin n → Nat) (symm : ∀ i j, A i j = A j i) (B : Nat) :
    (∃ q, Polytope.Feasible A B q) ↔
      ∃ q, Feasible (coordX (fun i j => (A i j : Int))) (coordY (fun i j => (A i j : Int))) B q :=
  exists_congr fun q => bqpIff A symm B q

end Jogo.BQP
