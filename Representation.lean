import Lifting
import Gauge

/-! Rational inputs (Sect. 1.3, s:realrat, and the problem definitions).

The problems take rational matrices, possibly with negative entries, and
rational thresholds. Put over a common positive denominator D, such a
matrix is Γ = A/D with integer numerators `A : V → V → Int`. The predicates
below state the membership questions directly for such inputs, with the
coefficient of a generator g equal to g.weight/(d·D) as in the rest of the
project:

* `Cone A q`: A/D ∈ COR_cone with at most q nonzero generators (D drops out);
* `Poly A D q`: A/D ∈ COR_poly with at most q generators (empty set allowed);
* `NPoly A D q`: A/D ∈ nCOR_poly with at most q nonzero generators;
* `GaugeAtMost A T`: μ(A/D) ≤ T/D.

`negative_rejected`: a negative entry makes every question NO.
`cone_iff`, `poly_iff`, `npoly_iff`, `gauge_iff`: with nonnegative entries
the questions are the existing predicates on the natural numerators.
`cone_repr`, `poly_repr`, `npoly_repr`, `gauge_repr`: the answer depends only
on the rational matrix (and threshold), not on the chosen denominator.
`cone_budget_zero`, `poly_budget_zero`, `npoly_budget_zero`: budget q = 0. -/

namespace Jogo.Representation
open JogoDegree

variable {V : Type}

/-- The natural numerators of a nonnegative integer matrix. -/
def natPart (A : V → V → Int) (i j : V) : Nat := (A i j).toNat

/-- A/D ∈ COR_cone(n) with at most q nonzero generators, for every D > 0. -/
def Cone (A : V → V → Int) (q : Nat) :=
  ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
    ∀ i j, (total gs (fun g => g.value i j) : Int) = d * A i j

/-- A/D ∈ COR_poly(n) with at most q generators, the empty set allowed. -/
def Poly (A : V → V → Int) (D q : Nat) :=
  0 < D ∧ ∃ (d : Nat) (ts : List (Polytope.Term V)), 0 < d ∧ ts.length ≤ q ∧
    total ts (fun t => t.weight) = d * D ∧
    ∀ i j, (total ts (fun t => Polytope.value t i j) : Int) = d * A i j

/-- A/D ∈ nCOR_poly(n) with at most q nonzero generators. -/
def NPoly (A : V → V → Int) (D q : Nat) :=
  0 < D ∧ ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
    total gs (fun g => g.weight) = d * D ∧
    ∀ i j, (total gs (fun g => g.value i j) : Int) = d * A i j

/-- μ(A/D) ≤ T/D: a conic decomposition with coefficient sum at most T/D. -/
def GaugeAtMost (A : V → V → Int) (T : Nat) :=
  ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧
    total gs (fun g => g.weight) ≤ d * T ∧
    ∀ i j, (total gs (fun g => g.value i j) : Int) = d * A i j

/-! ### Negative entries -/

theorem entry_nonneg {x d : Nat} {a : Int} (hd : 0 < d) (h : (x : Int) = d * a) : 0 ≤ a := by
  apply Int.not_lt.mp
  intro neg
  have := Int.mul_neg_of_pos_of_neg (Int.ofNat_lt.mpr hd) neg
  omega

/-- A matrix with a negative entry is in none of the sets (Prop. 3.1):
every question is answered NO immediately. -/
theorem negative_rejected (A : V → V → Int) (neg : ∃ i j, A i j < 0) :
    (∀ q, ¬ Cone A q) ∧ (∀ D q, ¬ Poly A D q) ∧ (∀ D q, ¬ NPoly A D q) ∧
      ∀ T, ¬ GaugeAtMost A T := by
  obtain ⟨i,j,hij⟩ := neg
  refine ⟨?_,?_,?_,?_⟩
  · rintro q ⟨d,_,hd,_,eqn⟩; exact Int.not_le.mpr hij (entry_nonneg hd (eqn i j))
  · rintro D q ⟨_,d,_,hd,_,_,eqn⟩; exact Int.not_le.mpr hij (entry_nonneg hd (eqn i j))
  · rintro D q ⟨_,d,_,hd,_,_,eqn⟩; exact Int.not_le.mpr hij (entry_nonneg hd (eqn i j))
  · rintro T ⟨d,_,hd,_,eqn⟩; exact Int.not_le.mpr hij (entry_nonneg hd (eqn i j))

/-! ### Nonnegative entries: the existing predicates -/

theorem cast_iff (x d : Nat) {a : Int} (ha : 0 ≤ a) :
    (x : Int) = d * a ↔ x = d * a.toNat := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le ha
  rw [show (n : Int).toNat = n from rfl]
  constructor
  · intro h; exact_mod_cast h
  · intro h; subst h; push_cast; rfl

variable {A : V → V → Int}

theorem cone_iff (h : ∀ i j, 0 ≤ A i j) (q : Nat) :
    Cone A q ↔ Verifier.Feasible (natPart A) q := by
  simp only [Cone,Verifier.Feasible,natPart,cast_iff _ _ (h _ _)]

theorem poly_iff (h : ∀ i j, 0 ≤ A i j) (D q : Nat) :
    Poly A D q ↔ Polytope.Feasible (natPart A) D q := by
  simp only [Poly,Polytope.Feasible,natPart,cast_iff _ _ (h _ _)]

theorem npoly_iff (h : ∀ i j, 0 ≤ A i j) (D q : Nat) :
    NPoly A D q ↔ Lifting.NFeasible (natPart A) D q := by
  simp only [NPoly,Lifting.NFeasible,natPart,cast_iff _ _ (h _ _)]

theorem gauge_iff (h : ∀ i j, 0 ≤ A i j) (T : Nat) :
    GaugeAtMost A T ↔ Gauge.AtMost (natPart A) T := by
  simp only [GaugeAtMost,Gauge.AtMost,natPart,cast_iff _ _ (h _ _)]

/-! ### Independence of the common denominator -/

/-- Multiply every weight by k. -/
def scaleGen (k : Nat) (hk : 0 < k) (g : Generator V) : Generator V :=
  ⟨⟨g.member,k*g.weight⟩,Nat.mul_pos hk g.positive,g.nonempty⟩

def scaleTerm (k : Nat) (hk : 0 < k) (t : Polytope.Term V) : Polytope.Term V :=
  ⟨⟨t.member,k*t.weight⟩,Nat.mul_pos hk t.positive⟩

theorem total_scale {α : Type} (xs : List α) (h : α → α) (f : α → Nat) (k : Nat)
    (e : ∀ x, f (h x) = k * f x) : total (xs.map h) f = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [ih,e,Nat.mul_add]

theorem scaleGen_value (k : Nat) (hk : 0 < k) (g : Generator V) (i j : V) :
    (scaleGen k hk g).value i j = k * g.value i j := by
  unfold Generator.value scaleGen; split <;> simp

theorem scaleTerm_value (k : Nat) (hk : 0 < k) (t : Polytope.Term V) (i j : V) :
    Polytope.value (scaleTerm k hk t) i j = k * Polytope.value t i j := by
  unfold Polytope.value scaleTerm; split <;> simp

private theorem pos_right {k D : Nat} (h : 0 < k * D) : 0 < D :=
  Nat.pos_of_ne_zero (fun e => by simp [e] at h)

theorem cone_scale (A : V → V → Int) (q k : Nat) (hk : 0 < k) :
    Cone (fun i j => k * A i j) q ↔ Cone A q := by
  constructor
  · rintro ⟨d,gs,hd,hq,eqn⟩
    exact ⟨d*k,gs,Nat.mul_pos hd hk,hq,fun i j => by rw [eqn,Int.natCast_mul,Int.mul_assoc]⟩
  · rintro ⟨d,gs,hd,hq,eqn⟩
    refine ⟨d,gs.map (scaleGen k hk),hd,by simpa using hq,fun i j => ?_⟩
    rw [total_scale _ _ _ k (fun g => scaleGen_value k hk g i j),Int.natCast_mul,eqn,
      Int.mul_left_comm]

theorem poly_scale (A : V → V → Int) (D q k : Nat) (hk : 0 < k) :
    Poly (fun i j => k * A i j) (k*D) q ↔ Poly A D q := by
  constructor
  · rintro ⟨hD,d,ts,hd,hq,mass,eqn⟩
    exact ⟨pos_right hD,d*k,ts,Nat.mul_pos hd hk,hq,by rw [mass,Nat.mul_assoc],
      fun i j => by rw [eqn,Int.natCast_mul,Int.mul_assoc]⟩
  · rintro ⟨hD,d,ts,hd,hq,mass,eqn⟩
    refine ⟨Nat.mul_pos hk hD,d,ts.map (scaleTerm k hk),hd,by simpa using hq,?_,fun i j => ?_⟩
    · rw [total_scale ts (scaleTerm k hk) (fun t => t.weight) k (fun _ => rfl),mass,Nat.mul_left_comm]
    · rw [total_scale _ _ _ k (fun t => scaleTerm_value k hk t i j),Int.natCast_mul,eqn,
        Int.mul_left_comm]

theorem npoly_scale (A : V → V → Int) (D q k : Nat) (hk : 0 < k) :
    NPoly (fun i j => k * A i j) (k*D) q ↔ NPoly A D q := by
  constructor
  · rintro ⟨hD,d,gs,hd,hq,mass,eqn⟩
    exact ⟨pos_right hD,d*k,gs,Nat.mul_pos hd hk,hq,by rw [mass,Nat.mul_assoc],
      fun i j => by rw [eqn,Int.natCast_mul,Int.mul_assoc]⟩
  · rintro ⟨hD,d,gs,hd,hq,mass,eqn⟩
    refine ⟨Nat.mul_pos hk hD,d,gs.map (scaleGen k hk),hd,by simpa using hq,?_,fun i j => ?_⟩
    · rw [total_scale gs (scaleGen k hk) (fun g => g.weight) k (fun _ => rfl),mass,Nat.mul_left_comm]
    · rw [total_scale _ _ _ k (fun g => scaleGen_value k hk g i j),Int.natCast_mul,eqn,
        Int.mul_left_comm]

theorem gauge_scale (A : V → V → Int) (T k : Nat) (hk : 0 < k) :
    GaugeAtMost (fun i j => k * A i j) (k*T) ↔ GaugeAtMost A T := by
  constructor
  · rintro ⟨d,gs,hd,hm,eqn⟩
    exact ⟨d*k,gs,Nat.mul_pos hd hk,by rw [Nat.mul_assoc]; exact hm,
      fun i j => by rw [eqn,Int.natCast_mul,Int.mul_assoc]⟩
  · rintro ⟨d,gs,hd,hm,eqn⟩
    refine ⟨d,gs.map (scaleGen k hk),hd,?_,fun i j => ?_⟩
    · rw [total_scale gs (scaleGen k hk) (fun g => g.weight) k (fun _ => rfl),Nat.mul_left_comm]
      exact Nat.mul_le_mul_left k hm
    · rw [total_scale _ _ _ k (fun g => scaleGen_value k hk g i j),Int.natCast_mul,eqn,
        Int.mul_left_comm]

/-- Two representations A/D and A'/D' of the same rational matrix. -/
def Same (A : V → V → Int) (D : Nat) (A' : V → V → Int) (D' : Nat) :=
  ∀ i j, (D' : Int) * A i j = D * A' i j

private theorem sameFun {A A' : V → V → Int} {D D' : Nat} (h : Same A D A' D') :
    (fun i j => (D' : Int) * A i j) = fun i j => (D : Int) * A' i j :=
  funext fun i => funext (h i)

theorem cone_repr {A A' : V → V → Int} {D D' : Nat} (hD : 0 < D) (hD' : 0 < D')
    (h : Same A D A' D') (q : Nat) : Cone A q ↔ Cone A' q := by
  rw [← cone_scale A q D' hD',← cone_scale A' q D hD,sameFun h]

theorem poly_repr {A A' : V → V → Int} {D D' : Nat} (hD : 0 < D) (hD' : 0 < D')
    (h : Same A D A' D') (q : Nat) : Poly A D q ↔ Poly A' D' q := by
  rw [← poly_scale A D q D' hD',← poly_scale A' D' q D hD,sameFun h,Nat.mul_comm D' D]

theorem npoly_repr {A A' : V → V → Int} {D D' : Nat} (hD : 0 < D) (hD' : 0 < D')
    (h : Same A D A' D') (q : Nat) : NPoly A D q ↔ NPoly A' D' q := by
  rw [← npoly_scale A D q D' hD',← npoly_scale A' D' q D hD,sameFun h,Nat.mul_comm D' D]

/-- μ(A/D) ≤ T/D and μ(A'/D') ≤ T'/D' have the same answer when the
matrices and the thresholds are equal as rationals. A rational threshold
ρ = P/Q for A/D is T = D·P over the denominator Q·D, i.e. `GaugeAtMost (Q·A) (D·P)`,
the encoding of `GaugeGraph.ScaledMember` through `Gauge.polyEquivalence`. -/
theorem gauge_repr {A A' : V → V → Int} {D D' T T' : Nat} (hD : 0 < D) (hD' : 0 < D')
    (h : Same A D A' D') (hT : D' * T = D * T') : GaugeAtMost A T ↔ GaugeAtMost A' T' := by
  rw [← gauge_scale A T D' hD',← gauge_scale A' T' D hD,sameFun h,hT]

/-! ### Budget zero -/

/-- Only the zero matrix is a conic combination of no generators. -/
theorem cone_budget_zero (M : V → V → Nat) : Verifier.Feasible M 0 ↔ ∀ i j, M i j = 0 := by
  constructor
  · rintro ⟨d,gs,hd,hq,eqn⟩ i j
    have e : gs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hq)
    have := eqn i j
    simp only [e,total,List.map_nil,List.sum_nil] at this
    exact (Nat.mul_eq_zero.mp this.symm).resolve_left (Nat.pos_iff_ne_zero.mp hd)
  · intro h
    exact ⟨1,[],Nat.one_pos,Nat.le_refl _,fun i j => by simp [total,h]⟩

/-- A convex combination needs at least one generator (for the zero matrix,
X_∅), so budget 0 is always NO in COR_poly. -/
theorem poly_budget_zero (M : V → V → Nat) (B : Nat) : ¬ Polytope.Feasible M B 0 := by
  rintro ⟨hB,d,ts,hd,hq,mass,_⟩
  have e : ts = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hq)
  simp only [e,total,List.map_nil,List.sum_nil] at mass
  exact Nat.ne_of_lt (Nat.mul_pos hd hB) mass

theorem npoly_budget_zero (M : V → V → Nat) (B : Nat) : ¬ Lifting.NFeasible M B 0 := by
  rintro ⟨hB,d,gs,hd,hq,mass,_⟩
  have e : gs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hq)
  simp only [e,total,List.map_nil,List.sum_nil] at mass
  exact Nat.ne_of_lt (Nat.mul_pos hd hB) mass

end Jogo.Representation
