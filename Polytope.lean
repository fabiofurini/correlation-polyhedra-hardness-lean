import Verifier

namespace Jogo.Polytope
open JogoDegree

/-- A positive coefficient on a Boolean support, including the empty support. -/
structure Term (V : Type) extends Row V where
  positive : 0 < weight

def value (t : Term V) (i j : V) :=
  if t.member i && t.member j then t.weight else 0

/-- The matrix is A/B. The coefficient of each term is its weight over d*B. -/
def Feasible (A : V → V → Nat) (B q : Nat) :=
  0 < B ∧ ∃ (d : Nat) (ts : List (Term V)), 0 < d ∧ ts.length ≤ q ∧
    total ts (fun t => t.weight) = d*B ∧
    ∀ i j, total ts (fun t => value t i j) = d*A i j

def trace (vs : List V) (A : V → V → Nat) := total vs fun i => A i i

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

private theorem swapTotal (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => change 0 = 0 + total ys (fun _ => 0); change 0 = total ys (fun _ => 0) at ih; omega
  | cons x xs ih =>
    change total ys (f x) + total xs _ = total ys (fun y => f x y + total xs (fun x => f x y))
    rw [total_add,ih]

private theorem termBound (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hh
    · simp [total]
    · have h := ih hh
      simp [total] at *
      omega

private theorem scaled (xs : List α) (f : α → Nat) (d : Nat) :
    total xs (fun x => d*f x) = d*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change d*f x + total xs _ = d*(f x + total xs f)
    rw [ih,Nat.mul_add]

def fromCone (g : Generator V) : Term V := ⟨g.toRow,g.positive⟩

private theorem traceBound (vs : List V) (allV : ∀ i, i ∈ vs)
    (A : V → V → Nat) (d : Nat) (gs : List (Generator V))
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d*A i j) :
    total gs (fun g => g.weight) ≤ d*trace vs A := by
  have E : total gs (fun g => total vs (fun i => g.value i i)) = d*trace vs A := by
    rw [swapTotal]
    simp only [eqn,trace,scaled]
  rw [← E]
  clear eqn E
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have h : g.weight ≤ total vs (fun i => g.value i i) := by
      obtain ⟨i,hi⟩ := g.nonempty
      simpa [Generator.value,hi] using termBound vs (fun i => g.value i i) i (allV i)
    exact Nat.add_le_add h ih


/-- The trace inequality implies a positive coefficient on the zero generator. -/
def zeroTerm (V : Type) (z : Nat) (hz : 0 < z) : Term V :=
  ⟨⟨fun _ => false,z⟩,hz⟩

private theorem toPoly (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat)
    (B q : Nat) (hB : trace vs A < B) (h : Verifier.Feasible A q) :
    Feasible A B (q+1) := by
  obtain ⟨d,gs,hd,hq,eqn⟩ := h
  have H := traceBound vs allV A d gs eqn
  have H' := Nat.mul_lt_mul_of_pos_left hB hd
  let z := d*B-total gs (fun g => g.weight)
  have hz : 0 < z := by dsimp [z]; omega
  refine ⟨by omega,d,zeroTerm V z hz :: gs.map fromCone,hd,by simp [hq],?_,?_⟩
  · change z + total (gs.map fromCone) (fun t => t.weight) = _
    simp [total,fromCone,List.map_map,Function.comp_def,z] at *
    omega
  · intro i j
    simpa [total,zeroTerm,value,fromCone,Generator.value,List.map_map,Function.comp_def] using eqn i j

theorem splitTerms (ts : List (Term V)) :
    ∃ (gs : List (Generator V)) (z : Nat),
      total ts (fun t => t.weight) = z + total gs (fun g => g.weight) ∧
      (∀ i j, total ts (fun t => value t i j) = total gs (fun g => g.value i j)) ∧
      gs.length + (if 0 < z then 1 else 0) ≤ ts.length := by
  classical
  induction ts with
  | nil => exact ⟨[],0,rfl,fun _ _ => rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨gs,z,hm,he,hn⟩ := ih
    by_cases nonempty : ∃ v, t.member v
    · let g : Generator V := ⟨t.toRow,t.positive,nonempty⟩
      refine ⟨g::gs,z,?_,?_,?_⟩
      · change t.weight + total ts _ = z + (t.weight + total gs _)
        omega
      · intro i j
        change value t i j + total ts _ = value t i j + total gs _
        rw [he]
      · simp; omega
    · have off (i : V) : t.member i = false := Bool.eq_false_iff.mpr (fun hi => nonempty ⟨i,hi⟩)
      refine ⟨gs,t.weight+z,?_,?_,?_⟩
      · change t.weight + total ts _ = _
        omega
      · intro i j
        simpa [total,value,off] using he i j
      · have := t.positive
        have hp : 0 < t.weight + z := by omega
        simp [hp]; omega

/-- Exact support shift for a common-denominator input A/D. Taking
B = D + trace A is the paper's scaling by 1/(1+trace(A/D)). -/
theorem supportShift (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat)
    (B q : Nat) (hB : trace vs A < B) :
    Verifier.Feasible A q ↔ Feasible A B (q+1) := by
  constructor
  · exact toPoly vs allV A B q hB
  · rintro ⟨_,d,ts,hd,hq,hm,eqn⟩
    obtain ⟨gs,z,H,E,Q⟩ := splitTerms ts
    have Hval (i j) : total gs (fun g => g.value i j) = d*A i j :=
      (E i j).symm.trans (eqn i j)
    have Htrace := traceBound vs allV A d gs Hval
    have Hlt := Nat.mul_lt_mul_of_pos_left hB hd
    have hz : 0 < z := by omega
    simp [hz] at Q
    exact ⟨d,gs,hd,by omega,Hval⟩

theorem manuscriptReduction (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat)
    (D q : Nat) (hD : 0 < D) :
    Verifier.Feasible A q ↔ Feasible A (D + trace vs A) (q+1) :=
  supportShift vs allV A _ q (by omega)

/-- The minimum support shifts by one, including the zero matrix. -/
theorem minimumShift (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat)
    (D q : Nat) (hD : 0 < D) :
    Minimum (Verifier.Feasible A) q ↔ Minimum (Feasible A (D+trace vs A)) (q+1) := by
  constructor
  · rintro ⟨h,least⟩
    refine ⟨(manuscriptReduction vs allV A D q hD).mp h,?_⟩
    intro t ht
    cases t with
    | zero =>
      obtain ⟨hb,d,ts,hd,hq,mass,_⟩ := ht
      have empty : ts = [] := List.length_eq_zero_iff.mp (by omega)
      have := Nat.mul_pos hd hb
      simp [empty,total] at mass
      omega
    | succ t =>
      exact Nat.succ_le_succ (least t ((manuscriptReduction vs allV A D t hD).mpr ht))
  · rintro ⟨h,least⟩
    refine ⟨(manuscriptReduction vs allV A D q hD).mpr h,?_⟩
    intro t ht
    exact Nat.le_of_succ_le_succ (least (t+1) ((manuscriptReduction vs allV A D t hD).mp ht))

theorem zeroRequired (vs : List V) (allV : ∀ i, i ∈ vs) (A : V → V → Nat)
    (d B : Nat) (hd : 0 < d) (hB : trace vs A < B) (ts : List (Term V))
    (hm : total ts (fun t => t.weight) = d*B)
    (eqn : ∀ i j, total ts (fun t => value t i j) = d*A i j) :
    ∃ t ∈ ts, ∀ v, t.member v = false := by
  classical
  by_cases ex : ∃ t ∈ ts, ∀ v, t.member v = false
  · exact ex
  · have all (t : Term V) (ht : t ∈ ts) : ∃ v, t.member v := by
      apply Classical.byContradiction
      intro hn
      exact ex ⟨t,ht,fun v => Bool.eq_false_iff.mpr (fun h => hn ⟨v,h⟩)⟩
    let gs := ts.attach.map fun t => (⟨t.val.toRow,t.val.positive,all t.val t.property⟩ : Generator V)
    have E (i j) : total gs (fun g => g.value i j) = d*A i j := by
      simpa [gs,total,Generator.value,value,List.map_map,Function.comp_def,List.map_subtype] using eqn i j
    have Bnd := traceBound vs allV A d gs E
    have lt := Nat.mul_lt_mul_of_pos_left hB hd
    have T : total gs (fun g => g.weight) = d*B := by
      simpa [gs,total,List.map_map,Function.comp_def,List.map_subtype] using hm
    omega


/-- Homogenization with one extra vertex. Its diagonal records total
weight and its cross entries equal the original diagonal. -/
def augmented (A : Fin n → Fin n → Nat) (B : Nat) (i j : Fin (n+1)) : Nat :=
  Fin.cases (Fin.cases B (fun v => A v v) j) (fun u =>
    Fin.cases (A u u) (A u) j) i

private def liftTerm (t : Term (Fin n)) : Generator (Fin (n+1)) :=
  ⟨⟨Fin.cases true t.member,t.weight⟩,t.positive,⟨0,rfl⟩⟩

private def restrictTerm (g : Generator (Fin (n+1))) : Term (Fin n) :=
  ⟨⟨fun i => g.member i.succ,g.weight⟩,g.positive⟩

private theorem lostMass (gs : List (Generator (Fin (n+1)))) (i : Fin n) :
    total gs (fun g => g.value i.succ i.succ) =
      total gs (fun g => g.value i.succ 0) +
      total gs (fun g => if g.member i.succ && !g.member 0 then g.weight else 0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g.value _ _ + total gs _ = (g.value _ _ + total gs _) +
      ((if g.member i.succ && !g.member 0 then g.weight else 0) + total gs _)
    cases h : g.member i.succ <;> cases hz : g.member 0 <;>
      simp only [Generator.value,h,hz,Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Adding the homogenizing vertex reduces arbitrary polytope instances
to the existing conic certificate checker with the same support budget. -/
theorem augmentedEquivalence (A : Fin n → Fin n → Nat) (B q : Nat) (hB : 0 < B) :
    Feasible A B q ↔ Verifier.Feasible (augmented A B) q := by
  constructor
  · rintro ⟨_,d,ts,hd,hq,mass,entries⟩
    refine ⟨d,ts.map liftTerm,hd,by simpa using hq,?_⟩
    intro i j
    refine Fin.cases ?_ (fun u => ?_) i
    · refine Fin.cases ?_ (fun v => ?_) j
      · simpa [total,liftTerm,Generator.value,augmented,List.map_map,Function.comp_def] using mass
      · simpa [total,liftTerm,Generator.value,value,augmented,List.map_map,Function.comp_def] using entries v v
    · refine Fin.cases ?_ (fun v => ?_) j
      · simpa [total,liftTerm,Generator.value,value,augmented,List.map_map,Function.comp_def] using entries u u
      · simpa [total,liftTerm,Generator.value,value,augmented,List.map_map,Function.comp_def] using entries u v
  · rintro ⟨d,gs,hd,hq,eqn⟩
    have mark (g : Generator (Fin (n+1))) (hg : g ∈ gs) : g.member 0 = true := by
      by_cases h : g.member 0
      · exact h
      · obtain ⟨j,hj⟩ := g.nonempty
        revert hj
        refine Fin.cases (fun hj => False.elim (h hj)) (fun i hi => ?_) j
        have h1 := eqn i.succ i.succ
        have h2 := eqn i.succ 0
        rw [show augmented A B i.succ i.succ = A i i from rfl] at h1
        rw [show augmented A B i.succ 0 = A i i from rfl] at h2
        have zero := lostMass gs i
        rw [h1,h2] at zero
        have lower := termBound gs (fun g => if g.member i.succ && !g.member 0 then g.weight else 0) g hg
        have hp := g.positive
        change (if g.member i.succ && !g.member 0 then g.weight else 0) ≤ _ at lower
        rw [hi, Bool.eq_false_iff.mpr h] at lower
        change g.weight ≤ _ at lower
        omega
    refine ⟨hB,d,gs.map restrictTerm,hd,by simpa using hq,?_,?_⟩
    · have eq : total (gs.map restrictTerm) (fun t => t.weight) = total gs (fun g => g.value 0 0) := by
        unfold total
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro g hg
        simp [Function.comp_def,restrictTerm,Generator.value,mark g hg]
      rw [eq,eqn]; rfl
    · intro i j
      simpa [total,restrictTerm,value,Generator.value,augmented,List.map_map,Function.comp_def] using eqn i.succ j.succ

end Jogo.Polytope
