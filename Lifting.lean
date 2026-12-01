import FractionalClique
import BinaryPolytope

/-! Theorem 2.1 (thm:p1) and Corollary 2.8 (cor:normalized-hardness) of the
paper: the lifting map

  𝓛(Γ) = [[Γ, diag Γ], [(diag Γ)ᵀ, 1]]

and the equivalences

  Γ ∈ COR_poly(n)  ⇔  𝓛(Γ) ∈ COR_cone(n+1)  ⇔  𝓛(Γ) ∈ nCOR_poly(n+1),

with the number of generators preserved.

Representation. As everywhere in this project, a rational matrix is given by
natural numerators over a positive common denominator: Γ = A/B. Then
𝓛(Γ) = (lift A B)/B, where `lift A B` has the block A, the column and row
diag A, and the corner B. The new vertex n+1 of the paper is `Fin.last n`.

* `Polytope.Feasible A B q`: A/B is a convex combination of at most q
  correlation generators X_S, S ⊆ [n] (the empty set allowed).
* `Verifier.Feasible M q`: M is a conic combination of at most q nonzero
  generators. Cone membership is invariant under positive scaling
  (`coneScale`), so `Verifier.Feasible (lift A B) q` says exactly that
  𝓛(A/B) ∈ COR_cone(n+1) with at most q generators.
* `NFeasible M B q` (new): M/B is a convex combination of at most q
  NONZERO generators, i.e. M/B ∈ nCOR_poly with at most q generators. -/

namespace Jogo.Lifting
open JogoDegree

/-- The lifting map 𝓛, scaled by the common denominator B. -/
def lift (A : Fin n → Fin n → Nat) (B : Nat) (i j : Fin (n+1)) : Nat :=
  Fin.lastCases (Fin.lastCases B (fun v => A v v) j)
    (fun u => Fin.lastCases (A u u) (A u) j) i

@[simp] theorem lift_block (A : Fin n → Fin n → Nat) (B : Nat) (i j : Fin n) :
    lift A B i.castSucc j.castSucc = A i j := by simp [lift]

@[simp] theorem lift_column (A : Fin n → Fin n → Nat) (B : Nat) (i : Fin n) :
    lift A B i.castSucc (Fin.last n) = A i i := by simp [lift]

@[simp] theorem lift_row (A : Fin n → Fin n → Nat) (B : Nat) (j : Fin n) :
    lift A B (Fin.last n) j.castSucc = A j j := by simp [lift]

@[simp] theorem lift_corner (A : Fin n → Fin n → Nat) (B : Nat) :
    lift A B (Fin.last n) (Fin.last n) = B := by simp [lift]

/-- 𝓛 preserves symmetry. -/
theorem lift_symm (A : Fin n → Fin n → Nat) (B : Nat) (sym : ∀ i j, A i j = A j i)
    (i j : Fin (n+1)) : lift A B i j = lift A B j i := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [sym]

/-- Cone membership does not depend on a positive scaling of the matrix.
Hence `Verifier.Feasible M q` represents M/B ∈ COR_cone for every B > 0. -/
theorem coneScale {V : Type} (M : V → V → Nat) (c q : Nat) (hc : 0 < c) :
    Verifier.Feasible (fun i j => c * M i j) q ↔ Verifier.Feasible M q := by
  constructor
  · rintro ⟨d,gs,hd,hq,eqn⟩
    exact ⟨d*c,gs,Nat.mul_pos hd hc,hq,fun i j => by rw [eqn,Nat.mul_assoc]⟩
  · rintro ⟨d,gs,hd,hq,eqn⟩
    let scale (g : Generator V) : Generator V :=
      ⟨⟨g.member,c*g.weight⟩,Nat.mul_pos hc g.positive,g.nonempty⟩
    have tot (i j : V) (xs : List (Generator V)) :
        total (xs.map scale) (fun g => g.value i j) = c * total xs (fun g => g.value i j) := by
      induction xs with
      | nil => rfl
      | cons g xs ih =>
        change (scale g).value i j + total (xs.map scale) _ = c * (g.value i j + total xs _)
        rw [ih,Nat.mul_add]
        congr 1
        simp only [Generator.value,scale]
        split <;> simp
    refine ⟨d,gs.map scale,hd,by simpa using hq,fun i j => ?_⟩
    rw [tot,eqn,Nat.mul_left_comm]

/-- The generator X_{S ∪ {n+1}} with the coefficient of X_S. In particular
X_∅ is sent to X_{n+1}. -/
def liftTerm (t : Polytope.Term (Fin n)) : Generator (Fin (n+1)) :=
  ⟨⟨Fin.lastCases true t.member,t.weight⟩,t.positive,⟨Fin.last n,by simp⟩⟩

/-- Deleting the new vertex from a generator. -/
def restrictTerm (g : Generator (Fin (n+1))) : Polytope.Term (Fin n) :=
  ⟨⟨fun i => g.member i.castSucc,g.weight⟩,g.positive⟩

/-- Forward direction of Theorem 2.1: if Γ = Σ p_S X_S with Σ p_S = 1, then
𝓛(Γ) = Σ p_S X_{S ∪ {n+1}}, with the same coefficients. -/
theorem liftDecomposition (A : Fin n → Fin n → Nat) (B d : Nat)
    (ts : List (Polytope.Term (Fin n)))
    (mass : total ts (fun t => t.weight) = d*B)
    (entries : ∀ i j, total ts (fun t => Polytope.value t i j) = d*A i j) :
    (total (ts.map liftTerm) (fun g => g.weight) = d*B) ∧
    ∀ i j, total (ts.map liftTerm) (fun g => g.value i j) = d * lift A B i j := by
  refine ⟨by simpa [total,liftTerm,List.map_map,Function.comp_def] using mass,?_⟩
  intro i j
  refine Fin.lastCases ?_ (fun u => ?_) i <;> refine Fin.lastCases ?_ (fun v => ?_) j
  · simpa [total,liftTerm,Generator.value,List.map_map,Function.comp_def] using mass
  · simpa [total,liftTerm,Generator.value,Polytope.value,List.map_map,Function.comp_def] using
      entries v v
  · simpa [total,liftTerm,Generator.value,Polytope.value,List.map_map,Function.comp_def] using
      entries u u
  · simpa [total,liftTerm,Generator.value,Polytope.value,List.map_map,Function.comp_def] using
      entries u v

private theorem lostMass (gs : List (Generator (Fin (n+1)))) (i : Fin n) :
    total gs (fun g => g.value i.castSucc i.castSucc) =
      total gs (fun g => g.value i.castSucc (Fin.last n)) +
      total gs (fun g => if g.member i.castSucc && !g.member (Fin.last n) then g.weight else 0) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g.value _ _ + total gs _ = (g.value _ _ + total gs _) +
      ((if g.member i.castSucc && !g.member (Fin.last n) then g.weight else 0) + total gs _)
    cases h : g.member i.castSucc <;> cases hz : g.member (Fin.last n) <;>
      simp only [Generator.value,h,hz,Bool.false_and,Bool.true_and,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Converse argument of Theorem 2.1, first fact: in every conic
decomposition of 𝓛(Γ) (in units 1/d), every positive generator contains
the new vertex n+1, because 𝓛(Γ)_{ii} = 𝓛(Γ)_{i,n+1}. -/
theorem containsNew (A : Fin n → Fin n → Nat) (B d : Nat) (gs : List (Generator (Fin (n+1))))
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d * lift A B i j) :
    ∀ g ∈ gs, g.member (Fin.last n) = true := by
  intro g hg
  by_cases h : g.member (Fin.last n)
  · exact h
  · exfalso
    obtain ⟨j,hj⟩ := g.nonempty
    revert hj
    induction j using Fin.lastCases with
    | last => exact fun hj => h hj
    | cast i =>
      intro hi
      have h1 := eqn i.castSucc i.castSucc
      have h2 := eqn i.castSucc (Fin.last n)
      rw [lift_block] at h1
      rw [lift_column] at h2
      have zero := lostMass gs i
      rw [h1,h2] at zero
      have lower := FCC.componentBound gs
        (fun g => if g.member i.castSucc && !g.member (Fin.last n) then g.weight else 0) g hg
      have hp := g.positive
      simp only [hi,Bool.eq_false_iff.mpr h,Bool.not_false,Bool.and_self,if_true] at lower
      omega

/-- Converse argument of Theorem 2.1, second fact: the coefficients sum to
one, i.e. the weights sum to d·B in the common units 1/(d·B). -/
theorem massOne (A : Fin n → Fin n → Nat) (B d : Nat) (gs : List (Generator (Fin (n+1))))
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d * lift A B i j) :
    total gs (fun g => g.weight) = d*B := by
  have marks := containsNew A B d gs eqn
  have E : total gs (fun g => g.weight) = total gs (fun g => g.value (Fin.last n) (Fin.last n)) := by
    unfold total
    congr 1
    apply List.map_congr_left
    intro g hg
    simp [Generator.value,marks g hg]
  rw [E,eqn,lift_corner]

/-- Converse of Theorem 2.1: deleting n+1 from every generator of a conic
decomposition of 𝓛(Γ) gives a convex decomposition of Γ, with the same
coefficients and the same number of terms. -/
theorem restrictDecomposition (A : Fin n → Fin n → Nat) (B d : Nat)
    (gs : List (Generator (Fin (n+1))))
    (eqn : ∀ i j, total gs (fun g => g.value i j) = d * lift A B i j) :
    total (gs.map restrictTerm) (fun t => t.weight) = d*B ∧
    ∀ i j, total (gs.map restrictTerm) (fun t => Polytope.value t i j) = d*A i j := by
  refine ⟨?_,fun i j => ?_⟩
  · have := massOne A B d gs eqn
    simpa [total,restrictTerm,List.map_map,Function.comp_def] using this
  · have := eqn i.castSucc j.castSucc
    rw [lift_block] at this
    simpa [total,restrictTerm,Polytope.value,Generator.value,List.map_map,Function.comp_def] using this

/-- Theorem 2.1, support-preserving form: for Γ = A/B,
Γ ∈ COR_poly(n) with at most q generators iff 𝓛(Γ) ∈ COR_cone(n+1) with
at most q nonzero generators. -/
theorem thm21Support (A : Fin n → Fin n → Nat) (B q : Nat) (hB : 0 < B) :
    Polytope.Feasible A B q ↔ Verifier.Feasible (lift A B) q := by
  constructor
  · rintro ⟨_,d,ts,hd,hq,mass,entries⟩
    exact ⟨d,ts.map liftTerm,hd,by simpa using hq,(liftDecomposition A B d ts mass entries).2⟩
  · rintro ⟨d,gs,hd,hq,eqn⟩
    obtain ⟨mass,entries⟩ := restrictDecomposition A B d gs eqn
    exact ⟨hB,d,gs.map restrictTerm,hd,by simpa using hq,mass,entries⟩

/-- Theorem 2.1 (thm:p1), the equivalence used for the Karp reduction from
Problem 3 to Problem 1: Γ ∈ COR_poly(n) ⇔ 𝓛(Γ) ∈ COR_cone(n+1). -/
theorem thm21 (A : Fin n → Fin n → Nat) (B : Nat) (hB : 0 < B) :
    (∃ q, Polytope.Feasible A B q) ↔ FCC.ConeMember (lift A B) := by
  simp only [FCC.ConeMember,thm21Support A B _ hB]

/-! Relation to the homogenization `Polytope.augmented` of Theorem 2.7,
which is the same matrix with the new vertex placed first. -/

/-- Move the last vertex to the front. -/
def toFront : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 Fin.succ
/-- Move the first vertex to the back. -/
def toBack : Fin (n+1) → Fin (n+1) := Fin.cases (Fin.last n) Fin.castSucc

theorem front_back (y : Fin (n+1)) : toFront (toBack y) = y := by
  induction y using Fin.cases <;> simp [toFront,toBack]

theorem back_front (x : Fin (n+1)) : toBack (toFront x) = x := by
  induction x using Fin.lastCases <;> simp [toFront,toBack]

theorem liftAugmented (A : Fin n → Fin n → Nat) (B : Nat) (i j : Fin (n+1)) :
    lift A B i j = Polytope.augmented A B (toFront i) (toFront j) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [toFront,Polytope.augmented]

/-- Cross-check: Theorem 2.1 also follows from `Polytope.augmentedEquivalence`
by relabelling the vertices. -/
theorem thm21ViaAugmented (A : Fin n → Fin n → Nat) (B q : Nat) :
    Verifier.Feasible (lift A B) q ↔ Verifier.Feasible (Polytope.augmented A B) q := by
  have pull (M : Fin (n+1) → Fin (n+1) → Nat) (σ τ : Fin (n+1) → Fin (n+1))
      (στ : ∀ v, σ (τ v) = v) (h : Verifier.Feasible M q) :
      Verifier.Feasible (fun i j => M (σ i) (σ j)) q := by
    obtain ⟨d,gs,hd,hq,eqn⟩ := h
    let pg (g : Generator (Fin (n+1))) : Generator (Fin (n+1)) :=
      ⟨⟨fun i => g.member (σ i),g.weight⟩,g.positive,by
        obtain ⟨v,hv⟩ := g.nonempty
        exact ⟨τ v,by show g.member (σ (τ v)) = true; rw [στ]; exact hv⟩⟩
    refine ⟨d,gs.map pg,hd,by simpa using hq,fun i j => ?_⟩
    rw [← eqn]
    simp [total,pg,Generator.value,List.map_map,Function.comp_def]
  have e1 : (fun i j => lift A B (toBack i) (toBack j)) = Polytope.augmented A B := by
    funext i j; rw [liftAugmented,front_back,front_back]
  have e2 : (fun i j => Polytope.augmented A B (toFront i) (toFront j)) = lift A B := by
    funext i j; rw [liftAugmented]
  constructor
  · intro h
    have := pull _ toBack toFront back_front h
    rwa [e1] at this
  · intro h
    have := pull _ toFront toBack front_back h
    rwa [e2] at this

/-! Corollary 2.8: the normalized correlation polytope. -/

/-- M/B is a convex combination of at most q nonzero correlation
generators (coefficients g.weight/(d·B)), i.e. M/B ∈ nCOR_poly. -/
def NFeasible {V : Type} (M : V → V → Nat) (B q : Nat) :=
  0 < B ∧ ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
    total gs (fun g => g.weight) = d*B ∧
    ∀ i j, total gs (fun g => g.value i j) = d*M i j

/-- Corollary 2.8, support-preserving form: Γ ∈ COR_poly(n) with at most q
generators iff 𝓛(Γ) ∈ nCOR_poly(n+1) with at most q nonzero generators. -/
theorem cor28 (A : Fin n → Fin n → Nat) (B q : Nat) (hB : 0 < B) :
    Polytope.Feasible A B q ↔ NFeasible (lift A B) B q := by
  constructor
  · rintro ⟨_,d,ts,hd,hq,mass,entries⟩
    obtain ⟨m,e⟩ := liftDecomposition A B d ts mass entries
    exact ⟨hB,d,ts.map liftTerm,hd,by simpa using hq,m,e⟩
  · rintro ⟨_,d,gs,hd,hq,_,eqn⟩
    exact (thm21Support A B q hB).mpr ⟨d,gs,hd,hq,eqn⟩

/-- Corollary 2.8, membership form: Γ ∈ COR_poly(n) ⇔ 𝓛(Γ) ∈ nCOR_poly(n+1). -/
theorem cor28Membership (A : Fin n → Fin n → Nat) (B : Nat) (hB : 0 < B) :
    (∃ q, Polytope.Feasible A B q) ↔ ∃ q, NFeasible (lift A B) B q := by
  simp only [cor28 A B _ hB]

/-- Corollary 2.8: the Carathéodory number is preserved,
κ_poly(Γ) = κ_npoly(𝓛(Γ)). -/
theorem cor28Minimum (A : Fin n → Fin n → Nat) (B q : Nat) (hB : 0 < B) :
    Minimum (Polytope.Feasible A B) q ↔ Minimum (NFeasible (lift A B) B) q := by
  have e : Polytope.Feasible A B = NFeasible (lift A B) B := by
    funext k; exact propext (cor28 A B k hB)
  rw [e]

/-- On the image of 𝓛, membership with at most q generators in
COR_cone(n+1), COR_poly(n+1) and nCOR_poly(n+1) coincide. -/
theorem liftCoincide (A : Fin n → Fin n → Nat) (B q : Nat) (hB : 0 < B) :
    (Verifier.Feasible (lift A B) q ↔ Polytope.Feasible (lift A B) B q) ∧
    (Polytope.Feasible (lift A B) B q ↔ NFeasible (lift A B) B q) := by
  have coneToN : Verifier.Feasible (lift A B) q → NFeasible (lift A B) B q := by
    rintro ⟨d,gs,hd,hq,eqn⟩
    exact ⟨hB,d,gs,hd,hq,massOne A B d gs eqn,eqn⟩
  have nToPoly : NFeasible (lift A B) B q → Polytope.Feasible (lift A B) B q := by
    rintro ⟨_,d,gs,hd,hq,mass,eqn⟩
    refine ⟨hB,d,gs.map Polytope.fromCone,hd,by simpa using hq,?_,?_⟩
    · simpa [total,Polytope.fromCone,List.map_map,Function.comp_def] using mass
    · intro i j
      simpa [total,Polytope.fromCone,Polytope.value,Generator.value,List.map_map,
        Function.comp_def] using eqn i j
  have polyToCone : Polytope.Feasible (lift A B) B q → Verifier.Feasible (lift A B) q := by
    rintro ⟨_,d,ts,hd,hq,_,eqn⟩
    obtain ⟨gs,_,_,E,len⟩ := Polytope.splitTerms ts
    exact ⟨d,gs,hd,by omega,fun i j => (E i j).symm.trans (eqn i j)⟩
  exact ⟨⟨fun h => nToPoly (coneToN h),polyToCone⟩,
    ⟨fun h => coneToN (polyToCone h),nToPoly⟩⟩

/-! Binary form of 𝓛 and composition with the X3C hardness of Problem 5
(Theorem 2.7), giving the second claim of Corollary 2.8. -/

open Jogo.Binary in
/-- 𝓛 on binary numerators: entries are copied, no arithmetic. -/
def binaryLift (A : Fin n → Fin n → Bits) (B : Bits) (i j : Fin (n+1)) : Bits :=
  Fin.lastCases (Fin.lastCases B (fun v => A v v) j)
    (fun u => Fin.lastCases (A u u) (A u) j) i

open Jogo.Binary in
theorem binaryLiftSpec (A : Fin n → Fin n → Bits) (B : Bits) (i j : Fin (n+1)) :
    val (binaryLift A B i j) = lift (fun u v => val (A u v)) (val B) i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [binaryLift]

open Jogo.Binary in
/-- Corollary 2.8, second claim, composed with the serialized X3C reduction
and the trace scaling of Theorem 2.7: the support question for nCOR_poly is
answered YES exactly for YES instances of X3C, and every valid source
instance gives a matrix in nCOR_poly (the promise). -/
theorem normalizedX3C {s : Bits} {X : Jogo.Serialized.Instance}
    (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    let B := Polytope.denominator o.binaryEntry [true]
    let q := plus o.threshold [true]
    let M := lift (fun i j => val (o.binaryEntry i j)) (val B)
    (Jogo.Serialized.SourceYes s ↔ NFeasible M (val B) (val q)) ∧
      NFeasible M (val B) (Jogo.Serialized.vertexCount X + Jogo.Serialized.edgeCount X + 1) := by
  dsimp only
  have pos : 0 < val (Polytope.denominator (Jogo.Serialized.build X).binaryEntry [true]) := by
    rw [Polytope.denominatorSpec]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  obtain ⟨h1,h2⟩ := Polytope.serializedX3C ok
  exact ⟨h1.trans (cor28 _ _ _ pos),(cor28 _ _ _ pos).mp h2⟩

end Jogo.Lifting
