import CutPolyhedra
import Gauge

/-! # Numerical examples of the paper

Every displayed decomposition is checked with `decide` on integer numerators.
A rational matrix `Γ = A/D` and a combination `Σ (w_t/D) X_{S_t}` are encoded
by the numerator matrix `A` and the weights `w_t`: `Decomp A ts` states
`A = Σ w_t X_{S_t}`, so the coefficient of `X_{S_t}` is `w_t/D`.
Indices are shifted by one: the paper's vertex `i` is `i-1 : Fin n`. -/

namespace Jogo.MapExamples
open JogoDegree Jogo.Maps

/-- A matrix given by its rows. -/
def mat (rows : List (List Nat)) (i j : Fin n) : Nat := (rows.getD i.1 []).getD j.1 0

/-- `w·X_S` with `S` given as a list. -/
def tm (S : List (Fin n)) (w : Nat) (h : 0 < w := by decide) : Polytope.Term (Fin n) :=
  ⟨⟨fun i => S.contains i, w⟩, h⟩

/-- `w·X_S` for a nonempty `S` containing `i`. -/
def gn (S : List (Fin n)) (w : Nat) (i : Fin n) (h : 0 < w := by decide)
    (hi : S.contains i = true := by decide) : Generator (Fin n) :=
  ⟨⟨fun i => S.contains i, w⟩, h, ⟨i, hi⟩⟩

/-- `A = Σ w_t X_{S_t}` entrywise. -/
def Decomp (A : Fin n → Fin n → Nat) (ts : List (Polytope.Term (Fin n))) : Prop :=
  ∀ i j, total ts (fun t => Polytope.value t i j) = A i j

instance (A : Fin n → Fin n → Nat) (ts : List (Polytope.Term (Fin n))) :
    Decidable (Decomp A ts) := by unfold Decomp; infer_instance

def wsum (ts : List (Polytope.Term (Fin n))) : Nat := total ts (fun t => t.weight)

theorem polyOfDecomp (A : Fin n → Fin n → Nat) (ts : List (Polytope.Term (Fin n))) (B : Nat)
    (hB : 0 < B) (h : Decomp A ts) (hm : wsum ts = B) : Polytope.Feasible A B ts.length :=
  ⟨hB, 1, ts, by decide, Nat.le_refl _, by rw [← hm]; simp [wsum],
    fun i j => by rw [h i j]; simp⟩

theorem coneOfDecomp (A : Fin n → Fin n → Nat) (gs : List (Generator (Fin n)))
    (h : Decomp A (gs.map Polytope.fromCone)) : Verifier.Feasible A gs.length :=
  ⟨1, gs, by decide, Nat.le_refl _, fun i j => by
    have := h i j; rw [total_map] at this; rw [Nat.one_mul, ← this]; rfl⟩

/-! ## Class totals on `𝕊^2`

On two indices a weighted list of sets is determined, entrywise and in total
weight, by the four class totals of the supports `{1}`, `{2}`, `{1,2}` and `∅`.
Each class with positive total uses at least one term. -/

theorem classes (ts : List (Polytope.Term (Fin 2))) :
    ∃ a b c e : Nat,
      total ts (fun t => Polytope.value t 0 0) = a + c ∧
      total ts (fun t => Polytope.value t 1 1) = b + c ∧
      total ts (fun t => Polytope.value t 0 1) = c ∧
      total ts (fun t => t.weight) = a + b + c + e ∧
      min a 1 + min b 1 + min c 1 + min e 1 ≤ ts.length := by
  induction ts with
  | nil => exact ⟨0, 0, 0, 0, by simp [total]⟩
  | cons t ts ih =>
    obtain ⟨a, b, c, e, h00, h11, h01, hw, hl⟩ := ih
    have hp := t.positive
    simp only [total_cons, h00, h11, h01, hw, List.length_cons]
    cases h0 : t.member 0 <;> cases h1 : t.member 1
    · exact ⟨a, b, c, e + t.weight, by simp [Polytope.value, h0, h1]; omega⟩
    · exact ⟨a, b + t.weight, c, e, by simp [Polytope.value, h0, h1]; omega⟩
    · exact ⟨a + t.weight, b, c, e, by simp [Polytope.value, h0, h1]; omega⟩
    · exact ⟨a, b, c + t.weight, e, by simp [Polytope.value, h0, h1]; omega⟩

theorem coneClasses (gs : List (Generator (Fin 2))) :
    ∃ a b c e : Nat,
      total gs (fun g => g.value 0 0) = a + c ∧
      total gs (fun g => g.value 1 1) = b + c ∧
      total gs (fun g => g.value 0 1) = c ∧
      min a 1 + min b 1 + min c 1 + min e 1 ≤ gs.length := by
  obtain ⟨a, b, c, e, h00, h11, h01, _, hl⟩ := classes (gs.map Polytope.fromCone)
  rw [total_map] at h00 h11 h01
  exact ⟨a, b, c, e, h00, h11, h01, by simpa using hl⟩

/-! ## The matrix `Γ = [[3,2],[2,3]]` of the example after Theorem 2.1 -/

def Γ : Fin 2 → Fin 2 → Nat := mat [[3,2],[2,3]]

/-- `Γ/5 = 2/5 X_{12} + 1/5 X_1 + 1/5 X_2 + 1/5 X_∅` (example after Thm 2.1). -/
def thm21Terms : List (Polytope.Term (Fin 2)) := [tm [0,1] 2, tm [0] 1, tm [1] 1, tm [] 1]

theorem thm21_decomp : Decomp Γ thm21Terms ∧ wsum thm21Terms = 5 := by decide

theorem thm21_poly : Polytope.Feasible Γ 5 4 :=
  polyOfDecomp Γ thm21Terms 5 (by decide) thm21_decomp.1 thm21_decomp.2

/-- Numerators of the lifting map: `𝓛(A/D) = liftNum A D / D`, with the new
index `n+1` last. -/
def liftNum (A : Fin n → Fin n → Nat) (D : Nat) (i j : Fin (n+1)) : Nat :=
  if h : i.1 < n then
    (if h' : j.1 < n then A ⟨i.1, h⟩ ⟨j.1, h'⟩ else A ⟨i.1, h⟩ ⟨i.1, h⟩)
  else (if h' : j.1 < n then A ⟨j.1, h'⟩ ⟨j.1, h'⟩ else D)

/-- The lifting example of Sect. 2.1: `𝓛([[1,1/2],[1/2,1/2]])`. -/
theorem lifting_example :
    ∀ i j, liftNum (mat [[2,1],[1,1]] : Fin 2 → Fin 2 → Nat) 2 i j =
      (mat [[2,1,2],[1,1,1],[2,1,2]] : Fin 3 → Fin 3 → Nat) i j := by decide

/-- `𝓛(Γ/5) = [[3,2,3],[2,3,3],[3,3,5]]/5
   = 2/5 X_{123} + 1/5 X_{13} + 1/5 X_{23} + 1/5 X_3`. -/
def liftTerms : List (Polytope.Term (Fin 3)) := [tm [0,1,2] 2, tm [0,2] 1, tm [1,2] 1, tm [2] 1]

theorem thm21_lift :
    (∀ i j, liftNum Γ 5 i j = (mat [[3,2,3],[2,3,3],[3,3,5]] : Fin 3 → Fin 3 → Nat) i j) ∧
      Decomp (liftNum Γ 5) liftTerms ∧ wsum liftTerms = 5 ∧
      ∀ t ∈ liftTerms, t.member 2 = true := by decide

/-- Hence `𝓛(Γ/5)` lies in `COR_cone(3)` and, every set containing `3` with
coefficients summing to one, in `COR_poly(3)` and in the normalized polytope
with four nonzero generators (example after Corollary 2.8). -/
theorem thm21_liftCone : Verifier.Feasible (liftNum Γ 5) 4 :=
  coneOfDecomp _ [gn [0,1,2] 2 2, gn [0,2] 1 2, gn [1,2] 1 2, gn [2] 1 2] (by decide)

theorem cor28_example : Polytope.Feasible (liftNum Γ 5) 5 4 ∧ ∀ t ∈ liftTerms, ∃ i, t.member i :=
  ⟨polyOfDecomp _ liftTerms 5 (by decide) thm21_lift.2.1 thm21_lift.2.2.1,
    fun t ht => ⟨2, thm21_lift.2.2.2 t ht⟩⟩

/-- The existing homogenization `Polytope.augmented` is the lifting map with the
new index first; it gives the same cone membership. -/
theorem thm21_augmented : Verifier.Feasible (Polytope.augmented Γ 5) 4 :=
  (Polytope.augmentedEquivalence Γ 5 4 (by decide)).mp thm21_poly

/-! ## Example after Theorem 2.2 -/

/-- The construction for the edgeless graph on two vertices, `t = 2`, `n = 3`:
`Γ_ii = n` for `i < n`, `Γ_{in} = 1`, `Γ_{nn} = t`, zero on the nonedge. -/
def structured : Fin 3 → Fin 3 → Nat := fun i j =>
  if i = j then (if i.1 < 2 then 3 else 2) else if i.1 = 2 ∨ j.1 = 2 then 1 else 0

theorem thm22_example :
    (∀ i j, structured i j = (mat [[3,0,1],[0,3,1],[1,1,2]] : Fin 3 → Fin 3 → Nat) i j) ∧
      Decomp structured [tm [0,2] 1, tm [1,2] 1, tm [0] 2, tm [1] 2] := by decide

/-! ## Examples after Theorem 2.4 -/

/-- `Γ_ii = 1 + deg_w(i)` and `Γ_ij = w_ij` (the construction of Thm 2.4),
for the vertex list `vs`. -/
def ewcdMatrix (vs : List (Fin n)) (w : Fin n → Fin n → Nat) (i j : Fin n) : Nat :=
  if i = j then 1 + degree vs w i else w i j

def vs2 : List (Fin 2) := [0,1]
def vs3 : List (Fin 3) := [0,1,2]

def wK2 : Fin 2 → Fin 2 → Nat := fun i j => if i = j then 0 else 2

def wPath : Fin 3 → Fin 3 → Nat := mat [[0,2,0],[2,0,1],[0,1,0]]

theorem thm24_examples :
    (∀ i j, ewcdMatrix vs2 wK2 i j = Γ i j) ∧
      Decomp Γ [tm [0,1] 2, tm [0] 1, tm [1] 1] ∧
    (∀ i j, ewcdMatrix vs3 wPath i j = (mat [[3,2,0],[2,4,1],[0,1,2]] : Fin 3 → Fin 3 → Nat) i j) ∧
      Decomp (ewcdMatrix vs3 wPath) [tm [0,1] 2, tm [1,2] 1, tm [0] 1, tm [1] 1, tm [2] 1] := by decide

theorem rawConeIff (vs : List (Fin n)) (w : Fin n → Fin n → Nat) (q : Nat) :
    RawCone vs 1 w q ↔ Verifier.Feasible (ewcdMatrix vs w) q := by
  constructor
  · rintro ⟨d, gs, hd, hq, eqn⟩
    refine ⟨d, gs, hd, hq, fun i j => ?_⟩
    rw [eqn i j]; unfold ewcdMatrix; split <;> rfl
  · rintro ⟨d, gs, hd, hq, eqn⟩
    refine ⟨d, gs, hd, hq, fun i j => ?_⟩
    rw [eqn i j]; unfold ewcdMatrix; split <;> rfl

theorem minimumIff {P Q : Nat → Prop} (h : ∀ q, P q ↔ Q q) (k : Nat) :
    Minimum P k ↔ Minimum Q k := by
  have : P = Q := funext fun q => propext (h q)
  rw [this]

/-- `ewcd(K_2, (2)) = 1`. -/
theorem ewcdK2 : Minimum (EWCD wK2) 1 := by
  constructor
  · let a : Atom (Fin 2) := ⟨⟨fun _ => true, 2⟩, by decide, ⟨0, 1, by decide, rfl, rfl⟩⟩
    refine ⟨1, [a], by decide, ?_, ?_, by decide⟩
    · intro i j hij; revert i j; decide
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      subst hx; decide
  · rintro t ⟨d, cs, hd, off, _, hl⟩
    cases cs with
    | nil =>
      have := off 0 1 (by decide)
      simp [Jogo.mass, total, wK2] at this; omega
    | cons a as => simp at hl; omega

/-- `ewcd` of the weighted path of Figure 2 is `2`. -/
theorem ewcdPath : Minimum (EWCD wPath) 2 := by
  constructor
  · let a : Atom (Fin 3) := ⟨⟨fun i => [0,1].contains i, 2⟩, by decide, ⟨0, 1, by decide, rfl, rfl⟩⟩
    let b : Atom (Fin 3) := ⟨⟨fun i => [1,2].contains i, 1⟩, by decide, ⟨1, 2, by decide, rfl, rfl⟩⟩
    refine ⟨1, [a, b], by decide, ?_, ?_, by decide⟩
    · intro i j hij; revert i j; decide
    · intro x hx i j hij hi hj
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> revert i j hij hi hj <;> decide
  · rintro t ⟨d, cs, hd, off, _, hl⟩
    match cs, hl with
    | [], _ =>
      have := off 0 1 (by decide)
      simp [Jogo.mass, total, wPath, mat] at this; omega
    | [a], _ =>
      have h01 := off 0 1 (by decide)
      have h12 := off 1 2 (by decide)
      have h02 := off 0 2 (by decide)
      have hp := a.positive
      simp only [Jogo.mass, total, entry, List.map, List.sum_cons, List.sum_nil] at h01 h12 h02
      cases e0 : a.member 0 <;> cases e1 : a.member 1 <;> cases e2 : a.member 2 <;>
        simp [e0, e1, e2, wPath, mat] at h01 h12 h02 <;> omega
    | _ :: _ :: _, hl => simp at hl; omega

/-- `κ_cone(Γ) = 3 = 2 + ewcd(K_2,(2))` (example after Theorem 2.4). -/
theorem kappaConeΓ : Minimum (Verifier.Feasible Γ) 3 := by
  have h := (rawOptimum vs2 (by decide) (by decide) 1 (by decide) wK2 1).mp ewcdK2
  have e : ewcdMatrix vs2 wK2 = Γ := funext fun i => funext fun j => thm24_examples.1 i j
  rw [← e]
  exact (minimumIff (rawConeIff vs2 wK2) _).mp h

/-- `κ_cone(Γ̂) = 5 = 3 + ewcd(G,w)` for the weighted path. -/
theorem kappaConePath : Minimum (Verifier.Feasible (ewcdMatrix vs3 wPath)) 5 :=
  (minimumIff (rawConeIff vs3 wPath) _).mp
    ((rawOptimum vs3 (by decide) (by decide) 1 (by decide) wPath 2).mp ewcdPath)

/-! ## Example after Theorem 2.6: a dual certificate for the gauge -/

/-- `⟨Y, M⟩` over the index list `vs`. -/
def pair (vs : List V) (Y : V → V → Int) (M : V → V → Int) : Int :=
  (vs.map fun i => (vs.map fun j => Y i j * M i j).sum).sum

theorem sum_map_add (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul (xs : List α) (k : Int) (f : α → Int) :
    (xs.map fun x => k * f x).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem pair_add (vs : List V) (Y M M' : V → V → Int) :
    pair vs Y (fun i j => M i j + M' i j) = pair vs Y M + pair vs Y M' := by
  simp only [pair, Int.mul_add, sum_map_add]

theorem pair_smul (vs : List V) (Y M : V → V → Int) (k : Int) :
    pair vs Y (fun i j => k * M i j) = k * pair vs Y M := by
  simp only [pair, Int.mul_left_comm _ k, sum_map_mul]

theorem pair_zero (vs : List V) (Y : V → V → Int) : pair vs Y (fun _ _ => 0) = 0 := by
  have := pair_smul vs Y (fun _ _ => 0) 0
  simpa using this

/-- Weak duality: if `⟨Y, X_S⟩ ≤ c` for every support, then every conic
combination satisfies `⟨Y, Σ w_g X_{S_g}⟩ ≤ c·Σ w_g`. -/
theorem dualBound (vs : List V) (Y : V → V → Int) (c : Int)
    (hY : ∀ S, pair vs Y (Cut.gen S) ≤ c) (gs : List (Generator V)) :
    pair vs Y (fun i j => (total gs (fun g => g.value i j) : Int)) ≤
      c * (total gs (fun g => g.weight) : Int) := by
  induction gs with
  | nil => simp [total, pair_zero]
  | cons g gs ih =>
    have e : (fun i j => ((total (g :: gs) (fun g => g.value i j) : Nat) : Int)) =
        fun i j => (g.weight : Int) * Cut.gen g.member i j +
          (total gs (fun g => g.value i j) : Int) := by
      funext i j; rw [total_cons]; push_cast
      unfold Generator.value Cut.gen; split <;> simp
    rw [e, pair_add, pair_smul, total_cons]; push_cast
    have h1 := Int.mul_le_mul_of_nonneg_left (hY g.member) (Int.ofNat_nonneg g.weight)
    rw [Int.mul_add, Int.mul_comm c]; omega

/-- A gauge bound `μ(A) ≤ B` implies `⟨Y, A⟩ ≤ c·B`. -/
theorem gaugeDual (vs : List V) (Y : V → V → Int) (c : Int) (hc : 0 ≤ c)
    (hY : ∀ S, pair vs Y (Cut.gen S) ≤ c) (A : V → V → Nat) (B : Nat) (h : Gauge.AtMost A B) :
    pair vs Y (fun i j => (A i j : Int)) ≤ c * B := by
  obtain ⟨d, gs, hd, hm, eqn⟩ := h
  have h1 := dualBound vs Y c hY gs
  have e : (fun i j => ((total gs (fun g => g.value i j) : Nat) : Int)) =
      fun i j => (d : Int) * (A i j : Int) := by
    funext i j; rw [eqn]; push_cast; rfl
  rw [e, pair_smul] at h1
  have h2 : c * (total gs (fun g => g.weight) : Int) ≤ c * ((d * B : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hc
  push_cast at h2
  have h3 : (d : Int) * pair vs Y (fun i j => (A i j : Int)) ≤ d * (c * B) := by
    rw [Int.mul_left_comm]; omega
  exact Int.le_of_mul_le_mul_left h3 (by omega)

def scaleGen (s : Nat) (hs : 0 < s) (g : Generator V) : Generator V :=
  ⟨⟨g.member, s * g.weight⟩, Nat.mul_pos hs g.positive, g.nonempty⟩

theorem scaledAtMost (A : V → V → Nat) (gs : List (Generator V))
    (h : ∀ i j, total gs (fun g => g.value i j) = A i j) (s r : Nat) (hs : 0 < s)
    (hr : s * total gs (fun g => g.weight) ≤ r) : Gauge.AtMost (fun i j => s * A i j) r := by
  refine ⟨1, gs.map (scaleGen s hs), by decide, ?_, fun i j => ?_⟩
  · rw [total_map]; simp only [scaleGen]; rw [total_mul]; omega
  · rw [total_map, total_congr _ _ (fun g => s * g.value i j)
      (fun g => by unfold scaleGen Generator.value; cases h1 : g.member i <;> cases h2 : g.member j <;>
        simp [h1, h2]), total_mul, h]; simp

/-- The matrix of the example after Theorem 2.6 (path `1–2–3`, `t = 2`), rows
and columns ordered `1,2,3,a_12,a_23`. -/
def M5 : Fin 5 → Fin 5 → Nat :=
  mat [[2,1,0,1,0],[1,3,1,1,1],[0,1,2,0,1],[1,1,0,2,0],[0,1,1,0,2]]

def pathEdges : List (Nat × Nat) := [(0,1),(1,2)]

def isEdge (i j : Nat) : Bool := pathEdges.contains (i,j) || pathEdges.contains (j,i)

/-- The construction in the proof of Theorem 2.6(i), written from its rules. -/
def gaugeMat (i j : Fin 5) : Nat :=
  if i.1 < 3 ∧ j.1 < 3 then
    (if i = j then 1 + ((List.range 3).filter (fun k => isEdge i.1 k)).length
     else if isEdge i.1 j.1 then 1 else 0)
  else if 3 ≤ i.1 ∧ 3 ≤ j.1 then (if i = j then 2 else 0)
  else
    let a := if 3 ≤ i.1 then i.1 - 3 else j.1 - 3
    let v := if 3 ≤ i.1 then j.1 else i.1
    match pathEdges[a]? with
    | some (x, y) => if v = x ∨ v = y then 1 else 0
    | none => 0

def promiseGens : List (Generator (Fin 5)) :=
  [gn [0] 1 0, gn [1] 1 1, gn [2] 1 2, gn [3] 1 3, gn [4] 1 4, gn [3,0,1] 1 3, gn [4,1,2] 1 4]

def optimalGens : List (Generator (Fin 5)) :=
  [gn [0,1] 1 0, gn [2] 1 2, gn [3,0] 1 3, gn [3,1] 1 3, gn [4] 1 4, gn [4,1,2] 1 4]

theorem thm26_example :
    (∀ i j, gaugeMat i j = M5 i j) ∧
      Decomp M5 (promiseGens.map Polytope.fromCone) ∧
      Decomp M5 (optimalGens.map Polytope.fromCone) ∧
      total optimalGens (fun g => g.weight) = 6 := by decide

/-- The dual certificate: `Y_ii = 2` on `{1,3,a_12,a_23}` and `Y_ij = -1` for
distinct `i,j` in that set; then `⟨Y,X_S⟩ = 2k - k(k-1) ≤ 2` for `k = |S ∖ {2}|`. -/
def Y5 (i j : Fin 5) : Int :=
  if i.1 = 1 ∨ j.1 = 1 then 0 else if i = j then 2 else -1

def boolVec5 (b0 b1 b2 b3 b4 : Bool) : Fin 5 → Bool := fun i => [b0,b1,b2,b3,b4].getD i.1 false

theorem Y5_bound : ∀ S, pair (List.finRange 5) Y5 (Cut.gen S) ≤ 2 := by
  have key : ∀ b0 b1 b2 b3 b4 : Bool,
      pair (List.finRange 5) Y5 (Cut.gen (boolVec5 b0 b1 b2 b3 b4)) ≤ 2 := by decide
  intro S
  have e : S = boolVec5 (S 0) (S 1) (S 2) (S 3) (S 4) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
  rw [e]; exact key _ _ _ _ _

/-- `μ(Γ) = 6 = 2|E| + fcc(G)` for the example after Theorem 2.6: for every
rational `ρ = r/s`, `μ(Γ) ≤ ρ` iff `6 ≤ ρ`. -/
theorem thm26_gauge (r s : Nat) (hs : 0 < s) : Gauge.AtMost (fun i j => s * M5 i j) r ↔ 6 * s ≤ r := by
  constructor
  · intro h
    have h1 := gaugeDual (List.finRange 5) Y5 2 (by decide) Y5_bound _ r h
    have e : (fun i j => (((s * M5 i j : Nat)) : Int)) = fun i j => (s : Int) * (M5 i j : Int) := by
      funext i j; push_cast; rfl
    rw [e, pair_smul] at h1
    have v : pair (List.finRange 5) Y5 (fun i j => (M5 i j : Int)) = 12 := by decide
    rw [v] at h1
    omega
  · intro h
    exact scaledAtMost M5 optimalGens (fun i j => by
      have := thm26_example.2.2.1 i j
      rw [total_map] at this; exact this) s r hs (by rw [thm26_example.2.2.2]; omega)

/-! ## Example after Theorem 2.7 -/

/-- `Γ/7 = 2/7 X_{12} + 1/7 X_1 + 1/7 X_2 + 3/7 X_∅`. -/
theorem thm27_decomp : Decomp Γ [tm [0,1] 2, tm [0] 1, tm [1] 1, tm [] 3] ∧
    wsum [tm [0,1] 2, tm [0] 1, tm [1] 1, (tm [] 3 : Polytope.Term (Fin 2))] = 7 := by decide

/-- `κ_poly(Γ/7) = 4 = κ_cone(Γ) + 1`, from Theorem 2.7 as formalized. -/
theorem kappaPolyΓ7 : Minimum (Polytope.Feasible Γ 7) 4 := by
  have h := (Polytope.minimumShift vs2 (by decide) Γ 1 3 (by decide)).mp kappaConeΓ
  have e : 1 + Polytope.trace vs2 Γ = 7 := by decide
  rwa [e] at h

/-! ## Example after Corollary 2.9 -/

def S12 : Fin 2 → Bool := fun _ => true
def S1 : Fin 2 → Bool := fun i => i == 0
def S2 : Fin 2 → Bool := fun i => i == 1
def S0 : Fin 2 → Bool := fun _ => false

/-- BQP coordinates of `Γ/5` are `(3/5,3/5,2/5)` (numerators over `5`); the
vertices for `{1,2}`, `{1}`, `{2}`, `∅` are `(1,1,1)`, `(1,0,0)`, `(0,1,0)`,
`(0,0,0)`, and `(3,3,2) = 2(1,1,1) + (1,0,0) + (0,1,0) + (0,0,0)`. -/
theorem cor29_example :
    (BQP.coordX (fun i j => (Γ i j : Int)) 0, BQP.coordX (fun i j => (Γ i j : Int)) 1,
      BQP.coordY (fun i j => (Γ i j : Int)) 0 1) = ((3 : Int), (3 : Int), (2 : Int)) ∧
    (BQP.vx S12 0, BQP.vx S12 1, BQP.vy S12 0 1) = ((1 : Int), (1 : Int), (1 : Int)) ∧
    (BQP.vx S1 0, BQP.vx S1 1, BQP.vy S1 0 1) = ((1 : Int), (0 : Int), (0 : Int)) ∧
    (BQP.vx S2 0, BQP.vx S2 1, BQP.vy S2 0 1) = ((0 : Int), (1 : Int), (0 : Int)) ∧
    (BQP.vx S0 0, BQP.vx S0 1, BQP.vy S0 0 1) = ((0 : Int), (0 : Int), (0 : Int)) ∧
    ∀ k : Fin 3, [3, 3, 2].getD k.1 (0 : Int) =
      2 * [1, 1, 1].getD k.1 0 + [1, 0, 0].getD k.1 0 + [0, 1, 0].getD k.1 0 + [0, 0, 0].getD k.1 0 := by
  decide

theorem cor29_feasible :
    BQP.Feasible (BQP.coordX (fun i j => (Γ i j : Int))) (BQP.coordY (fun i j => (Γ i j : Int))) 5 4 := by
  refine ⟨by decide, 1, thm21Terms, by decide, by decide, by decide, ?_, ?_⟩
  · intro i; revert i; decide
  · intro i j _; revert i j; decide

theorem cor29_viaMap :
    BQP.Feasible (BQP.coordX (fun i j => (Γ i j : Int))) (BQP.coordY (fun i j => (Γ i j : Int))) 5 4 :=
  (BQP.bqpIff Γ (by decide) 5 4).mp thm21_poly

/-! ## Example after Corollary 2.10 -/

/-- With the edges of `K_3` ordered `01, 02, 12`, `Φ(Γ) = (3,3,2)`. -/
theorem cor210_phi :
    Cut.natPhi Γ none (some 0) = 3 ∧ Cut.natPhi Γ none (some 1) = 3 ∧
      Cut.natPhi Γ (some 0) (some 1) = 2 := by decide

theorem forall_edges (P : Option (Fin 2) → Option (Fin 2) → Prop)
    (h0 : ∀ i, P none (some i)) (h1 : ∀ i, P (some i) none)
    (h2 : ∀ i j, i ≠ j → P (some i) (some j)) : ∀ u v, u ≠ v → P u v := by
  intro u v huv
  cases u <;> cases v
  · exact absurd rfl huv
  · exact h0 _
  · exact h1 _
  · exact h2 _ _ (fun e => huv (e ▸ rfl))

/-- `Φ(Γ) = 2δ({1,2}) + δ({1}) + δ({2})` on every edge. -/
theorem cor210_cuts : ∀ u v, u ≠ v →
    Cut.natPhi Γ u v = 2 * (Cut.delta (Cut.rooted S12) u v : Int) +
      Cut.delta (Cut.rooted S1) u v + Cut.delta (Cut.rooted S2) u v := by
  apply forall_edges <;> decide

def cutTerms : List (Cut.Term (Fin 2)) :=
  [⟨Cut.rooted S12, 2, by decide⟩, ⟨Cut.rooted S1, 1, by decide⟩, ⟨Cut.rooted S2, 1, by decide⟩]

/-- The same coefficients and three nonzero cut vectors give `Φ(Γ) ∈ CUT_cone(3)`. -/
theorem cor210_cone : Cut.ConeFeasible (Cut.natPhi Γ) 3 := by
  refine ⟨1, cutTerms, by decide, by decide, ?_, ?_⟩
  · intro t ht
    simp only [cutTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨some 0, none, by decide⟩
    · exact ⟨some 0, none, by decide⟩
    · exact ⟨some 1, none, by decide⟩
  · apply forall_edges <;> decide

theorem cor210_viaMap : Cut.ConeFeasible (Cut.natPhi Γ) 3 :=
  (Cut.coneIff Γ 3).mp kappaConeΓ.1

/-- `Φ(Γ/5) ∈ CUT_poly(3)` with four cut vectors, including `δ(∅) = 0`. -/
theorem cor210_poly : Cut.PolyFeasible (Cut.natPhi Γ) 5 4 := (Cut.polyIff Γ 5 4).mp thm21_poly

/-! ## Examples of the five problems (Sect. 1.4), all on `𝕊^2` -/

/-- Eq. (intro-conic-example): `[[3/2,1],[1,3/2]] = X_{12} + 1/2 X_1 + 1/2 X_2`
(denominator `2`), and Eq. (intro-convex-example):
`[[1/2,1/3],[1/3,1/2]] = 1/3 X_{12} + 1/6 X_1 + 1/6 X_2 + 1/3 X_∅` (denominator `6`). -/
theorem intro_examples :
    Decomp Γ [tm [0,1] 2, tm [0] 1, tm [1] 1] ∧
    Decomp Γ [tm [0,1] 2, tm [0] 1, tm [1] 1, tm [] 2] ∧
      wsum [tm [0,1] 2, tm [0] 1, tm [1] 1, (tm [] 2 : Polytope.Term (Fin 2))] = 6 := by decide

/-- Problem 1: `[[3/2,1],[1,3/2]]` is a yes-instance; `[[0,1],[1,2]]` is a
no-instance because `c ≤ a` for every conic combination. -/
theorem problem1 :
    Verifier.Feasible Γ 3 ∧ ∀ q, ¬ Verifier.Feasible (mat [[0,1],[1,2]] : Fin 2 → Fin 2 → Nat) q := by
  refine ⟨kappaConeΓ.1, ?_⟩
  rintro q ⟨d, gs, hd, _, eqn⟩
  obtain ⟨a, b, c, e, h00, h11, h01, _⟩ := coneClasses gs
  have := eqn 0 0; have := eqn 0 1
  simp [mat] at *; omega

/-- Problem 2: `κ_cone([[3/2,1],[1,3/2]]) = 3`, and
`[[2,1],[1,1]] = X_1 + X_{12}` has `κ_cone = 2`. -/
theorem problem2 :
    Minimum (Verifier.Feasible Γ) 3 ∧
      Decomp (mat [[2,1],[1,1]] : Fin 2 → Fin 2 → Nat) [tm [0] 1, tm [0,1] 1] ∧
      Minimum (Verifier.Feasible (mat [[2,1],[1,1]] : Fin 2 → Fin 2 → Nat)) 2 := by
  refine ⟨kappaConeΓ, by decide, ?_, ?_⟩
  · exact coneOfDecomp _ [gn [0] 1 0, gn [0,1] 1 0] (by decide)
  · rintro t ⟨d, gs, hd, hq, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hl⟩ := coneClasses gs
    have := eqn 0 0; have := eqn 1 1; have := eqn 0 1
    simp [mat] at *; omega

/-- Problem 3: `[[1/2,1/3],[1/3,1/2]]` is a yes-instance; the matrix
`X_1 + 1/6 X_2 + 1/3 X_{12} = [[4/3,1/3],[1/3,1/2]]` (denominator 6) and
`[[3/2,1],[1,3/2]]` (denominator 2) are no-instances. -/
theorem problem3 :
    Polytope.Feasible Γ 6 4 ∧
      Decomp (mat [[8,2],[2,3]] : Fin 2 → Fin 2 → Nat) [tm [0] 6, tm [1] 1, tm [0,1] 2] ∧
      (∀ q, ¬ Polytope.Feasible (mat [[8,2],[2,3]] : Fin 2 → Fin 2 → Nat) 6 q) ∧
      (∀ q, ¬ Polytope.Feasible Γ 2 q) := by
  refine ⟨polyOfDecomp Γ _ 6 (by decide) intro_examples.2.1 intro_examples.2.2, by decide, ?_, ?_⟩
  · rintro q ⟨_, d, ts, hd, _, hm, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hw, _⟩ := classes ts
    have := eqn 0 0; have := eqn 1 1; have := eqn 0 1
    simp [mat] at *; omega
  · rintro q ⟨_, d, ts, hd, _, hm, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hw, _⟩ := classes ts
    have := eqn 0 0; have := eqn 1 1; have := eqn 0 1
    simp [Γ, mat] at *; omega

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

/-- Problem 4: `Γ/2 = [[3/2,1],[1,3/2]] ∈ ρ·COR_poly(2)` for `ρ = r/s > 0`
iff `ρ ≥ 2`; thus its correlation gauge is `2`. -/
theorem problem4 (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    (∃ q, Cut.CorScaled Γ 2 r s q) ↔ 2 * s ≤ r := by
  constructor
  · rintro ⟨q, _, d, ts, hd, _, hm, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hw, _⟩ := classes ts
    have e00 := eqn 0 0; have e11 := eqn 1 1; have e01 := eqn 0 1
    simp only [Γ, mat] at e00 e11 e01
    simp at e00 e11 e01
    rw [hw] at hm
    -- `a + b + c ≥ 4·d·s` and the total mass is `2·d·r`
    have h1 : 4 * (d * s) ≤ 2 * (d * r) := by
      rw [Nat.mul_left_comm d 2 r] at hm
      have : d * (s * 3) = 3 * (d * s) := by rw [Nat.mul_comm s 3, Nat.mul_left_comm]
      have : d * (s * 2) = 2 * (d * s) := by rw [Nat.mul_comm s 2, Nat.mul_left_comm]
      omega
    have h2 : d * (2 * s) ≤ d * r := by rw [Nat.mul_left_comm]; omega
    exact Nat.le_of_mul_le_mul_left h2 hd
  · intro h
    by_cases hz : 2 * s = r
    · refine ⟨3, by omega, 1, [⟨⟨fun _ => true, 2*s⟩, Nat.mul_pos (by decide) hs⟩, ⟨⟨fun i => i == 0, s⟩, hs⟩,
        ⟨⟨fun i => i == 1, s⟩, hs⟩], by decide, by simp, ?_, ?_⟩
      · simp [total]; omega
      · refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
          simp [total, Polytope.value, Γ, mat] <;> omega
    · refine ⟨4, by omega, 1, [⟨⟨fun _ => true, 2*s⟩, Nat.mul_pos (by decide) hs⟩, ⟨⟨fun i => i == 0, s⟩, hs⟩,
        ⟨⟨fun i => i == 1, s⟩, hs⟩, ⟨⟨fun _ => false, 2*r - 4*s⟩, by show 0 < 2*r - 4*s; omega⟩], by decide, by simp, ?_, ?_⟩
      · simp [total]; omega
      · refine fin2_cases _ (fin2_cases _ ?_ ?_) (fin2_cases _ ?_ ?_) <;>
          simp [total, Polytope.value, Γ, mat] <;> omega

/-- Problem 5: `κ_poly([[1/2,1/3],[1/3,1/2]]) = 4`, and
`[[1,1/3],[1/3,1/3]] = 2/3 X_1 + 1/3 X_{12}` has `κ_poly = 2`. -/
theorem problem5 :
    Minimum (Polytope.Feasible Γ 6) 4 ∧
      Decomp (mat [[3,1],[1,1]] : Fin 2 → Fin 2 → Nat) [tm [0] 2, tm [0,1] 1] ∧
      Minimum (Polytope.Feasible (mat [[3,1],[1,1]] : Fin 2 → Fin 2 → Nat) 3) 2 := by
  refine ⟨⟨problem3.1, ?_⟩, by decide, ⟨?_, ?_⟩⟩
  · rintro t ⟨_, d, ts, hd, hq, hm, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hw, hl⟩ := classes ts
    have := eqn 0 0; have := eqn 1 1; have := eqn 0 1
    simp [Γ, mat] at *; omega
  · exact polyOfDecomp _ [tm [0] 2, tm [0,1] 1] 3 (by decide) (by decide) (by decide)
  · rintro t ⟨_, d, ts, hd, hq, hm, eqn⟩
    obtain ⟨a, b, c, e, h00, h11, h01, hw, hl⟩ := classes ts
    have := eqn 0 0; have := eqn 1 1; have := eqn 0 1
    simp [mat] at *; omega

/-- Sect. 3: `[[1,2],[2,4]] = v vᵀ` with `v = (1,2)` is completely positive but
violates `Γ_12 ≤ Γ_11`, so it is not in `COR_cone(2)`. -/
theorem cp_example :
    (∀ i j, (mat [[1,2],[2,4]] : Fin 2 → Fin 2 → Nat) i j = [1,2].getD i.1 0 * [1,2].getD j.1 0) ∧
      ∀ q, ¬ Verifier.Feasible (mat [[1,2],[2,4]] : Fin 2 → Fin 2 → Nat) q := by
  refine ⟨by decide, ?_⟩
  rintro q ⟨d, gs, hd, _, eqn⟩
  obtain ⟨a, b, c, e, h00, h11, h01, _⟩ := coneClasses gs
  have := eqn 0 0; have := eqn 0 1
  simp [mat] at *; omega

end Jogo.MapExamples
