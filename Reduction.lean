import JogoDegree

namespace Jogo
open JogoDegree

/-- A positive nonsingleton support. Membership is a characteristic function.
The two witnesses exclude empty and singleton supports. -/
structure Atom (V : Type) extends Row V where
  positive : 0 < weight
  two : ∃ a b, a ≠ b ∧ member a ∧ member b

variable {V : Type} [DecidableEq V]

def entry (a : Atom V) (i j : V) : Nat :=
  if a.member i && a.member j then a.weight else 0

def mass (cs : List (Atom V)) (i j : V) := total cs (fun a => entry a i j)

def degree (vs : List V) (w : V → V → Nat) (i : V) :=
  total vs (fun j => if i = j then 0 else w i j)

private theorem addSum (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total] at *; omega

private theorem term_le (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp [total]
    · have := ih h
      simp [total] at *
      omega

private theorem degree_cons (vs : List V) (a : Atom V) (cs : List (Atom V)) (i : V) :
    degree vs (mass (a :: cs)) i = degree vs (entry a) i + degree vs (mass cs) i := by
  unfold degree
  rw [← addSum]
  congr 1
  funext j
  by_cases h : i = j <;> simp [h, mass, total]

theorem diagonal_le_degree (vs : List V) (allV : ∀ i, i ∈ vs)
    (cs : List (Atom V)) (i : V) : mass cs i i ≤ degree vs (mass cs) i := by
  induction cs with
  | nil => simp [mass, total]
  | cons a cs ih =>
    rw [degree_cons]
    change entry a i i + mass cs i i ≤ _
    apply Nat.add_le_add _ ih
    by_cases hi : a.member i
    · obtain ⟨x,y,hxy,hx,hy⟩ := a.two
      have ex : ∃ j, i ≠ j ∧ a.member j := by
        by_cases h : i = x
        · exact ⟨y,h ▸ hxy,hy⟩
        · exact ⟨x,h,hx⟩
      obtain ⟨j,hj,hm⟩ := ex
      have ht := term_le vs (fun j => if i = j then 0 else entry a i j) j (allV j)
      simpa [degree,entry,hi,hj,hm] using ht
    · simp [entry,hi]

/-- w has zero entries on nonedges. Entries are numerators in common
input units 1/B. The witness chooses a further positive denominator d. -/
def Off (w : V → V → Nat) (d : Nat) (cs : List (Atom V)) :=
  ∀ i j, i ≠ j → mass cs i j = d * w i j

def Cliques (w : V → V → Nat) (cs : List (Atom V)) :=
  ∀ a ∈ cs, ∀ i j, i ≠ j → a.member i → a.member j → 0 < w i j

omit [DecidableEq V] in
theorem extractCliques {w : V → V → Nat} {d cs} (off : Off w d cs) : Cliques w cs := by
  intro a ha i j hij hi hj
  have ht := term_le cs (fun c => entry c i j) a ha
  change entry a i j ≤ mass cs i j at ht
  rw [off i j hij] at ht
  simp [entry,hi,hj] at ht
  by_cases hz : 0 < w i j
  · exact hz
  have hzero : w i j = 0 := by omega
  rw [hzero, Nat.mul_zero] at ht
  have := a.positive
  omega

def EWCD (w : V → V → Nat) (k : Nat) :=
  ∃ (d : Nat) (cs : List (Atom V)), 0 < d ∧ Off w d cs ∧ Cliques w cs ∧ cs.length ≤ k

/-- A conic sum partitions generators into singletons and nonsingletons.
s i = 0 omits a singleton. Indexed positive terms may repeat, as in EWCD. -/
def Cone (vs : List V) (B : Nat) (w : V → V → Nat) (q : Nat) :=
  ∃ (d : Nat) (cs : List (Atom V)) (s : V → Nat), 0 < d ∧ Off w d cs ∧
    (∀ i, s i + mass cs i i = d * (B + degree vs w i)) ∧
    vs.countP (fun i => 0 < s i) + cs.length ≤ q

private theorem degree_scaled (vs : List V) {w : V → V → Nat} {d cs}
    (off : Off w d cs) (i : V) : degree vs (mass cs) i = d * degree vs w i := by
  induction vs with
  | nil => simp [degree,total]
  | cons j js ih =>
    by_cases h : i = j
    · simp [degree,total,h] at *
      exact ih
    · simp [degree,total,h,off i j h,Nat.mul_add] at *
      exact ih

theorem decision_iff (vs : List V) (_distinct : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (w : V → V → Nat) (k : Nat) :
    EWCD w k ↔ Cone vs B w (vs.length + k) := by
  constructor
  · rintro ⟨d, cs, hd, off, _, hk⟩
    let s := fun i => d * (B + degree vs w i) - mass cs i i
    refine ⟨d, cs, s, hd, off, ?_, ?_⟩
    · intro i
      have h := diagonal_le_degree vs allV cs i
      rw [degree_scaled vs off] at h
      dsimp [s]
      rw [Nat.mul_add]
      omega
    · have h := List.countP_le_length (l := vs) (p := fun i => decide (0 < s i))
      omega
  · rintro ⟨d, cs, s, hd, off, diag, budget⟩
    have forced (i : V) : 0 < s i := by
      have h := diagonal_le_degree vs allV cs i
      rw [degree_scaled vs off] at h
      have eqn := diag i
      rw [Nat.mul_add] at eqn
      have := Nat.mul_pos hd hB
      omega
    have count : vs.countP (fun i => decide (0 < s i)) = vs.length := by
      apply List.countP_eq_length.mpr
      simp [forced]
    rw [count] at budget
    exact ⟨d, cs, hd, off, extractCliques off, by omega⟩


/-- In an edge-list input an edge occurs once, with its positive numerator.
The matrix of the graph is obtained by adding these two-vertex terms. -/
structure Edge (V : Type) where
  left : V
  right : V
  distinct : left ≠ right
  weight : Nat
  positive : 0 < weight

def Edge.atom (e : Edge V) : Atom V where
  member i := decide (i = e.left ∨ i = e.right)
  weight := e.weight
  positive := e.positive
  two := ⟨e.left, e.right, e.distinct, by simp, by simp⟩

def graphWeight (es : List (Edge V)) (i j : V) :=
  if i = j then 0 else mass (es.map Edge.atom) i j

theorem edgeListFeasible (es : List (Edge V)) : EWCD (graphWeight es) es.length := by
  let cs := es.map Edge.atom
  have off : Off (graphWeight es) 1 cs := by
    intro i j hij
    simp [graphWeight,hij,cs]
  exact ⟨1, cs, by decide, off, extractCliques off, by simp [cs]⟩

theorem promise (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (es : List (Edge V)) :
    Cone vs B (graphWeight es) (vs.length + es.length) :=
  (decision_iff vs nd allV B hB _ _).mp (edgeListFeasible es)

/-- Every feasible target uses at least one singleton per vertex.
This covers thresholds below n as well. -/
theorem thresholdLowerBound {vs : List V} (allV : ∀ i, i ∈ vs)
    {B q : Nat} (hB : 0 < B) {w : V → V → Nat} (cert : Cone vs B w q) :
    vs.length ≤ q := by
  obtain ⟨d,cs,s,hd,off,diag,budget⟩ := cert
  have count : vs.countP (fun i => decide (0 < s i)) = vs.length := by
    apply List.countP_eq_length.mpr
    intro i _
    apply decide_eq_true
    have h := diagonal_le_degree vs allV cs i
    rw [degree_scaled vs off] at h
    have he := diag i
    rw [Nat.mul_add] at he
    have := Nat.mul_pos hd hB
    omega
  rw [count] at budget
  omega

def Minimum (P : Nat → Prop) (k : Nat) := P k ∧ ∀ t, P t → k ≤ t

theorem optimum (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (w : V → V → Nat) (k : Nat) :
    Minimum (EWCD w) k ↔ Minimum (Cone vs B w) (vs.length + k) := by
  have equiv := decision_iff vs nd allV B hB w
  constructor
  · rintro ⟨hk, least⟩
    refine ⟨(equiv k).mp hk, ?_⟩
    intro t ht
    have hn := thresholdLowerBound allV hB ht
    have eqn : t = vs.length + (t - vs.length) := by omega
    rw [eqn] at ht
    have := least _ ((equiv _).mpr ht)
    omega
  · rintro ⟨hk, least⟩
    refine ⟨(equiv k).mpr hk, ?_⟩
    intro t ht
    have := least _ ((equiv t).mp ht)
    omega

end Jogo
