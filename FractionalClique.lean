import Polytope

namespace Jogo.FCC
open JogoDegree

/-- Zero-weight and empty rows are allowed. Removing either is harmless.
For an FCC witness, the units are 1/d. -/
def IsClique (adj : V → V → Bool) (r : Row V) : Prop :=
  ∀ i j, i ≠ j → r.member i → r.member j → adj i j

def contribution (r : Row V) (i : V) := if r.member i then r.weight else 0
def coverage (rs : List (Row V)) (i : V) := total rs (fun r => contribution r i)
def weight (rs : List (Row V)) := total rs Row.weight

def Cover (adj : V → V → Bool) (t : Nat) :=
  ∃ (d : Nat) (rs : List (Row V)), 0 < d ∧ weight rs ≤ d*t ∧
    (∀ r ∈ rs, IsClique adj r) ∧ ∀ i, d ≤ coverage rs i

def Exact (adj : V → V → Bool) (t : Nat) :=
  ∃ (d : Nat) (rs : List (Row V)), 0 < d ∧ weight rs ≤ d*t ∧
    (∀ r ∈ rs, IsClique adj r) ∧ ∀ i, coverage rs i = d

variable {V : Type} [DecidableEq V]

/-- Retain as much mass on the original support as allowed by the
remaining coverage quota. Remove i from the rest of that mass. -/
def trim (i : V) : Nat → List (Row V) → List (Row V)
  | _, [] => []
  | quota,r::rs =>
    if r.member i then
      let kept := min quota r.weight
      {r with weight := kept} ::
        ⟨fun j => decide (j ≠ i) && r.member j,r.weight-kept⟩ ::
        trim i (quota-kept) rs
    else r :: trim i quota rs

theorem trimPreserves (adj : V → V → Bool) (i : V) (rs : List (Row V))
    (cl : ∀ r ∈ rs, IsClique adj r) (quota : Nat) :
    weight (trim i quota rs) = weight rs ∧
    (∀ r ∈ trim i quota rs, IsClique adj r) ∧
    coverage (trim i quota rs) i = min quota (coverage rs i) ∧
    ∀ j, j ≠ i → coverage (trim i quota rs) j = coverage rs j := by
  induction rs generalizing quota with
  | nil => simp [trim,weight,coverage,total]
  | cons r rs ih =>
    have clR := cl r (by simp)
    have clTail : ∀ s ∈ rs, IsClique adj s := fun s hs => cl s (by simp [hs])
    by_cases h : r.member i
    · let k := min quota r.weight
      obtain ⟨hw,hc,hi,hj⟩ := ih clTail (quota-k)
      have hs : IsClique adj (⟨fun j => decide (j ≠ i) && r.member j,r.weight-k⟩ : Row V) := by
        intro u v ne hu hv
        exact clR _ _ ne (Bool.and_eq_true_iff.mp hu).2 (Bool.and_eq_true_iff.mp hv).2
      simp only [trim,h,if_true]
      change weight ({r with weight := k} :: _ :: trim i (quota-k) rs) = _
        ∧ _ ∧ _ ∧ _
      refine ⟨?_,?_,?_,?_⟩
      · change k + (r.weight-k+weight (trim i (quota-k) rs)) = r.weight+weight rs
        rw [hw]; dsimp [k]; omega
      · intro s hs'
        rcases List.mem_cons.mp hs' with eq | ht
        · subst s; exact clR
        · rcases List.mem_cons.mp ht with eq | ht
          · subst s; exact hs
          · exact hc _ ht
      · simp only [coverage,total,List.map_cons,List.sum_cons,contribution,h,if_true,ne_eq,
          not_true_eq_false,decide_false,Bool.false_and,Bool.false_eq_true,if_false,Nat.zero_add]
        change k + coverage (trim i (quota-k) rs) i = min quota (r.weight + coverage rs i)
        rw [hi]; dsimp [k]; omega
      · intro j ne
        change contribution {r with weight := k} j +
          (contribution ⟨fun v => decide (v ≠ i) && r.member v,r.weight-k⟩ j +
            coverage (trim i (quota-k) rs) j) = contribution r j + coverage rs j
        rw [hj _ ne]
        cases hj' : r.member j <;> simp [contribution,hj',ne] <;> dsimp [k] <;> omega
    · obtain ⟨hw,hc,hi,hj⟩ := ih clTail quota
      simp only [trim,h,if_false]
      refine ⟨?_,?_,?_,?_⟩
      · change r.weight + weight (trim i quota rs) = r.weight + weight rs
        rw [hw]
      · intro s ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact clR
        · exact hc _ ht
      · change contribution r i + coverage (trim i quota rs) i = min quota (contribution r i + coverage rs i)
        simp [contribution,h,hi]
      · intro j ne
        change contribution r j + coverage (trim i quota rs) j = contribution r j + coverage rs j
        rw [hj _ ne]

/-- Process the vertices in order. Each trim preserves every other
coverage, so the cover equations already established survive. -/
theorem normalize (vs : List V) (allV : ∀ i, i ∈ vs) (adj : V → V → Bool) (t : Nat) :
    Cover adj t ↔ Exact adj t := by
  constructor
  · rintro ⟨d,rs,hd,hw,hcl,hcov⟩
    have repair (xs : List V) (rows : List (Row V)) (cl : ∀ r ∈ rows, IsClique adj r)
        (cov : ∀ i, d ≤ coverage rows i) :
        ∃ out : List (Row V), weight out = weight rows ∧
          (∀ r ∈ out, IsClique adj r) ∧
          (∀ i ∈ xs, coverage out i = d) ∧ ∀ i ∉ xs, coverage out i = coverage rows i := by
      induction xs generalizing rows with
      | nil => exact ⟨rows,rfl,cl,by simp,by simp⟩
      | cons i xs ih =>
        obtain ⟨ss,sw,sc,se,so⟩ := ih rows cl cov
        have h : d ≤ coverage ss i := by
          by_cases hi : i ∈ xs
          · exact Nat.le_of_eq (se i hi).symm
          · rw [so i hi]; exact cov i
        obtain ⟨tw,tc,te,to⟩ := trimPreserves adj i ss sc d
        refine ⟨trim i d ss,tw.trans sw,tc,?_,?_⟩
        · intro j hj
          by_cases e : j = i
          · subst j; simpa [Nat.min_eq_left h] using te
          · exact (to j e).trans (se j ((List.mem_cons.mp hj).resolve_left e))
        · intro j hj
          have hg : j ≠ i ∧ j ∉ xs := by simpa using hj
          exact (to j hg.1).trans (so j hg.2)
    obtain ⟨out,wo,co,eo,_⟩ := repair vs rs hcl hcov
    exact ⟨d,out,hd,wo ▸ hw,co,fun i => eo i (allV i)⟩
  · rintro ⟨d,rs,hd,hw,hc,he⟩
    exact ⟨d,rs,hd,hw,hc,fun i => Nat.le_of_eq (he i).symm⟩


/-- The diagonal of every old vertex is m+1. The distinguished new
vertex (none) has diagonal t and cross entries one. -/
def coneMatrix (m t : Nat) (adj : V → V → Bool) : Option V → Option V → Nat
  | none, none => t
  | none, some _ | some _, none => 1
  | some i, some j => if i = j then m+1 else (adj i j).toNat

/-- Cone membership with no budget on the number of positive generators. -/
def ConeMember (A : W → W → Nat) := ∃ q, Verifier.Feasible A q

theorem componentBound (xs : List α) (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hh
    · simp [total]
    · have h := ih hh
      simp [total] at *
      omega

def lowerRow (g : Generator (Option V)) : Row V :=
  ⟨fun i => g.member (some i),if g.member none then g.weight else 0⟩

/-- The cross entries recover the exact vertex cover. The new diagonal
bounds its total mass, and zeros on nonedges enforce clique supports. -/
theorem extractCover (m t : Nat) (adj : V → V → Bool)
    (h : ConeMember (coneMatrix m t adj)) : Exact adj t := by
  obtain ⟨_,d,gs,hd,_,eqn⟩ := h
  refine ⟨d,gs.map lowerRow,hd,?_,?_,?_⟩
  · have H := eqn none none
    simpa [weight,total,lowerRow,Generator.value,coneMatrix,List.map_map,Function.comp_def] using
      Nat.le_of_eq H
  · intro r hr i j ne hi hj
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    by_cases h : adj i j
    · exact h
    · have eq := eqn (some i) (some j)
      simp [coneMatrix,ne,h] at eq
      have mass := componentBound gs (fun r => r.value (some i) (some j)) g hg
      rw [eq] at mass
      have hp := g.positive
      simp [lowerRow] at hi hj
      simp [Generator.value,hi,hj] at mass
      omega
  · intro i
    have H := eqn (some i) none
    rw [show coneMatrix m t adj (some i) none = 1 from rfl,Nat.mul_one] at H
    have eq (g : Generator (Option V)) : contribution (lowerRow g) i = g.value (some i) none := by
      cases h : g.member (some i) <;> cases hn : g.member none <;>
        simp [contribution,lowerRow,Generator.value,h,hn]
    simpa [coverage,total,List.map_map,Function.comp_def,eq] using H


def rowEntry (r : Row V) (i j : V) :=
  if r.member i && r.member j then r.weight else 0

/-- Drop zero contributions and the empty support when normalizing rows
for the conic verifier. -/
theorem conicRows (A : V → V → Nat) (rs : List (Row V)) (d : Nat)
    (hd : 0 < d) (eqn : ∀ i j, total rs (fun r => rowEntry r i j) = d*A i j) :
    ConeMember A := by
  classical
  have H (xs : List (Row V)) :
      ∃ ys : List (Generator V), ∀ i j, total xs (fun r => rowEntry r i j) =
        total ys (fun g => g.value i j) := by
    induction xs with
    | nil => exact ⟨[],fun _ _ => rfl⟩
    | cons r rs ih =>
      obtain ⟨gs,he⟩ := ih
      by_cases good : 0 < r.weight ∧ ∃ x, r.member x
      · let g : Generator V := ⟨r,good.1,good.2⟩
        refine ⟨g::gs,fun i j => ?_⟩
        change rowEntry r i j + total rs _ = rowEntry r i j + total gs _
        rw [he]
      · refine ⟨gs,fun i j => ?_⟩
        have zero : rowEntry r i j = 0 := by
          unfold rowEntry
          split
          · rename_i h
            have hz : ¬0 < r.weight := fun hp => good ⟨hp,i,(Bool.and_eq_true_iff.mp h).1⟩
            omega
          · rfl
        change rowEntry r i j + total rs _ = _
        rw [zero,Nat.zero_add,he]
  obtain ⟨gs,E⟩ := H rs
  exact ⟨gs.length,d,gs,hd,Nat.le_refl _,fun i j => (E i j).symm.trans (eqn i j)⟩

end Jogo.FCC
