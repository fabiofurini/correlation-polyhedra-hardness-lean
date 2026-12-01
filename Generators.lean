import Reduction
namespace Jogo
open JogoDegree

variable {V : Type} [DecidableEq V]

/-- An arbitrary nonempty support with a positive coefficient. -/
structure Generator (V : Type) extends Row V where
  positive : 0 < weight
  nonempty : ∃ i, member i

def Generator.value (g : Generator V) (i j : V) :=
  if g.member i && g.member j then g.weight else 0

def RawCone (vs : List V) (B : Nat) (w : V → V → Nat) (q : Nat) :=
  ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧ gs.length ≤ q ∧
    ∀ i j, total gs (fun g => g.value i j) =
      if i = j then d * (B + degree vs w i) else d * w i j

private theorem updateCount (vs : List V) (nd : vs.Nodup) (s : V → Nat) (x : V) (p : Nat) :
    vs.countP (fun i => decide (0 < (if i = x then p else 0) + s i)) ≤
      vs.countP (fun i => decide (0 < s i)) + 1 := by
  induction vs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp nd
    by_cases h : y = x
    · subst y
      have eqn : ys.countP (fun i => decide (0 < (if i = x then p else 0) + s i)) =
          ys.countP (fun i => decide (0 < s i)) := by
        apply List.countP_congr
        intro i hi
        have hix : i ≠ x := fun e => hy (e ▸ hi)
        simp [hix]
      simp only [List.countP_cons, eqn]
      split <;> split <;> omega
    · have := ih hn
      simp only [List.countP_cons,h,if_false,Nat.zero_add]
      split <;> omega

private theorem splitGenerators (vs : List V) (nd : vs.Nodup) (gs : List (Generator V)) :
    ∃ (cs : List (Atom V)) (s : V → Nat),
      vs.countP (fun i => decide (0 < s i)) + cs.length ≤ gs.length ∧
      ∀ i j, total gs (fun g => g.value i j) = (if i = j then s i else 0) + mass cs i j := by
  classical
  induction gs with
  | nil => exact ⟨[], fun _ => 0, by simp, by simp [total,mass]⟩
  | cons g gs ih =>
    obtain ⟨cs,s,hsize,he⟩ := ih
    by_cases h : ∃ a b, a ≠ b ∧ g.member a ∧ g.member b
    · let c : Atom V := ⟨g.toRow,g.positive,h⟩
      refine ⟨c :: cs,s,by simp; omega,?_⟩
      intro i j
      change g.value i j + total gs _ = _ + (entry c i j + mass cs i j)
      rw [he]
      have : g.value i j = entry c i j := rfl
      omega
    · obtain ⟨x,hx⟩ := g.nonempty
      have mem (i : V) : g.member i = decide (i = x) := by
        by_cases e : i = x
        · simpa [e] using hx
        · have hn : ¬ g.member i := fun hi => h ⟨i,x,e,hi,hx⟩
          simp [e,hn]
      refine ⟨cs, fun i => (if i = x then g.weight else 0) + s i, ?_, ?_⟩
      · have := updateCount vs nd s x g.weight
        simp; omega
      · intro i j
        change g.value i j + total gs _ = _
        rw [he]
        by_cases hij : i = j
        · subst j
          simp [Generator.value,mem,Nat.add_assoc]
        · by_cases hi : i = x <;> by_cases hj : j = x <;>
            simp_all [Generator.value,mem,Nat.add_assoc]

theorem normalize {vs : List V} (nd : vs.Nodup) {B q} {w : V → V → Nat} :
    RawCone vs B w q → Cone vs B w q := by
  rintro ⟨d,gs,hd,hq,hval⟩
  obtain ⟨cs,s,hs,he⟩ := splitGenerators vs nd gs
  refine ⟨d,cs,s,hd,?_,?_,by omega⟩
  · intro i j hij
    simpa [he,hij] using hval i j
  · intro i
    simpa [he] using hval i i

private def single (x : V) (p : Nat) (hp : 0 < p) : Generator V where
  member i := decide (i = x)
  weight := p
  positive := hp
  nonempty := ⟨x,by simp⟩

private def singles (s : V → Nat) : List V → List (Generator V)
  | [] => []
  | x :: xs => if h : 0 < s x then single x (s x) h :: singles s xs else singles s xs

private theorem singlesSize (s : V → Nat) (vs : List V) :
    (singles s vs).length = vs.countP (fun i => decide (0 < s i)) := by
  induction vs with
  | nil => rfl
  | cons x xs ih => by_cases h : 0 < s x <;> simp [singles,h,List.countP_cons,ih]

private theorem singlesValue (s : V → Nat) (vs : List V) (nd : vs.Nodup) (i j : V) :
    total (singles s vs) (fun g => g.value i j) =
      if i = j ∧ i ∈ vs then s i else 0 := by
  induction vs with
  | nil => simp [singles,total]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    specialize ih hn
    by_cases hp : 0 < s x
    · simp only [singles,hp,dif_pos]
      change (single x (s x) hp).value i j + total (singles s xs) _ = _
      rw [ih]
      by_cases hi : i = x <;> by_cases hj : j = x <;>
        simp_all [single,Generator.value] <;> split <;> simp_all
    · have hz : s x = 0 := by omega
      simp only [singles,hp,dif_neg,ih]
      by_cases hi : i = x <;> simp_all <;> split <;> simp_all

private def fromAtom (a : Atom V) : Generator V where
  toRow := a.toRow
  positive := a.positive
  nonempty := by obtain ⟨i,_,_,hi,_⟩ := a.two; exact ⟨i,hi⟩

theorem realize {vs : List V} (nd : vs.Nodup) (allV : ∀ i, i ∈ vs) {B q} {w : V → V → Nat} :
    Cone vs B w q → RawCone vs B w q := by
  rintro ⟨d,cs,s,hd,off,diag,hq⟩
  refine ⟨d,singles s vs ++ cs.map fromAtom,hd,by simpa [singlesSize] using hq,?_⟩
  intro i j
  have splitSum (xs ys : List (Generator V)) :
      total (xs ++ ys) (fun g => g.value i j) =
      total xs (fun g => g.value i j) + total ys (fun g => g.value i j) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih => simp [total] at *; omega
  rw [splitSum,singlesValue s vs nd]
  have atomSum : total (cs.map fromAtom) (fun g => g.value i j) = mass cs i j := by
    simp [total,mass,List.map_map]; rfl
  rw [atomSum]
  by_cases hij : i = j
  · subst j; simpa [allV] using diag i
  · simp [hij,off i j hij]

theorem reduction (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (w : V → V → Nat) (k : Nat) :
    EWCD w k ↔ RawCone vs B w (vs.length + k) :=
  (decision_iff vs nd allV B hB w k).trans ⟨realize nd allV,normalize nd⟩

theorem rawPromise (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (es : List (Edge V)) :
    RawCone vs B (graphWeight es) (vs.length + es.length) :=
  realize nd allV (promise vs nd allV B hB es)

theorem rawOptimum (vs : List V) (nd : vs.Nodup) (allV : ∀ i, i ∈ vs)
    (B : Nat) (hB : 0 < B) (w : V → V → Nat) (k : Nat) :
    Minimum (EWCD w) k ↔ Minimum (RawCone vs B w) (vs.length + k) := by
  rw [optimum vs nd allV B hB w k]
  have eqn : Cone vs B w = RawCone vs B w := by
    funext q; exact propext ⟨realize nd allV,normalize nd⟩
  rw [eqn]

end Jogo
