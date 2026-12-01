import Assemble
import Generators
namespace Jogo.X3C
open Jogo.Gadget
variable {U I : Type}

def coord (n : Nat) : Fin 9 := ⟨n % 9,Nat.mod_lt _ (by decide)⟩

def endpoints (T : Triples U I) : EdgeId U I → Vertex U I × Vertex U I
  | .element u => (.pub u false,.pub u true)
  | .owned i e => (embed T i (coord e.1),embed T i (coord e.2))

private theorem localDecode (T : Triples U I) (i : I) (e : Gadget.Edge)
    (h : e ∈ internal ++ shared) :
    endpoints T (edgeId T i e) = (embed T i (coord e.1),embed T i (coord e.2)) := by
  simp only [internal,shared,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

private theorem modeFacts : ∀ b : Bool, ∀ m ∈ mode b,
    (∀ e ∈ localEdges m, e ∈ internal ++ shared) ∧
    (∃ a ∈ List.finRange 9, ∃ b ∈ List.finRange 9, a ≠ b ∧ m.testBit a ∧ m.testBit b) ∧
    ∀ a b : Fin 9, a ≠ b →
    (localEdges m).countP (fun e => decide ((coord e.1 = a ∧ coord e.2 = b) ∨
      (coord e.1 = b ∧ coord e.2 = a))) = (m.testBit a && m.testBit b).toNat := by
  intro b; cases b <;> decide

private def supported (T : Triples U I) (i : I) (m : Nat) (x : Vertex U I) : Prop :=
  ∃ a : Fin 9, embed T i a = x ∧ m.testBit a

private noncomputable def atom (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (b : Bool) (m : Nat) (hm : m ∈ mode b) : Atom (Vertex U I) := by
  classical
  refine ⟨⟨fun x => decide (supported T i m x),1⟩,Nat.zero_lt_succ _,?_⟩
  obtain ⟨a,_,c,_,ne,ha,hc⟩ := (modeFacts b m hm).2.1
  exact ⟨_,_,fun h => ne (embedInjective T inj i h),decide_eq_true ⟨a,rfl,ha⟩,
    decide_eq_true ⟨c,rfl,hc⟩⟩

def pairMatches [DecidableEq U] [DecidableEq I] (x y : Vertex U I) (p : Vertex U I × Vertex U I) :=
  decide ((p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x))

variable [DecidableEq U] [DecidableEq I]
private theorem rowEquation (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (b : Bool) (m : Nat) (hm : m ∈ mode b) (x y : Vertex U I) (xy : x ≠ y) :
    entry (atom T inj i b m hm) x y =
      (emitted T (i,m)).countP (fun e => pairMatches x y (endpoints T e)) := by
  classical
  let pred := fun e : Gadget.Edge => pairMatches x y (embed T i (coord e.1),embed T i (coord e.2))
  have eqn : (emitted T (i,m)).countP (fun e => pairMatches x y (endpoints T e)) =
      (localEdges m).countP pred := by
    unfold emitted
    rw [List.countP_map]
    apply List.countP_congr
    intro e he
    simp [Function.comp_def,pred,localDecode T i e ((modeFacts b m hm).1 e he)]
  rw [eqn]
  have atVertex (a : Fin 9) : supported T i m (embed T i a) ↔ m.testBit a := by
    constructor
    · rintro ⟨v,h,hv⟩; exact embedInjective T inj i h ▸ hv
    · intro h; exact ⟨a,rfl,h⟩
  by_cases hx : ∃ a, embed T i a = x <;> by_cases hy : ∃ a, embed T i a = y
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨c,rfl⟩ := hy
    have ne : a ≠ c := fun h => xy (h ▸ rfl)
    have iffEq (v w : Fin 9) : embed T i v = embed T i w ↔ v = w :=
      ⟨embedInjective T inj i,congrArg _⟩
    have H := (modeFacts b m hm).2.2 a c ne
    simp only [pred,pairMatches,iffEq] at *
    rw [H]
    cases ha : m.testBit a <;> cases hc : m.testBit c <;> simp [entry,atom,atVertex,ha,hc]
  all_goals
    have zero : (localEdges m).countP pred = 0 := by
      apply List.countP_eq_zero.mpr
      intro e _
      simp only [pred,pairMatches,decide_eq_true_eq]
      grind
    rw [zero]; simp [entry,atom,supported] at *; grind

def weight (T : Triples U I) (idx : List I) (u : List U) (x y : Vertex U I) :=
  (privateEdges idx ++ u.map EdgeId.element).countP (fun e => pairMatches x y (endpoints T e))

omit [DecidableEq U] [DecidableEq I] in
private theorem sumEdges (ts : List (I × Nat)) (T : Triples U I) (p : EdgeId U I → Bool) :
    JogoDegree.total ts (fun r => (emitted T r).countP p) =
      (ts.flatMap (emitted T)).countP p := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [JogoDegree.total,List.countP_append] at *; exact ih

theorem exactCoverToEWCD (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (choose : I → Bool) (nu : Nat)
    (exactCover : ((idx.filter choose).flatMap (triple T)).Perm u)
    (card : (idx.filter choose).length = nu) :
    EWCD (weight T idx u) (6 * idx.length + nu) := by
  classical
  let ts := rows idx choose
  have good (r : I × Nat) (hr : r ∈ ts) : r.2 ∈ mode (choose r.1) := by
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨m,h,e⟩ := List.mem_map.mp hm
    simpa [← e] using h
  let lift := fun r : {r // r ∈ ts} => atom T inj r.val.1 (choose r.val.1) r.val.2 (good _ r.property)
  let cs := ts.attach.map lift
  have off : Off (weight T idx u) 1 cs := by
    intro x y h
    simp only [Nat.one_mul]
    have eqn (r : {r // r ∈ ts}) := rowEquation T inj r.val.1 (choose r.val.1) r.val.2
      (good _ r.property) x y h
    change JogoDegree.total (ts.attach.map lift) _ = _
    simp only [JogoDegree.total,List.map_map,Function.comp_def,lift,eqn,List.map_subtype,List.unattach_attach]
    change JogoDegree.total ts _ = _
    rw [sumEdges]
    exact (exactCoverEdges T idx choose u exactCover).countP_eq _
  exact ⟨1,cs,by decide,off,extractCliques off,by simp [cs,ts,rowCount,card]⟩

/-- End-to-end forward implication starting only with the size of the
universe and the assertion that the chosen triples partition it. -/
theorem exactCoverToCone (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (choose : I → Bool) (nu : Nat)
    (size : u.length = 3 * nu)
    (exactCover : ((idx.filter choose).flatMap (triple T)).Perm u)
    (vs : List (Vertex U I)) (nd : vs.Nodup) (allV : ∀ v, v ∈ vs) :
    RawCone vs 1 (weight T idx u) (vs.length + (6 * idx.length + nu)) := by
  have lengthTriples (is : List I) : (is.flatMap (triple T)).length = 3 * is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [triple] at *; omega
  have n := exactCover.length_eq
  rw [lengthTriples,size] at n
  exact (reduction vs nd allV 1 (by decide) _ _).mp
    (exactCoverToEWCD T inj idx u choose nu exactCover (by omega))
end Jogo.X3C
