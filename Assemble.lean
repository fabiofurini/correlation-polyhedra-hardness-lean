import GadgetGraph

namespace Jogo.X3C
open Jogo.Gadget

/-- Edges are indexed once globally. A private edge carries its owner's
index and its pair of local endpoints. An element edge is shared. -/
inductive EdgeId (U I : Type)
  | element : U → EdgeId U I
  | owned : I → Edge → EdgeId U I
  deriving DecidableEq

variable {U I : Type}

def edgeId (T : Triples U I) (i : I) (e : Edge) : EdgeId U I :=
  if h : e.1 < 6 ∧ e.2 < 6 then .element (T i ⟨e.1 / 2,by omega⟩)
  else .owned i e

def localEdges (m : Nat) := pairs.filter (holds m)

private theorem selectedEdges :
    (selected.flatMap localEdges).Perm (internal ++ shared) := by decide
private theorem idleEdges : (idle.flatMap localEdges).Perm internal := by decide

def mode (chosen : Bool) := if chosen then selected else idle

def rows (idx : List I) (choose : I → Bool) : List (I × Nat) :=
  idx.flatMap fun i => (mode (choose i)).map (i, ·)

def emitted (T : Triples U I) (r : I × Nat) :=
  (localEdges r.2).map (edgeId T r.1)

def privateEdges (idx : List I) : List (EdgeId U I) :=
  idx.flatMap fun i => internal.map (EdgeId.owned i)

def triple (T : Triples U I) (i : I) := [T i 0,T i 1,T i 2]

private theorem mapInternal (T : Triples U I) (i : I) :
    internal.map (edgeId T i) = internal.map (EdgeId.owned i) := rfl
private theorem mapShared (T : Triples U I) (i : I) :
    shared.map (edgeId T i) = (triple T i).map EdgeId.element := rfl

private theorem block (T : Triples U I) (i : I) (b : Bool) :
    (((mode b).map (i, ·)).flatMap (emitted T)).Perm
      (internal.map (EdgeId.owned i) ++ (if b then (triple T i).map EdgeId.element else [])) := by
  have eqn (xs : List Nat) : ((xs.map (i, ·)).flatMap (emitted T)) =
      (xs.flatMap localEdges).map (edgeId T i) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih,emitted]
  rw [eqn]
  cases b
  · simpa [mode,mapInternal] using idleEdges.map (edgeId T i)
  · simpa [mode,mapInternal,mapShared] using selectedEdges.map (edgeId T i)

private theorem assemble (T : Triples U I) (idx : List I) (choose : I → Bool) :
    ((rows idx choose).flatMap (emitted T)).Perm
      (privateEdges idx ++ (((idx.filter choose).flatMap (triple T)).map EdgeId.element)) := by
  induction idx with
  | nil => exact List.Perm.nil
  | cons i idx ih =>
    rw [rows,List.flatMap_cons,List.flatMap_append]
    have p := (block T i (choose i)).append ih
    cases h : choose i
    · simpa [h,privateEdges,List.filter_cons,List.append_assoc] using p
    · have perm (a b c d : List (EdgeId U I)) :
          ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
        simpa [List.append_assoc] using ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a
      rw [h] at p
      apply p.trans
      simpa [h,privateEdges,List.filter_cons,List.append_assoc] using (perm (internal.map (EdgeId.owned i)) ((triple T i).map EdgeId.element)
          (privateEdges idx) (((idx.filter choose).flatMap (triple T)).map EdgeId.element))

theorem rowCount (idx : List I) (choose : I → Bool) :
    (rows idx choose).length = 6 * idx.length + (idx.filter choose).length := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    change (((mode (choose i)).map (i, ·)) ++ rows idx choose).length = _
    cases h : choose i <;> simp [h,mode,ih,selected,idle,List.filter_cons] <;> omega

/-- The selected triples partition the universe as a multiset. The rows
therefore partition the entire global edge list, including multiplicities. -/
theorem exactCoverEdges (T : Triples U I) (idx : List I) (choose : I → Bool) (u : List U)
    (exactCover : ((idx.filter choose).flatMap (triple T)).Perm u) :
    ((rows idx choose).flatMap (emitted T)).Perm
      (privateEdges idx ++ u.map EdgeId.element) :=
  (assemble T idx choose).trans ((exactCover.map EdgeId.element).append_left _)

end Jogo.X3C
