import InverseEdges
namespace Jogo.X3C
open Jogo.Gadget
variable {U I : Type} [DecidableEq U] [DecidableEq I]

theorem adjacentOfWeight (T : Triples U I) (idx : List I) (u : List U) {x y}
    (h : 0 < weight T idx u x y) : Adj T x y := by
  obtain ⟨k,hk,hp⟩ := List.countP_pos_iff.mp h
  change k ∈ allEdges idx u at hk
  cases k with
  | element a =>
    simp [pairMatches,endpoints] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨a,false,rfl,rfl⟩
    · exact Or.inl ⟨a,true,rfl,rfl⟩
  | owned i e =>
    obtain ⟨_,he⟩ := (ownedMem ..).mp hk
    obtain ⟨h1,_,h9⟩ := internalShape e he
    have hfirst : e.1 < 9 := by omega
    refine Or.inr ⟨i,coord e.1,coord e.2,by simpa [coord,Nat.mod_eq_of_lt hfirst,Nat.mod_eq_of_lt h9] using he,?_⟩
    simpa [pairMatches,endpoints] using hp

private theorem slot (T : Triples U I) (i j : I) (a b : Fin 9) (ha : 6 ≤ a.val)
    (h : embed T i a = embed T j b) : i = j := by
  unfold embed at h; rw [dif_neg (Nat.not_lt_of_ge ha)] at h
  split at h <;> simp_all

private theorem publicPair (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (a b : Fin 9) (lt : a.val < b.val) (e : U) (s : Bool)
    (ha : embed T i a = .pub e s) (hb : embed T i b = .pub e (!s)) :
    (a.val,b.val) ∈ shared := by
  unfold embed at ha hb
  split at ha <;> split at hb <;> try contradiction
  simp only [Vertex.pub.injEq] at ha hb
  have eqn := congrArg Fin.val (inj i _ _ (ha.1.trans hb.1.symm))
  dsimp at eqn
  simp [shared]; omega

theorem induced (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (a b : Fin 9) (lt : a.val < b.val) (edge : Adj T (embed T i a) (embed T i b)) :
    (a.val,b.val) ∈ internal ++ shared := by
  rcases edge with ⟨e,s,ha,hb⟩ | ⟨j,f,g,hfg,hor⟩
  · exact List.mem_append_right _ (publicPair T inj i a b lt e s ha hb)
  · obtain ⟨fl,pg,_⟩ := internalShape _ hfg
    change f.val < g.val at fl
    change 6 ≤ g.val at pg
    apply List.mem_append_left
    rcases hor with ⟨hf,hg⟩ | ⟨hf,hg⟩
    · obtain rfl := slot T j i g b pg hg
      obtain rfl := embedInjective T inj _ hf
      obtain rfl := embedInjective T inj _ hg
      exact hfg
    · obtain rfl := slot T j i g a pg hg
      obtain rfl := embedInjective T inj _ hf
      obtain rfl := embedInjective T inj _ hg
      omega

/-- Pack a Boolean vector, least significant bit first. -/
private def pack : List Bool → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 * pack xs
private theorem smallPack (xs : List Bool) : pack xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp [pack,Nat.pow_succ] <;> omega
private theorem bitPack (xs : List Bool) (k : Nat) (hk : k < xs.length) :
    (pack xs).testBit k = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => cases x <;> simp [pack,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]
    | succ k =>
      rw [show pack (x::xs) = x.toNat + 2 * pack xs from rfl,Nat.testBit_succ]
      have h : (x.toNat + 2 * pack xs) / 2 = pack xs := by cases x <;> simp <;> omega
      rw [h]; exact ih _ (by simpa using hk)

def projection (T : Triples U I) (i : I) (A : Atom (Vertex U I)) :=
  pack ((List.finRange 9).map (fun v => A.member (embed T i v)))

theorem projectedBit (T : Triples U I) (i : I) (A : Atom (Vertex U I)) (v : Fin 9) :
    (projection T i A).testBit v.val = A.member (embed T i v) := by
  unfold projection
  rw [bitPack _ _ (by simp)]
  simp

def projectedRow (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (A : Atom (Vertex U I))
    (cl : ∀ x y, x ≠ y → A.member x → A.member y → Adj T x y) : Weighted where
  bits := projection T i A
  p := A.weight
  positive := A.positive
  small := by simpa [projection] using smallPack ((List.finRange 9).map (fun v => A.member (embed T i v)))
  complete := by
    apply List.all_eq_true.mpr
    intro e he
    simp [pairs,List.mem_flatMap] at he
    obtain ⟨j,hj,k,⟨hk,jk⟩,eqn⟩ := he
    subst e
    let a : Fin 9 := ⟨j,hj⟩
    let b : Fin 9 := ⟨k,hk⟩
    by_cases h : holds (projection T i A) (j,k)
    · have hh : A.member (embed T i a) ∧ A.member (embed T i b) := by
        simpa [holds,← projectedBit T i A a,← projectedBit T i A b,a,b] using h
      have ne : embed T i a ≠ embed T i b := fun eqn => by
        have := congrArg Fin.val (embedInjective T inj i eqn); simp [a,b] at this; omega
      simpa [h,a,b] using induced T inj i a b jk (cl _ _ ne hh.1 hh.2)
    · simp [h]
end Jogo.X3C
