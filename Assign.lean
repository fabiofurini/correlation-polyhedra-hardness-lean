import Projection
namespace Jogo.X3C
open Jogo.Gadget
variable {U I : Type} [DecidableEq U] [DecidableEq I]

inductive Assigned (U I : Type)
  | own : I → Weighted → Assigned U I
  | outer : U → Assigned U I

def localRow (i : I) : Assigned U I → Option Weighted
  | .own j r => if j = i then some r else none
  | .outer _ => none

def outside : Assigned U I → Option U
  | .own _ _ => none
  | .outer u => some u

def paid (T : Triples U I) (x : U) : Assigned U I → Prop
  | .outer y => x = y
  | .own i r => x ∈ triple T i ∧ internal.any (holds r.bits) ∧ shared.any (holds r.bits)

def charge (i : I) (e : Gadget.Edge) (r : Assigned U I) :=
  match localRow i r with
  | none => 0
  | some s => if holds s.bits e then s.p else 0

def Represents (T : Triples U I) (A : Atom (Vertex U I)) (r : Assigned U I) :=
  (∀ i e, e ∈ internal →
    entry A (embed T i (coord e.1)) (embed T i (coord e.2)) = charge i e r) ∧
  (∀ x, A.member (.pub x false) → A.member (.pub x true) → paid T x r)

private theorem privateEnd (T : Triples U I) (i : I) (e : Gadget.Edge) (he : e ∈ internal) :
    ∃ k, embed T i (coord e.2) = .priv i k := by
  obtain ⟨_,h6,h9⟩ := internalShape e he
  simp [embed,coord,Nat.mod_eq_of_lt h9,Nat.not_lt_of_ge h6]

private theorem isOwner (T : Triples U I) (i j : I) (k : Fin 3) (v : Fin 9)
    (h : embed T i v = .priv j k) : i = j := by
  unfold embed at h; split at h <;> simp_all

private theorem slotOfPublic (T : Triples U I) (i : I) (x : U) (s : Bool) (v : Fin 9)
    (h : embed T i v = .pub x s) : ∃ t : Fin 3, T i t = x ∧ v.val = 2*t.val+s.toNat := by
  unfold embed at h
  split at h <;> try contradiction
  obtain ⟨h1,h2⟩ := Vertex.pub.inj h
  refine ⟨_,h1,?_⟩
  dsimp; cases s <;> simp_all <;> omega

private theorem activeShared (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (i : I) (A : Atom (Vertex U I)) (x : U)
    (locality : ∀ z, A.member z → ∃ v, embed T i v = z)
    (h0 : A.member (.pub x false)) (h1 : A.member (.pub x true)) :
    x ∈ triple T i ∧ shared.any (holds (projection T i A)) := by
  obtain ⟨v,hv⟩ := locality _ h0
  obtain ⟨w,hw⟩ := locality _ h1
  obtain ⟨t,ht,vt⟩ := slotOfPublic T i x false v hv
  obtain ⟨s,hs,ws⟩ := slotOfPublic T i x true w hw
  obtain rfl := inj i t s (ht.trans hs.symm)
  have both : holds (projection T i A) (v.val,w.val) := by
    simp [holds,projectedBit,hv,hw,h0,h1]
  have tr : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  constructor
  · rcases tr t with rfl|rfl|rfl <;> simp [triple,ht]
  · apply List.any_eq_true.mpr
    refine ⟨_,?_,both⟩
    rw [vt,ws]
    rcases tr t with rfl|rfl|rfl <;> decide

theorem assign (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (A : Atom (Vertex U I)) (cl : ∀ x y, x ≠ y → A.member x → A.member y → Adj T x y) :
    ∃ r : Assigned U I, Represents T A r := by
  classical
  by_cases priv : ∃ i k, A.member (.priv i k)
  · obtain ⟨i,k,hk⟩ := priv
    have loc := privateCliqueLocal T i k (fun z => A.member z) hk (fun x y hx hy ne => cl x y ne hx hy)
    let row := projectedRow T inj i A cl
    refine ⟨.own i row,?_,?_⟩
    · intro j e he
      obtain ⟨l,hl⟩ := privateEnd T j e he
      by_cases eqn : i = j
      · subst j
        obtain ⟨fl,_,h9⟩ := internalShape e he
        have hfirst : e.1 < 9 := by omega
        have H (a : Nat) (h : a < 9) :
            (projection T i A).testBit a = A.member (embed T i (coord a)) := by
          simpa [coord,Nat.mod_eq_of_lt h] using projectedBit T i A (coord a)
        simp [charge,localRow,row,projectedRow,entry,holds,H _ hfirst,H _ h9]
      · have no : ¬ A.member (.priv j l) := by
          intro h
          obtain ⟨v,hv⟩ := loc _ h
          exact eqn (isOwner T i j l v hv)
        simp [entry,hl,no,charge,localRow,eqn]
    · intro x h0 h1
      obtain ⟨xt,sharedHit⟩ := activeShared T inj i A x loc h0 h1
      refine ⟨xt,?_,sharedHit⟩
      -- A public vertex and the private witness are distinct and adjacent.
      obtain ⟨v,hv⟩ := loc _ h0
      let w : Fin 9 := ⟨6+k.val,by omega⟩
      have hw : embed T i w = .priv i k := by
        have hn : ¬6+k.val < 6 := by omega
        simp [embed,w,hn,Fin.ext_iff]; omega
      obtain ⟨s,_,vs⟩ := slotOfPublic T i x false v hv
      have lt : v.val < w.val := by dsimp [w]; simp at vs; omega
      have adj := cl (.pub x false) (.priv i k) (by simp) h0 hk
      have hh := induced T inj i v w lt (hv ▸ hw ▸ adj)
      have bound : ∀ e ∈ shared, e.2 < 6 := by decide
      have mem : (v.val,w.val) ∈ internal := by
        rcases List.mem_append.mp hh with h|h
        · exact h
        · have := bound _ h; dsimp [w] at this; omega
      exact List.any_eq_true.mpr ⟨_,mem,by simp [row,projectedRow,holds,projectedBit,hv,hw,h0,hk]⟩
  · obtain ⟨x,hx⟩ := outsideClique T (fun z => A.member z)
      (by grind) A.two (fun x y hx hy ne => cl _ _ ne hx hy)
    refine ⟨.outer x,?_,?_⟩
    · intro i e he
      obtain ⟨k,hk⟩ := privateEnd T i e he
      have hn : ¬ A.member (.priv i k) := fun h => priv ⟨i,k,h⟩
      simp [entry,hk,hn,charge,localRow]
    · intro y h _
      simpa [paid] using (hx _).mp h
end Jogo.X3C
