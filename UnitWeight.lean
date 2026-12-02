import BinaryPolytope

/-! Theorem 2.4 (EWCD is NP-hard on K4-free graphs with unit edge weights),
the remark after Theorem 2.5, and the numerical bounds of the
strong NP-completeness paragraph for Problems 2 and 5.

The graph of the X3C reduction is the support of `weight T idx u`.
Its adjacency relation is `Adj T`. -/

namespace Jogo.X3C
open Jogo.Gadget JogoDegree

/-! ### The nine-vertex gadget has no K4 -/

/-- Adjacency in the nine-vertex gadget: its twelve private edges and
its three shared element edges. -/
def gadgetAdj (a b : Fin 9) : Bool :=
  (internal ++ shared).contains (a.val,b.val) || (internal ++ shared).contains (b.val,a.val)

theorem gadgetCheck : ((List.finRange 9).all fun a => (List.finRange 9).all fun b =>
    !gadgetAdj a b || (List.finRange 9).all fun c => !(gadgetAdj a c && gadgetAdj b c) ||
      (List.finRange 9).all fun d => !(gadgetAdj a d && gadgetAdj b d && gadgetAdj c d)) = true := by
  decide

theorem gadgetK4Free (a b c d : Fin 9) (hab : gadgetAdj a b = true) (hac : gadgetAdj a c = true)
    (had : gadgetAdj a d = true) (hbc : gadgetAdj b c = true) (hbd : gadgetAdj b d = true)
    (hcd : gadgetAdj c d = true) : False := by
  have H := List.all_eq_true.mp gadgetCheck a (Jogo.Binary.finMem a)
  have H := List.all_eq_true.mp H b (Jogo.Binary.finMem b)
  simp only [hab,Bool.not_true,Bool.false_or] at H
  have H := List.all_eq_true.mp H c (Jogo.Binary.finMem c)
  simp only [hac,hbc,Bool.and_self,Bool.not_true,Bool.false_or] at H
  have H := List.all_eq_true.mp H d (Jogo.Binary.finMem d)
  simp [had,hbd,hcd] at H

variable {U I : Type} [DecidableEq U] [DecidableEq I]

theorem gadgetAdjOf (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b) (i : I)
    (a b : Fin 9) (ne : a ≠ b) (h1 : Adj T (embed T i a) (embed T i b))
    (h2 : Adj T (embed T i b) (embed T i a)) : gadgetAdj a b = true := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | gt
  · have := induced T inj i a b lt h1
    simp [gadgetAdj,List.contains_iff_mem,this]
  · have := induced T inj i b a gt h2
    simp [gadgetAdj,List.contains_iff_mem,this]

/-- The glued graph of the X3C reduction is K4-free: no four distinct
vertices are pairwise adjacent. A clique with a private vertex lies in one
gadget, and a clique of public vertices is at most one element edge. -/
theorem k4Free (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (v : Fin 4 → Vertex U I) (distinct : ∀ a b, v a = v b → a = b)
    (adj : ∀ a b, a ≠ b → Adj T (v a) (v b)) : False := by
  by_cases hp : ∃ k i t, v k = .priv i t
  · obtain ⟨k0,i,t,hk⟩ := hp
    have loc (k : Fin 4) : ∃ a, embed T i a = v k :=
      privateCliqueLocal T i t (fun x => ∃ k, v k = x) ⟨k0,hk⟩
        (by rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩ ne; exact adj a b (fun h => ne (h ▸ rfl))) (v k) ⟨k,rfl⟩
    let f := fun k => Classical.choose (loc k)
    have hf (k : Fin 4) : embed T i (f k) = v k := Classical.choose_spec (loc k)
    have G (a b : Fin 4) (ne : a ≠ b) : gadgetAdj (f a) (f b) = true := by
      apply gadgetAdjOf T inj i
      · intro h; exact ne (distinct a b (by rw [← hf a,← hf b,h]))
      · rw [hf,hf]; exact adj a b ne
      · rw [hf,hf]; exact adj b a (Ne.symm ne)
    exact gadgetK4Free _ _ _ _ (G 0 1 (by decide)) (G 0 2 (by decide)) (G 0 3 (by decide))
      (G 1 2 (by decide)) (G 1 3 (by decide)) (G 2 3 (by decide))
  · have pub (k : Fin 4) : ∃ x s, v k = .pub x s := by
      cases h : v k with
      | pub x s => exact ⟨x,s,rfl⟩
      | priv i t => exact absurd ⟨k,i,t,h⟩ hp
    obtain ⟨x0,s0,h0⟩ := pub 0
    obtain ⟨x1,s1,h1⟩ := pub 1
    obtain ⟨x2,s2,h2⟩ := pub 2
    have a01 := adj 0 1 (by decide)
    have a02 := adj 0 2 (by decide)
    have a12 := adj 1 2 (by decide)
    rw [h0,h1] at a01
    rw [h0,h2] at a02
    rw [h1,h2] at a12
    obtain ⟨_,e1⟩ := publicNeighbor T _ _ _ _ a01
    obtain ⟨_,e2⟩ := publicNeighbor T _ _ _ _ a02
    obtain ⟨_,e3⟩ := publicNeighbor T _ _ _ _ a12
    subst e1 e2
    cases s0 <;> simp at e3

/-! ### Unit edge weights -/

theorem weightSymm (T : Triples U I) (idx : List I) (u : List U) (x y : Vertex U I) :
    weight T idx u x y = weight T idx u y x := by
  unfold weight
  congr 1
  funext p
  exact Bool.eq_iff_iff.mpr (by simp only [pairMatches,decide_eq_true_eq]; exact or_comm)

theorem weightLeOne (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (ni : idx.Nodup) (u : List U) (nd : u.Nodup) (x y : Vertex U I) :
    weight T idx u x y ≤ 1 := by
  by_cases h : 0 < weight T idx u x y
  · obtain ⟨k,hk,hp⟩ := List.countP_pos_iff.mp h
    have hw := unitEdge T inj idx u ni nd k hk
    simp only [pairMatches,decide_eq_true_eq] at hp
    rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · subst h1 h2; omega
    · subst h1 h2; rw [weightSymm]; omega
  · omega

theorem weightOfAdj (T : Triples U I) (idx : List I) (allI : ∀ i, i ∈ idx)
    (u : List U) (allU : ∀ x, x ∈ u) {x y : Vertex U I} (h : Adj T x y) :
    0 < weight T idx u x y := by
  apply List.countP_pos_iff.mpr
  rcases h with ⟨v,s,rfl,rfl⟩ | ⟨i,a,b,hab,hor⟩
  · refine ⟨.element v,List.mem_append_right _ (List.mem_map.mpr ⟨v,allU v,rfl⟩),?_⟩
    cases s <;> simp [pairMatches,endpoints]
  · refine ⟨.owned i (a.val,b.val),(ownedMem idx u i _).mpr ⟨allI i,hab⟩,?_⟩
    have ca : coord a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have cb : coord b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    simp only [pairMatches,endpoints,ca,cb,decide_eq_true_eq]
    exact hor

/-- Theorem 2.4, unit weights: the weight of the reduction is one on the
edges of the glued graph and zero on its nonedges. -/
theorem unitWeight (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (allI : ∀ i, i ∈ idx) (ni : idx.Nodup)
    (u : List U) (allU : ∀ x, x ∈ u) (nd : u.Nodup) (x y : Vertex U I) :
    (weight T idx u x y = 1 ↔ Adj T x y) ∧ (weight T idx u x y = 0 ↔ ¬ Adj T x y) := by
  have le := weightLeOne T inj idx ni u nd x y
  have pos := weightOfAdj T idx allI u allU (x := x) (y := y)
  have adj := adjacentOfWeight T idx u (x := x) (y := y)
  constructor
  · exact ⟨fun h => adj (by omega),fun h => by have := pos h; omega⟩
  · exact ⟨fun h a => by have := pos a; omega,fun h => by
      by_cases p : 0 < weight T idx u x y
      · exact absurd (adj p) h
      · omega⟩

/-- Theorem 2.4, K4-freeness, stated on the weight: no four distinct
vertices have pairwise positive weight. -/
theorem weightK4Free (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (v : Fin 4 → Vertex U I) (distinct : ∀ a b, v a = v b → a = b)
    (pos : ∀ a b, a ≠ b → 0 < weight T idx u (v a) (v b)) : False :=
  k4Free T inj v distinct (fun a b ne => adjacentOfWeight T idx u (pos a b ne))

/-- Theorem 2.4. For every X3C instance, exact cover is equivalent to the
EWCD instance (weight, 6|I|+nu), whose weights are all one on the edges
of a K4-free graph. -/
theorem thm24 (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (allI : ∀ i, i ∈ idx) (ni : idx.Nodup)
    (u : List U) (allU : ∀ x, x ∈ u) (nd : u.Nodup) (nu : Nat) (size : u.length = 3 * nu) :
    ((∃ choose : I → Bool, ((idx.filter choose).flatMap (triple T)).Perm u) ↔
        EWCD (weight T idx u) (6 * idx.length + nu)) ∧
      (∀ x y, (weight T idx u x y = 1 ↔ Adj T x y) ∧ (weight T idx u x y = 0 ↔ ¬ Adj T x y)) ∧
      (∀ v : Fin 4 → Vertex U I, (∀ a b, v a = v b → a = b) →
        ¬ ∀ a b, a ≠ b → Adj T (v a) (v b)) := by
  refine ⟨⟨?_,ewcdToExactCover T inj idx allI ni u nu nd size⟩,
    unitWeight T inj idx allI ni u allU nd,fun v d a => k4Free T inj v d a⟩
  rintro ⟨choose,p⟩
  have lengthTriples (is : List I) : (is.flatMap (triple T)).length = 3 * is.length := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [triple] at *; omega
  have n := p.length_eq
  rw [lengthTriples,size] at n
  exact exactCoverToEWCD T inj idx u choose nu p (by omega)

/-! ### The matrix of Theorem 2.5 on these instances (remark after Thm 2.5) -/

/-- The matrix of Theorem 2.5 with denominator B = 1: off-diagonal entries
w, diagonal entries 1 + weighted degree. -/
def coneTarget {V : Type} [DecidableEq V] (vs : List V) (w : V → V → Nat) (x y : V) : Nat :=
  if x = y then 1 + degree vs w x else w x y

theorem rawConeIff {V : Type} [DecidableEq V] (vs : List V) (w : V → V → Nat) (q : Nat) :
    RawCone vs 1 w q ↔ Verifier.Feasible (coneTarget vs w) q := by
  unfold RawCone Verifier.Feasible coneTarget
  constructor <;> rintro ⟨d,gs,hd,hq,h⟩ <;> refine ⟨d,gs,hd,hq,fun x y => ?_⟩ <;>
    rw [h] <;> split <;> rfl

private theorem totalLe {α : Type} (xs : List α) (f : α → Nat) (h : ∀ x, f x ≤ 1) :
    total xs f ≤ xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => have := h x; simp [total] at *; omega

theorem degreeLt {V : Type} [DecidableEq V] (vs : List V) (nd : vs.Nodup)
    (w : V → V → Nat) (i : V) (bound : ∀ j, w i j ≤ 1) (hi : i ∈ vs) :
    degree vs w i < vs.length := by
  unfold degree
  induction vs with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp nd
    by_cases h : i = j
    · subst h
      have := totalLe js (fun k => if i = k then 0 else w i k)
        (fun k => by by_cases e : i = k <;> simp [e,bound k])
      simp [total] at *; omega
    · have := ih hn ((List.mem_cons.mp hi).resolve_left h)
      have := bound j
      simp [total,h] at *; omega

/-- Remark after Theorem 2.5: on the X3C instances, off-diagonal entries are
in {0,1} and equal one exactly on edges, diagonal entries lie in [1,n], and the
support graph of the matrix has clique number at most three. -/
theorem coneTargetBounds (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (allI : ∀ i, i ∈ idx) (ni : idx.Nodup)
    (u : List U) (allU : ∀ x, x ∈ u) (nd : u.Nodup)
    (vs : List (Vertex U I)) (nv : vs.Nodup) (allV : ∀ v, v ∈ vs) :
    let A := coneTarget vs (weight T idx u)
    (∀ x y, x ≠ y → (A x y = 0 ∨ A x y = 1) ∧ (A x y = 1 ↔ Adj T x y)) ∧
      (∀ x, 1 ≤ A x x ∧ A x x ≤ vs.length) ∧
      (∀ v : Fin 4 → Vertex U I, (∀ a b, v a = v b → a = b) →
        ¬ ∀ a b, a ≠ b → A (v a) (v b) ≠ 0) := by
  dsimp only
  refine ⟨fun x y ne => ?_,fun x => ?_,fun v d pos => ?_⟩
  · have := weightLeOne T inj idx ni u nd x y
    simp only [coneTarget,ne,if_false]
    exact ⟨by omega,(unitWeight T inj idx allI ni u allU nd x y).1⟩
  · have := degreeLt vs nv (weight T idx u) x (weightLeOne T inj idx ni u nd x) (allV x)
    simp only [coneTarget,if_true]
    omega
  · refine weightK4Free T inj idx u v d (fun a b ne => ?_)
    have h := pos a b ne
    have ne' : v a ≠ v b := fun e => ne (d a b e)
    simp only [coneTarget,ne',if_false] at h
    omega

end Jogo.X3C

/-! ### Problems 2 and 5 on the serialized X3C family -/

namespace Jogo.Serialized
open Jogo.X3C Jogo.Binary JogoDegree

private theorem nodupRange (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.finRange_succ,List.Nodup,List.pairwise_map,Fin.succ_inj,ih]
    exact ⟨fun a h => (Fin.succ_ne_zero a h.symm).elim, ih⟩

private theorem nodupIndex {α : Type} (xs : List α) (nd : xs.Nodup)
    (i j : Nat) (hi : i < xs.length) (hj : j < xs.length) (eq : xs[i] = xs[j]) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    cases i <;> cases j
    · rfl
    · simp at eq
      exact False.elim (nx (eq.symm ▸ List.getElem_mem (by simpa using hj)))
    · simp at eq
      exact False.elim (nx (eq ▸ List.getElem_mem (by simpa using hi)))
    · exact congrArg Nat.succ (ih nt _ _ (by simpa using hi) (by simpa using hj) (by simpa using eq))

/-- The Theorem 2.5 matrix indexed by the vertices of the instance. -/
abbrev vertexMatrix (X : Instance) := coneTarget (vertices X) (entryWeight X)

theorem vertexMatrixBounds (X : Instance) :
    let A := vertexMatrix X
    (∀ x y, x ≠ y → (A x y = 0 ∨ A x y = 1) ∧ (A x y = 1 ↔ Adj X.triples x y)) ∧
      (∀ x, 1 ≤ A x x ∧ A x x ≤ vertexCount X) ∧
      (∀ v : Fin 4 → Vert X, (∀ a b, v a = v b → a = b) →
        ¬ ∀ a b, a ≠ b → A (v a) (v b) ≠ 0) := by
  have H := coneTargetBounds X.triples X.distinct (List.finRange X.m) finMem (nodupRange _)
    (List.finRange (3*X.nu)) finMem (nodupRange _) (vertices X) (distinctVertices X) (allVertices X)
  rw [verticesLength] at H
  exact H

/-- The dense output entry (i,j) is the Theorem 2.5 matrix at the i-th and
j-th listed vertices (a public restatement of the decoding used in
`decodedFeasibility`). -/
theorem denseEntry (X : Instance) (i j : Fin (build X).dimension) :
    val ((build X).binaryEntry i j) =
      vertexMatrix X ((vertices X)[i.val]'(by rw [verticesLength]; exact i.isLt))
        ((vertices X)[j.val]'(by rw [verticesLength]; exact j.isLt)) := by
  have H := (buildSpec X).1
  let a : Fin (vertices X).length := ⟨i.val,by rw [verticesLength]; exact i.isLt⟩
  let b : Fin (vertices X).length := ⟨j.val,by rw [verticesLength]; exact j.isLt⟩
  have E := targetEntry (vertices X) 1 (entryWeight X) a b
  have mat (o : Output) (i j : Fin o.dimension) :
      val (o.binaryEntry i j) = ((((o.numerator.map (List.map val))[i.val]?).getD [])[j.val]?).getD 0 := by
    unfold Output.binaryEntry
    rw [List.getElem?_map]
    cases h : o.numerator[i.val]? with
    | none => simp [val]
    | some row =>
      simp only [Option.map_some,Option.getD_some,List.getElem?_map]
      cases h' : row[j.val]? <;> simp [val,h']
  rw [mat,H]
  change ((((target (vertices X) 1 (entryWeight X))[a.val]?).getD [])[b.val]?).getD 0 = _
  have ha : a.val < (target (vertices X) 1 (entryWeight X)).length := by simp [target]
  rw [List.getElem?_eq_getElem ha,Option.getD_some,E]
  rfl

/-- Strong NP-completeness, Problem 2 (Theorem 2.4 instances through
Theorem 2.5): for the matrix of dimension n = vertexCount X emitted by the
serialized reduction, off-diagonal entries are 0 or 1, diagonal entries
are between 1 and n, and the threshold is at most 3n. -/
theorem problem2Bounds (X : Instance) :
    let o := build X
    let n := o.dimension
    n = vertexCount X ∧
      (∀ i j, i ≠ j → val (o.binaryEntry i j) ≤ 1) ∧
      (∀ i, 1 ≤ val (o.binaryEntry i i) ∧ val (o.binaryEntry i i) ≤ n) ∧
      (∀ i j, val (o.binaryEntry i j) ≤ n) ∧
      val o.threshold ≤ 3 * n := by
  dsimp only
  obtain ⟨off,diag,_⟩ := vertexMatrixBounds X
  have dim : (build X).dimension = vertexCount X := rfl
  have offDiag (i j : Fin (build X).dimension) (ne : i ≠ j) : val ((build X).binaryEntry i j) ≤ 1 := by
    rw [denseEntry]
    have hne : (vertices X)[i.val]'(by rw [verticesLength]; exact i.isLt) ≠
        (vertices X)[j.val]'(by rw [verticesLength]; exact j.isLt) :=
      fun e => ne (Fin.ext (nodupIndex _ (distinctVertices X) _ _ _ _ e))
    have := (off _ _ hne).1
    omega
  have onDiag (i : Fin (build X).dimension) :
      1 ≤ val ((build X).binaryEntry i i) ∧ val ((build X).binaryEntry i i) ≤ (build X).dimension := by
    have h := diag ((vertices X)[i.val]'(by rw [verticesLength]; exact i.isLt))
    rw [denseEntry]
    exact ⟨h.1,by have := h.2; omega⟩
  refine ⟨dim,offDiag,onDiag,fun i j => ?_,?_⟩
  · by_cases e : i = j
    · subst e; exact (onDiag i).2
    · have := offDiag i j e
      have : 1 ≤ (build X).dimension := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
  · rw [(buildSpec X).2,dim]
    unfold targetBudget vertexCount
    omega

end Jogo.Serialized

namespace Jogo.Polytope
open Jogo.Binary

/-- Strong NP-completeness, Problem 5 (Theorem 2.7 on the Problem 2
family): the trace is at most n², so the scaled denominator
1 + tr(Γ), i.e. 1/θ, is at most 1 + n², and the threshold q+1 is at most 3n+1. -/
theorem problem5Bounds (X : Jogo.Serialized.Instance) :
    let o := Jogo.Serialized.build X
    let n := o.dimension
    trace (List.finRange n) (fun i j => val (o.binaryEntry i j)) ≤ n * n ∧
      val (denominator o.binaryEntry [true]) =
        1 + trace (List.finRange n) (fun i j => val (o.binaryEntry i j)) ∧
      val (denominator o.binaryEntry [true]) ≤ 1 + n * n ∧
      val (plus o.threshold [true]) ≤ 3 * n + 1 := by
  dsimp only
  obtain ⟨_,_,diag,_,thr⟩ := Jogo.Serialized.problem2Bounds X
  have tr : trace (List.finRange (Jogo.Serialized.build X).dimension)
      (fun i j => val ((Jogo.Serialized.build X).binaryEntry i j)) ≤
      (Jogo.Serialized.build X).dimension * (Jogo.Serialized.build X).dimension := by
    have bound (xs : List (Fin (Jogo.Serialized.build X).dimension)) :
        JogoDegree.total xs (fun i => val ((Jogo.Serialized.build X).binaryEntry i i)) ≤
          xs.length * (Jogo.Serialized.build X).dimension := by
      induction xs with
      | nil => simp [JogoDegree.total]
      | cons x xs ih =>
        have := (diag x).2
        simp [JogoDegree.total,Nat.succ_mul] at *; omega
    unfold trace
    simpa using bound (List.finRange _)
  have den := denominatorSpec (Jogo.Serialized.build X).binaryEntry [true]
  have one : val [true] = 1 := rfl
  rw [one] at den
  refine ⟨tr,den,by omega,?_⟩
  rw [plusSpec,one]
  omega

end Jogo.Polytope
