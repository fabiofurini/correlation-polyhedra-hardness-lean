import Forward
namespace Jogo.X3C
open Jogo.Gadget
variable {U I : Type} [DecidableEq U] [DecidableEq I]

theorem internalShape : ∀ e ∈ internal, e.1 < e.2 ∧ 6 ≤ e.2 ∧ e.2 < 9 := by decide

theorem slotOwner (T : Triples U I) (i j : I) (e : Gadget.Edge)
    (he : e ∈ internal) (a : Fin 9) (eqn : embed T i (coord e.2) = embed T j a) : i = j := by
  obtain ⟨_,h6,h9⟩ := internalShape e he
  have hc : ¬ (coord e.2).val < 6 := by simp [coord,Nat.mod_eq_of_lt h9]; omega
  unfold embed at eqn
  rw [dif_neg hc] at eqn
  split at eqn <;> simp_all

private theorem secondPrivate (T : Triples U I) (i : I) (e : Gadget.Edge)
    (he : e ∈ internal) (v : U) (s : Bool) : embed T i (coord e.2) ≠ .pub v s := by
  obtain ⟨_,h6,h9⟩ := internalShape e he
  simp [embed,coord,Nat.mod_eq_of_lt h9,Nat.not_lt_of_ge h6]

def allEdges (idx : List I) (u : List U) : List (EdgeId U I) :=
  privateEdges idx ++ u.map EdgeId.element

theorem ownedMem (idx : List I) (u : List U) (i : I) (e : Gadget.Edge) :
    EdgeId.owned i e ∈ allEdges idx u ↔ i ∈ idx ∧ e ∈ internal := by
  simp [allEdges,privateEdges,List.mem_flatMap]

theorem elementMem (idx : List I) (u : List U) (x : U) :
    EdgeId.element x ∈ allEdges idx u ↔ x ∈ u := by
  simp [allEdges,privateEdges,List.mem_flatMap]

private theorem matchKey (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (k l : EdgeId U I)
    (hk : k ∈ allEdges idx u) (hl : l ∈ allEdges idx u) :
    pairMatches (endpoints T k).1 (endpoints T k).2 (endpoints T l) = decide (l = k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairMatches,decide_eq_true_eq]
  constructor
  · intro h
    cases k with
    | element x =>
      cases l with
      | element y => simp_all [endpoints]
      | owned j f =>
        have hp := secondPrivate T j f ((ownedMem ..).mp hl).2 x
        simp [endpoints] at h; grind
    | owned i e =>
      obtain ⟨_,he⟩ := (ownedMem ..).mp hk
      cases l with
      | element y =>
        have hp := secondPrivate T i e he y
        simp [endpoints] at h; grind
      | owned j f =>
        obtain ⟨_,hf⟩ := (ownedMem ..).mp hl
        simp only [endpoints] at h
        obtain ⟨he1,_,he2⟩ := internalShape _ he
        obtain ⟨hf1,_,hf2⟩ := internalShape _ hf
        have decode (a b : Nat) (ha : a < 9) (hb : b < 9) (eqn : coord a = coord b) : a = b := by
          simpa [coord,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg Fin.val eqn
        rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · obtain rfl := slotOwner T j i f hf _ h2
          have a := decode _ _ (by omega) (by omega) (embedInjective T inj _ h1)
          have b := decode _ _ hf2 he2 (embedInjective T inj _ h2)
          grind
        · obtain rfl := slotOwner T j i f hf _ h2
          have a := decode _ _ (by omega) he2 (embedInjective T inj _ h1)
          have b := decode _ _ hf2 (by omega) (embedInjective T inj _ h2)
          omega
  · rintro rfl; exact Or.inl ⟨rfl,rfl⟩

private theorem countOne [DecidableEq α] (xs : List α) (nd : xs.Nodup) (x : α) (hx : x ∈ xs) :
    xs.countP (fun y => decide (y = x)) = 1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp nd
    by_cases h : y = x
    · subst y
      have z : ys.countP (fun y => decide (y = x)) = 0 := by
        apply List.countP_eq_zero.mpr; intro a ha; simp; intro e; exact hy (e ▸ ha)
      simp [List.countP_cons,z]
    · simp [List.countP_cons,h,ih hn ((List.mem_cons.mp hx).resolve_left (Ne.symm h))]

private theorem allNodup (idx : List I) (u : List U) (hi : idx.Nodup) (hu : u.Nodup) :
    (allEdges idx u).Nodup := by
  induction idx with
  | nil => simpa [allEdges,privateEdges,List.Nodup,List.pairwise_map] using hu
  | cons i idx ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hi
    change (internal.map (EdgeId.owned i) ++ privateEdges idx ++ u.map EdgeId.element).Nodup
    rw [List.append_assoc,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih ht,?_⟩
    · have h : internal.Nodup := by decide
      simpa [List.Nodup,List.pairwise_map] using h
    · intro k hk l hl eqn; subst l
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
      exact hn ((ownedMem idx u i e).mp hl).1

theorem unitEdge (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (hi : idx.Nodup) (hu : u.Nodup) (k : EdgeId U I)
    (hk : k ∈ allEdges idx u) :
    weight T idx u (endpoints T k).1 (endpoints T k).2 = 1 := by
  unfold weight
  change (allEdges idx u).countP _ = _
  apply Eq.trans (List.countP_congr (p := fun e => pairMatches _ _ (endpoints T e)) (q := fun l => decide (l = k)) (fun l hl => Bool.eq_iff_iff.mp (matchKey T inj idx u k l hk hl)))
  exact countOne _ (allNodup idx u hi hu) _ hk
end Jogo.X3C
