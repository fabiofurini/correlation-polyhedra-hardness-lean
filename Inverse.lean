import Assign
namespace Jogo.X3C
open Jogo.Gadget JogoDegree
variable {U I : Type} [DecidableEq U] [DecidableEq I]

private theorem groupEquations (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (u : List U) (cs : List (Atom (Vertex U I)))
    (cl : Cliques (weight T idx u) cs) :
    ∃ rs : List (Assigned U I), rs.length = cs.length ∧
      (∀ i e, e ∈ internal → cover (rs.filterMap (localRow i)) e =
        mass cs (embed T i (coord e.1)) (embed T i (coord e.2))) ∧
      (∀ x, 0 < mass cs (.pub x false) (.pub x true) → ∃ r ∈ rs, paid T x r) := by
  induction cs with
  | nil => exact ⟨[],rfl,by simp [cover,total,mass],by simp [mass,total]⟩
  | cons a cs ih =>
    obtain ⟨r,rep⟩ := assign T inj a (fun x y ne hx hy =>
      adjacentOfWeight T idx u (cl a (by simp) x y ne hx hy))
    obtain ⟨rs,len,eqn,pos⟩ := ih (fun s hs => cl s (by simp [hs]))
    refine ⟨r::rs,by simp [len],?_,?_⟩
    · intro i e he
      change _ = entry a _ _ + mass cs _ _
      rw [rep.1 i e he,← eqn i e he]
      cases h : localRow i r <;> simp [List.filterMap_cons,h,charge,cover,total]
    · intro x h
      change 0 < entry a _ _ + mass cs _ _ at h
      by_cases ha : a.member (.pub x false) ∧ a.member (.pub x true)
      · exact ⟨r,by simp,rep.2 x ha.1 ha.2⟩
      · have zero : entry a (.pub x false) (.pub x true) = 0 := by simp [entry,ha]
        rw [zero,Nat.zero_add] at h
        obtain ⟨s,hs,p⟩ := pos x h
        exact ⟨s,by simp [hs],p⟩

private theorem delta (idx : List I) (nd : idx.Nodup) (j : I) :
    total idx (fun i => if j = i then 1 else 0) ≤ 1 := by
  induction idx with
  | nil => simp [total]
  | cons i idx ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases h : j = i
    · subst j
      have z (xs : List I) (hx : i ∉ xs) : total xs (fun k => if i = k then 1 else 0) = 0 := by
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          have ne : i ≠ a := fun e => hx (by simp [e])
          have nh : i ∉ xs := fun h => hx (by simp [h])
          simpa [total,ne] using ih nh
      have zz := z idx hn
      simp [total] at *; omega
    · simpa [total,h] using ih ht

private theorem groupedBudget (idx : List I) (nd : idx.Nodup) (rs : List (Assigned U I)) :
    total idx (fun i => (rs.filterMap (localRow i)).length) + (rs.filterMap outside).length ≤ rs.length := by
  induction rs with
  | nil => induction idx <;> simp_all [total]
  | cons r rs ih =>
    have add (xs : List I) (f g : I → Nat) :
        total xs (fun x => f x + g x) = total xs f + total xs g := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [total] at *; omega
    cases r with
    | outer u => simpa [outside,localRow,List.filterMap_cons,Nat.add_assoc] using Nat.add_le_add_right ih 1
    | own j w =>
      have localSize (i : I) : ((Assigned.own j w :: rs).filterMap (localRow i)).length =
          (if j = i then 1 else 0) + (rs.filterMap (localRow i)).length := by
        by_cases h : j = i <;> simp [localRow,h,List.filterMap_cons,Nat.add_comm]
      change total idx (fun i => ((Assigned.own j w :: rs).filterMap (localRow i)).length) + (rs.filterMap outside).length ≤ rs.length + 1
      simp only [localSize,add]
      have := delta idx nd j; omega

private def blockOf (T : Triples U I) (rs : List (Assigned U I)) (i : I) : Block U :=
  ⟨triple T i,rfl,rs.filterMap (localRow i)⟩

theorem ewcdToExactCover (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (allI : ∀ i, i ∈ idx) (ni : idx.Nodup) (u : List U) (nu : Nat)
    (nuDistinct : u.Nodup) (size : u.length = 3 * nu)
    (yes : EWCD (weight T idx u) (6 * idx.length + nu)) :
    ∃ choose : I → Bool, ((idx.filter choose).flatMap (triple T)).Perm u := by
  obtain ⟨d,cs,hd,off,cl,hbudget⟩ := yes
  obtain ⟨rs,len,eqn,pos⟩ := groupEquations T inj idx u cs cl
  let bs := idx.map (blockOf T rs)
  let ext := rs.filterMap outside
  have eqs (b : Block U) (hb : b ∈ bs) (e : Gadget.Edge) (he : e ∈ internal) : cover b.rows e = d := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    change cover (rs.filterMap (localRow i)) e = d
    rw [eqn i e he]
    obtain ⟨lt,_,h9⟩ := internalShape e he
    have ne : embed T i (coord e.1) ≠ embed T i (coord e.2) := by
      intro h; have := congrArg Fin.val (embedInjective T inj i h)
      have hfirst : e.1 < 9 := by omega
      simp [coord,Nat.mod_eq_of_lt hfirst,Nat.mod_eq_of_lt h9] at this; omega
    have hw := unitEdge T inj idx u ni nuDistinct (.owned i e) ((ownedMem ..).mpr ⟨hi,he⟩)
    rw [off _ _ ne]; simpa [endpoints] using congrArg (d * ·) hw
  have covers (x : U) (hx : x ∈ u) : x ∈ (bs.filter active).flatMap Block.elements ++ ext := by
    have hw := unitEdge T inj idx u ni nuDistinct (.element x) ((elementMem ..).mpr hx)
    have hm := off (.pub x false) (.pub x true) (by simp)
    change weight T idx u (.pub x false) (.pub x true) = 1 at hw
    rw [hw,Nat.mul_one] at hm
    obtain ⟨r,hr,hp⟩ := pos x (by omega)
    cases r with
    | outer y =>
      change x = y at hp; subst y
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,hr,rfl⟩)
    | own j w =>
      obtain ⟨hin,h1,h2⟩ := hp
      have hm : w ∈ (blockOf T rs j).rows := List.mem_filterMap.mpr ⟨_,hr,by simp [localRow]⟩
      apply List.mem_append_left
      apply List.mem_flatMap.mpr
      refine ⟨blockOf T rs j,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,allI j,rfl⟩,?_⟩,hin⟩
      exact List.any_eq_true.mpr ⟨w,hm,by simp [h1,h2]⟩
  have bound := groupedBudget idx ni rs
  have budget : total bs (fun b => b.rows.length) + ext.length ≤ 6 * bs.length + nu := by
    simpa [bs,ext,blockOf,total,List.map_map,Function.comp_def] using
      Nat.le_trans bound (by omega : rs.length ≤ 6 * idx.length + nu)
  have p := (partitionFromBlocks u nuDistinct nu size bs ext d hd eqs covers budget).2.2
  refine ⟨fun i => active (blockOf T rs i),?_⟩
  simpa [bs,List.filter_map,List.flatMap_map,Function.comp_def,blockOf] using p

/-- The composite mathematical reduction, including both directions of the
X3C gadget construction, for any finite enumerations without repetition. -/
theorem exactCoverIffCone (T : Triples U I) (inj : ∀ i a b, T i a = T i b → a = b)
    (idx : List I) (allI : ∀ i, i ∈ idx) (ni : idx.Nodup) (u : List U)
    (_allU : ∀ x, x ∈ u) (nd : u.Nodup) (nu : Nat) (size : u.length = 3 * nu)
    (vs : List (Vertex U I)) (nv : vs.Nodup) (allV : ∀ v, v ∈ vs) :
    (∃ choose : I → Bool, ((idx.filter choose).flatMap (triple T)).Perm u) ↔
      RawCone vs 1 (weight T idx u) (vs.length + (6 * idx.length + nu)) := by
  constructor
  · rintro ⟨choose,p⟩
    exact exactCoverToCone T inj idx u choose nu size p vs nv allV
  · intro cert
    exact ewcdToExactCover T inj idx allI ni u nu nd size
      ((reduction vs nv allV 1 (by decide) _ _).mpr cert)
end Jogo.X3C
