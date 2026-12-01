import Gadget
import JogoDegree

namespace Jogo.Gadget
open JogoDegree

/-- A local certificate row with positive weight p (scaled by a common denominator). -/
structure Weighted where
  bits : Nat
  p : Nat
  small : bits < 512
  complete : clique bits
  positive : 0 < p

def cover (rs : List Weighted) (e : Edge) :=
  total rs (fun r => if holds r.bits e then r.p else 0)

private theorem witness {rs : List Weighted} {e : Edge} (pos : 0 < cover rs e) :
    ∃ r ∈ rs, holds r.bits e := by
  induction rs with
  | nil => simp [cover,total] at pos
  | cons r rs ih =>
    by_cases h : holds r.bits e
    · exact ⟨r,by simp,h⟩
    · obtain ⟨s,hs,hh⟩ := ih (by simpa [cover,total,h] using pos)
      exact ⟨s,by simp [hs],hh⟩

private theorem hitSum (rs : List Weighted) (es : List Edge) :
    total es (fun e => rs.countP (fun r => holds r.bits e)) =
      total rs (fun r => es.countP (holds r.bits)) := by
  induction rs with
  | nil => induction es <;> simp_all [total]
  | cons r rs ih =>
    change _ = es.countP (holds r.bits) + total rs _
    rw [← ih]
    clear ih
    induction es with
    | nil => simp [total]
    | cons e es ih =>
      cases h : holds r.bits e <;> simp [total,List.countP_cons,h] at * <;> omega

private theorem sumUpper (rs : List α) (f : α → Nat) (h : ∀ r ∈ rs, f r ≤ 1) :
    total rs f ≤ rs.length := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have h1 := h r (by simp)
    have h2 := ih (fun s hs => h s (by simp [hs]))
    simp [total] at *
    omega

private theorem sumLower (es : List α) (f : α → Nat) (h : ∀ e ∈ es, 0 < f e) :
    es.length ≤ total es f := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have h1 := h e (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    simp [total] at *
    omega

private theorem packing (rs : List Weighted) (es : List Edge)
    (covered : ∀ e ∈ es, ∃ r ∈ rs, holds r.bits e)
    (atMostOne : ∀ r ∈ rs, es.countP (holds r.bits) ≤ 1) : es.length ≤ rs.length := by
  have lower := sumLower es _ (fun e he => List.countP_pos_iff.mpr (covered e he))
  rw [hitSum] at lower
  exact Nat.le_trans lower (sumUpper rs _ atMostOne)

private theorem facts (r : Weighted) :
    six.countP (holds r.bits) ≤ 1 ∧
    ((List.range 9).countP r.bits.testBit ≤ 3) ∧
    ((!(internal.any (holds r.bits) && shared.any (holds r.bits)) ||
        cases.any (fun c => c.triangle == r.bits)) = true) ∧
    cases.all (fun c => validCase c r.bits) = true := by
  have h := localFacts r.bits r.small
  simpa [localCheck,r.complete,and_assoc] using h

theorem sixRequired (rs : List Weighted) (D : Nat) (hd : 0 < D)
    (eqn : ∀ e ∈ internal, cover rs e = D) : 6 ≤ rs.length := by
  apply packing rs six
  · intro e he
    have sub : ∀ e ∈ six, e ∈ internal := by decide
    apply witness
    rw [eqn e (sub e he)]
    exact hd
  · exact fun r _ => (facts r).1

private theorem termMono (rs : List Weighted) (f g : Weighted → Nat)
    (le : ∀ r ∈ rs, f r ≤ g r) : total rs f ≤ total rs g := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    exact Nat.add_le_add (le r (by simp)) (ih (fun s hs => le s (by simp [hs])))

/-- The weighted edge equations force an additional support whenever a
gadget participates in covering a shared edge. -/
theorem sevenRequired (rs : List Weighted) (D : Nat) (hd : 0 < D)
    (eqn : ∀ e ∈ internal, cover rs e = D)
    (active : ∃ t ∈ rs, internal.any (holds t.bits) ∧ shared.any (holds t.bits)) :
    7 ≤ rs.length := by
  obtain ⟨t,ht,hi,hsh⟩ := active
  have hc := (facts t).2.2.1
  simp [hi,hsh,List.any_eq_true] at hc
  obtain ⟨c,hc,he⟩ := hc
  have diagram : ∀ c ∈ cases, c.residual ∈ internal ∧ c.busy ∈ internal ∧
      c.triangle ≠ edgeMask c.residual ∧ ¬holds c.triangle c.residual ∧
      c.five.length = 5 ∧ ∀ e ∈ c.five, e ∈ internal ∧
         ¬holds c.triangle e ∧ ¬holds (edgeMask c.residual) e := by decide
  obtain ⟨hr,hb,distinct,hnot,len,edges⟩ := diagram c hc
  have localRule (r : Weighted) := List.all_eq_true.mp (facts r).2.2.2 c hc
  let bonus := fun r : Weighted => if r.bits = c.triangle then r.p else 0
  have bonusPos : 0 < total rs bonus := by
    have single_le (xs : List Weighted) (h : t ∈ xs) : bonus t ≤ total xs bonus := by
      induction xs with
      | nil => simp at h
      | cons x xs ih =>
        rcases List.mem_cons.mp h with e | e
        · subst x; simp [total]
        · have := ih e; simp [total] at *; omega
    have := single_le rs ht
    simpa [bonus,he] using Nat.lt_of_lt_of_le t.positive (by simpa [bonus,he] using this : t.p ≤ total rs bonus)
  have ex : ∃ r ∈ rs, r.bits = edgeMask c.residual := by
    apply Classical.byContradiction
    intro hn
    have bound := termMono rs
      (fun r => (if holds r.bits c.residual then r.p else 0) + bonus r)
      (fun r => if holds r.bits c.busy then r.p else 0) (by
        intro r hm
        have h := localRule r
        simp only [validCase,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
          bne_iff_ne,decide_eq_true_eq] at h
        have hn' : r.bits ≠ edgeMask c.residual := fun e => hn ⟨r,hm,e⟩
        by_cases ht' : r.bits = c.triangle <;> cases hv : holds r.bits c.residual <;>
          cases hz : holds r.bits c.busy <;> simp_all [bonus] <;> grind)
    have add (xs : List Weighted) :
        total xs (fun r => (if holds r.bits c.residual then r.p else 0) + bonus r) =
          cover xs c.residual + total xs bonus := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [total,cover] at *; omega
    rw [add] at bound
    change cover rs c.residual + total rs bonus ≤ cover rs c.busy at bound
    rw [eqn _ hr,eqn _ hb] at bound
    omega
  obtain ⟨r,hrmem,hrbits⟩ := ex
  let keep := fun x : Weighted => decide (x.bits ≠ c.triangle ∧ x.bits ≠ edgeMask c.residual)
  have lower := packing (rs.filter keep) c.five (by
    intro e hem
    obtain ⟨s,hs,hse⟩ := witness (by rw [eqn e (edges e hem).1]; exact hd)
    exact ⟨s,List.mem_filter.mpr ⟨hs,by
      have hh := (edges e hem).2
      simp only [keep,decide_eq_true_eq]
      exact ⟨fun h => hh.1 (h ▸ hse),fun h => hh.2 (h ▸ hse)⟩⟩,hse⟩) (by
    intro s _
    have h := localRule s
    simp only [validCase,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1.1.1.2)
  have dropped := List.length_eq_countP_add_countP keep (l := rs)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at dropped
  let other := rs.filter (fun x => !keep x)
  have ht' : t ∈ other := List.mem_filter.mpr ⟨ht,by simp [keep,he]⟩
  have hr' : r ∈ other := List.mem_filter.mpr ⟨hrmem,by simp [keep,hrbits]⟩
  have neq : t ≠ r := fun h => distinct (he.trans ((congrArg Weighted.bits h).trans hrbits))
  have two : 2 ≤ other.length := by
    cases hh : other with
    | nil => simp [hh] at ht'
    | cons x xs =>
      cases xs with
      | nil => simp [hh] at ht' hr'; exact False.elim (neq (ht'.trans hr'.symm))
      | cons y ys => simp
  change 2 ≤ (List.filter _ rs).length at two
  have eqPred : (fun x => decide (¬keep x = true)) = (fun x => !keep x) := by
    funext x; cases keep x <;> decide
  rw [eqPred] at dropped
  omega

end Jogo.Gadget
