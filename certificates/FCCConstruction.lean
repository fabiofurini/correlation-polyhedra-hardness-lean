import FractionalClique
import BinaryVerifier
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

namespace Jogo.FCC
open JogoDegree Finset

theorem listSum {α : Type} [Fintype α] (f : α → Nat) :
    total (Finset.univ.toList : List α) f = ∑ i, f i := by
  unfold total
  rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]
  rfl

private theorem totalAppend (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp [total]

private theorem incidenceLe (rows : List (Row V)) (i j : V) :
    total rows (fun r => rowEntry r i j) ≤ coverage rows i := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    change rowEntry r i j + total rs _ ≤ contribution r i + coverage rs i
    apply Nat.add_le_add _ ih
    cases h : r.member i <;> cases hj : r.member j <;> simp [rowEntry,contribution,h,hj]

private theorem liftExact (m t : Nat) (adj : Fin m → Fin m → Bool)
    (sym : ∀ i j, adj i j = adj j i) (h : Exact adj t) :
    ConeMember (coneMatrix m t adj) := by
  classical
  obtain ⟨d,rows,hd,hm,cl,cov⟩ := h
  let common := fun i j => total rows (fun r => rowEntry r i j)
  let residual := fun i j => if adj i j then d-common i j else 0
  have commonSym (i j) : common i j = common j i := by
    simp [common,rowEntry,Bool.and_comm,and_comm]
  have residualSym (i j) : residual i j = residual j i := by simp [residual,sym i j,commonSym i j]
  have commonLe (i j) : common i j ≤ d := by simpa [common,cov i] using incidenceLe rows i j
  have abs (i j) : residual i j ≤ d := by dsimp [residual]; split <;> omega
  have nonedge (i j) (ne : i ≠ j) (h : adj i j = false) : common i j = 0 := by
    unfold common total
    have eq (r : Row (Fin m)) (hr : r ∈ rows) : rowEntry r i j = 0 := by
      unfold rowEntry
      split
      · rename_i cond
        obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp cond
        have := cl r hr i j ne hi hj
        simp_all
      · rfl
    have z : rows.map (fun r => rowEntry r i j) = rows.map (fun _ => 0) :=
      List.map_congr_left eq
    rw [z]
    simp
  let up := fun r : Row (Fin m) => (⟨fun i => i.elim true r.member,r.weight⟩ : Row (Option (Fin m)))
  let edge := fun p : Fin m × Fin m =>
    (⟨fun i => decide (i = some p.1 ∨ i = some p.2),
      if p.1 < p.2 then residual p.1 p.2 else 0⟩ : Row (Option (Fin m)))
  let diagMass := fun i : Fin m => ∑ p : Fin m × Fin m, rowEntry (edge p) (some i) (some i)
  have diagonalBound (i : Fin m) : diagMass i ≤ d*m := by
    have E (a b : Fin m) :
        rowEntry (edge (a,b)) (some i) (some i) =
          (if a = i ∧ a < b then residual i b else 0) +
          (if b = i ∧ a < b then residual a i else 0) := by
      by_cases h : a < b
      · by_cases x : a = i <;> by_cases y : b = i <;>
          simp_all [edge,rowEntry,eq_comm (a := i)]
      · simp [edge,rowEntry,h]
    unfold diagMass
    rw [Fintype.sum_prod_type]
    simp only [E,Finset.sum_add_distrib]
    have first : (∑ a : Fin m, ∑ b : Fin m, if a = i ∧ a < b then residual i b else 0) =
        ∑ b : Fin m, if i < b then residual i b else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : i < b
      · have fn (x : Fin m) : (if x = i ∧ x < b then residual i b else 0) =
            if x = i then residual i b else 0 := by
          by_cases eq : x = i <;> simp [eq,h]
        simp [fn,h]
      · have fn (x : Fin m) : (if x = i ∧ x < b then residual i b else 0) = 0 := by
          by_cases eq : x = i <;> simp [eq,h]
        simp [fn,h]
    have second : (∑ a : Fin m, ∑ b : Fin m, if b = i ∧ a < b then residual a i else 0) =
        ∑ a : Fin m, if a < i then residual i a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a < i
      · have fn (x : Fin m) : (if x = i ∧ a < x then residual a i else 0) =
            if x = i then residual a i else 0 := by
          by_cases eq : x = i <;> simp [eq,h]
        calc
          _ = residual a i := by simp [fn]
          _ = _ := by simp [h,residualSym a i]
      · have fn (x : Fin m) : (if x = i ∧ a < x then residual a i else 0) = 0 := by
          by_cases eq : x = i <;> simp [eq,h]
        simp [fn,h]
    rw [first,second,← Finset.sum_add_distrib]
    apply (Finset.sum_le_sum (g := fun _ => d) _).trans
    · simp [Nat.mul_comm]
    · intro a _
      by_cases h : i < a
      · simp [h,not_lt_of_ge h.le,abs]
      · by_cases k : a < i <;> simp [h,k,abs]
  let single := fun i : Fin m =>
    (⟨fun j => decide (j = some i),d*m-diagMass i⟩ : Row (Option (Fin m)))
  let root : Row (Option (Fin m)) := ⟨Option.isNone,d*t-weight rows⟩
  let es := (Finset.univ.toList : List (Fin m × Fin m)).map edge
  let ss := (Finset.univ.toList : List (Fin m)).map single
  apply conicRows (coneMatrix m t adj) (root :: rows.map up ++ es ++ ss) d hd
  intro i j
  change rowEntry root i j + total (rows.map up ++ es ++ ss) (fun r => rowEntry r i j) = _
  rw [totalAppend,totalAppend]
  have edges (x y : Option (Fin m)) :
      total es (fun r => rowEntry r x y) = ∑ p : Fin m × Fin m, rowEntry (edge p) x y := by
    simp only [es,total,List.map_map,Function.comp_def]
    exact listSum _
  have singles (x y : Option (Fin m)) :
      total ss (fun r => rowEntry r x y) = ∑ p : Fin m, rowEntry (single p) x y := by
    simp only [ss,total,List.map_map,Function.comp_def]
    exact listSum _
  rw [edges,singles]
  cases i with
  | none =>
    cases j with
    | none =>
      simpa [root,up,rowEntry,edge,single,coneMatrix,weight,total,List.map_map,Function.comp_def] using
        (Nat.sub_add_cancel hm)
    | some j =>
      simpa [root,up,rowEntry,edge,single,coneMatrix,coverage,contribution,total,List.map_map,Function.comp_def] using cov j
  | some i =>
    cases j with
    | none =>
      simpa [root,up,rowEntry,edge,single,coneMatrix,coverage,contribution,total,List.map_map,Function.comp_def] using cov i
    | some j =>
      have lifted : total (rows.map up) (fun r => rowEntry r (some i) (some j)) = common i j := by
        simp [up,common,total,List.map_map,Function.comp_def,rowEntry]
      rw [lifted]
      by_cases eq : i = j
      · subst j
        have c : common i i = d := by simpa [common,rowEntry,coverage,contribution] using cov i
        have ss : (∑ p : Fin m, rowEntry (single p) (some i) (some i)) = d*m-diagMass i := by
          simp [single,rowEntry,Finset.sum_ite_eq',eq_comm (a := i)]
        rw [c,ss]
        change 0 + (d + diagMass i + (d*m-diagMass i)) = _
        rw [show coneMatrix m t adj (some i) (some i) = m+1 by simp [coneMatrix],Nat.mul_succ]
        have := diagonalBound i
        omega
      · have sing : (∑ p : Fin m, rowEntry (single p) (some i) (some j)) = 0 := by
          apply Finset.sum_eq_zero
          intro p _
          by_cases hp : i = p
          · subst p; simp [single,rowEntry,Ne.symm eq]
          · simp [single,rowEntry,hp]
        rw [sing]
        have edgeSum :
            (∑ p : Fin m × Fin m, rowEntry (edge p) (some i) (some j)) = residual i j := by
          rw [Fintype.sum_prod_type]
          have H (a b : Fin m) :
              rowEntry (edge (a,b)) (some i) (some j) =
                (if a = i ∧ b = j ∧ i < j then residual i j else 0) +
                (if a = j ∧ b = i ∧ j < i then residual i j else 0) := by
            have test : ((i = a ∨ i = b) ∧ (j = a ∨ j = b) ∧ a < b) ↔
                (a = i ∧ b = j ∧ i < j) ∨ (a = j ∧ b = i ∧ j < i) := by
              constructor
              · rintro ⟨h₁,h₂,h₃⟩
                rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> simp_all
              · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩) <;> simp [h]
            by_cases h₁ : a = i ∧ b = j ∧ i < j
            · obtain ⟨rfl,rfl,h⟩ := h₁
              simp [edge,rowEntry,h,Ne.symm eq]
            · by_cases h₂ : a = j ∧ b = i ∧ j < i
              · obtain ⟨rfl,rfl,h⟩ := h₂
                simp [edge,rowEntry,h,eq]
                exact residualSym a b
              · have no : ¬((i = a ∨ i = b) ∧ (j = a ∨ j = b) ∧ a < b) :=
                  fun h => (test.mp h).elim h₁ h₂
                by_cases hl : a < b
                · have none : ¬((i = a ∨ i = b) ∧ (j = a ∨ j = b)) :=
                    fun h => no ⟨h.1,h.2,hl⟩
                  simp [edge,rowEntry,h₁,h₂,hl,none]
                · simp [edge,rowEntry,h₁,h₂,hl]
          simp only [H,Finset.sum_add_distrib]
          have sums (u v : Fin m) :
              (∑ a : Fin m, ∑ b : Fin m, if a = u ∧ b = v ∧ u < v then residual i j else 0) =
                if u < v then residual i j else 0 := by
            by_cases h : u < v
            · have f (a b : Fin m) :
                  (if a = u ∧ b = v ∧ u < v then residual i j else 0) =
                    if a = u then (if b = v then residual i j else 0) else 0 := by
                by_cases h1 : a = u <;> by_cases h2 : b = v <;> simp [h,h1,h2]
              simp_rw [f]
              simp [h,Finset.sum_ite_eq']
            · simp [h]
          rw [sums,sums]
          rcases lt_or_gt_of_ne eq with h|h
          · simp [h, not_lt_of_ge h.le]
          · simp [h, not_lt_of_ge h.le]
        rw [edgeSum]
        by_cases h : adj i j
        · have := commonLe i j
          simp [root,rowEntry,coneMatrix,eq,h,residual]
          omega
        · have hz := nonedge i j eq (Bool.eq_false_iff.mpr h)
          simp [root,rowEntry,coneMatrix,eq,h,residual,hz]

theorem structuredReduction (m t : Nat) (adj : Fin m → Fin m → Bool)
    (sym : ∀ i j, adj i j = adj j i) :
    Cover adj t ↔ ConeMember (coneMatrix m t adj) :=
  (normalize (List.finRange m) Jogo.Binary.finMem adj t).trans
    ⟨liftExact m t adj sym,extractCover m t adj⟩

end Jogo.FCC
