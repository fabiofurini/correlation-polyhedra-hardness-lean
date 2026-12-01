import FractionalClique

namespace Jogo.Gauge
open JogoDegree

def AtMost (A : V → V → Nat) (B : Nat) :=
  ∃ (d : Nat) (gs : List (Generator V)), 0 < d ∧
    total gs (fun g => g.weight) ≤ d*B ∧
    ∀ i j, total gs (fun g => g.value i j) = d*A i j

/-- Fill unused mass with the empty support. This is the gauge lemma as a
decision equivalence. The matrix in the polytope is A/B. -/
theorem polyEquivalence (A : V → V → Nat) (B : Nat) (positive : 0 < B) :
    AtMost A B ↔ ∃ q, Polytope.Feasible A B q := by
  constructor
  · rintro ⟨d,gs,hd,hm,eqn⟩
    let z := d*B-total gs (fun g => g.weight)
    have hmass : z+total gs (fun g => g.weight) = d*B := by dsimp [z]; omega
    by_cases hz : 0 < z
    · refine ⟨gs.length+1,positive,d,Polytope.zeroTerm V z hz :: gs.map Polytope.fromCone,hd,by simp,?_,?_⟩
      · simpa [total,Polytope.zeroTerm,Polytope.fromCone,List.map_map,Function.comp_def] using hmass
      · intro i j
        simpa [total,Polytope.zeroTerm,Polytope.fromCone,Polytope.value,Generator.value,List.map_map,Function.comp_def] using eqn i j
    · have hzero : z = 0 := by omega
      refine ⟨gs.length,positive,d,gs.map Polytope.fromCone,hd,by simp,?_,?_⟩
      · simpa [total,Polytope.fromCone,List.map_map,Function.comp_def,hzero] using hmass
      · intro i j
        simpa [total,Polytope.fromCone,Polytope.value,Generator.value,List.map_map,Function.comp_def] using eqn i j
  · rintro ⟨_,_,d,ts,hd,_,hm,eqn⟩
    obtain ⟨gs,z,hweight,E,_⟩ := Polytope.splitTerms ts
    exact ⟨d,gs,hd,by omega,fun i j => (E i j).symm.trans (eqn i j)⟩

theorem fromRows (A : V → V → Nat) (B d : Nat) (hd : 0 < d) (rows : List (Row V))
    (hm : FCC.weight rows ≤ d*B)
    (entry : ∀ i j, total rows (fun r => FCC.rowEntry r i j) = d*A i j) : AtMost A B := by
  classical
  have convert (rs : List (Row V)) : ∃ gs : List (Generator V),
      total gs (fun g => g.weight) ≤ FCC.weight rs ∧
      ∀ i j, total gs (fun g => g.value i j) = total rs (fun r => FCC.rowEntry r i j) := by
    induction rs with
    | nil => exact ⟨[],Nat.le_refl _,fun _ _ => rfl⟩
    | cons r rs ih =>
      obtain ⟨gs,bound,e⟩ := ih
      by_cases good : 0 < r.weight ∧ ∃ x, r.member x
      · let g : Generator V := ⟨r,good.1,good.2⟩
        refine ⟨g::gs,Nat.add_le_add_left bound r.weight,?_⟩
        intro i j
        change FCC.rowEntry r i j + total gs _ = FCC.rowEntry r i j + total rs _
        rw [e]
      · refine ⟨gs,Nat.le_trans bound (Nat.le_add_left _ _),?_⟩
        intro i j
        have zero : FCC.rowEntry r i j = 0 := by
          unfold FCC.rowEntry
          split
          · rename_i h
            have hz : ¬0 < r.weight := fun hp => good ⟨hp,i,(Bool.and_eq_true_iff.mp h).1⟩
            omega
          · rfl
        change _ = FCC.rowEntry r i j + total rs _
        rw [zero,Nat.zero_add,e]
  obtain ⟨gs,hg,e⟩ := convert rows
  exact ⟨d,gs,hd,Nat.le_trans hg hm,fun i j => (e i j).trans (entry i j)⟩

/-- Multiplying both sides by the same positive factor preserves the bound
and matrix equations, by changing the common denominator. -/
theorem commonFactor (A : V → V → Nat) (B k : Nat) (hk : 0 < k) :
    AtMost A B ↔ AtMost (fun i j => k*A i j) (k*B) := by
  constructor
  · rintro ⟨d,gs,hd,hm,eqn⟩
    let lift (g : Generator V) : Generator V :=
      ⟨⟨g.member,k*g.weight⟩,Nat.mul_pos hk g.positive,g.nonempty⟩
    have H (rs : List (Generator V)) (f g : Generator V → Nat)
        (eq : ∀ x, f (lift x) = k*g x) :
        total (rs.map lift) f = k*total rs g := by
      induction rs with
      | nil => simp [total]
      | cons x xs ih =>
        change f (lift x) + total (xs.map lift) f = k*(g x + total xs g)
        rw [eq,ih,Nat.mul_add]
    refine ⟨d,gs.map lift,hd,?_,?_⟩
    · rw [H _ _ _ (fun _ => rfl)]
      exact Nat.le_trans (Nat.mul_le_mul_left k hm) (Nat.le_of_eq (by ac_rfl))
    · intro i j
      rw [H gs (fun g => g.value i j) (fun g => g.value i j) (fun x => by
        unfold Generator.value
        change (if x.member i && x.member j then k*x.weight else 0) =
          k*(if x.member i && x.member j then x.weight else 0)
        split <;> simp),eqn]
      change k * (d * A i j) = d * (k * A i j)
      ac_rfl
  · rintro ⟨d,gs,hd,hm,eqn⟩
    exact ⟨d*k,gs,Nat.mul_pos hd hk,by simpa only [Nat.mul_assoc] using hm,
      fun i j => by simpa only [Nat.mul_assoc] using eqn i j⟩

end Jogo.Gauge
