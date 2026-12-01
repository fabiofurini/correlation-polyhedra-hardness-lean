import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Order.Ring.Rat

namespace Jogo
open Finset

/-- Minimize the support among nonnegative rational combinations of a fixed
finite family. Every remaining column is linearly independent. -/
theorem independentSupport {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] (a : ι → V) (b : V) (q : Nat)
    (existsRep : ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ ∑ i ∈ s, x i • a i = b) :
    ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ (∑ i ∈ s, x i • a i = b) ∧
      LinearIndependent ℚ (fun i : s => a i) := by
  classical
  let P (k : Nat) := ∃ (s : Finset ι) (x : ι → ℚ), s.card = k ∧ s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ ∑ i ∈ s, x i • a i = b
  have hex : ∃ k, P k := by
    obtain ⟨s,x,hq,hp,he⟩ := existsRep
    exact ⟨s.card,s,x,rfl,hq,hp,he⟩
  obtain ⟨s,x,hs,hq,hp,he⟩ := Nat.find_spec hex
  refine ⟨s,x,hq,hp,he,?_⟩
  by_contra hn
  obtain ⟨v,hv, i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let w : s → ℚ := if 0 < v i then v else fun j => -v j
  have wi : 0 < w i := by
    unfold w
    split
    · assumption
    · rename_i h; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hi)
  have ws : ∑ j : s, w j • a j = 0 := by
    unfold w
    split
    · exact hv
    · rw [show (∑ j : s, -v j • a j) = -(∑ j : s, v j • a j) by simp only [neg_smul,Finset.sum_neg_distrib],hv,neg_zero]
  let eligible := Finset.univ.filter (fun j : s => 0 < w j)
  have nonempty : eligible.Nonempty := ⟨i,by simp [eligible,wi]⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image eligible (fun j => x j / w j) nonempty
  have wj : 0 < w j := (Finset.mem_filter.mp hj).2
  let t := x j / w j
  have tp : 0 < t := div_pos (hp j j.property) wj
  let nx (k : ι) : ℚ := if h : k ∈ s then x k - t*w ⟨k,h⟩ else 0
  have xj : nx j = 0 := by simp [nx,j.property,t,div_mul_cancel₀ _ (ne_of_gt wj)]
  have xpos (k : ι) (hk : k ∈ s) : 0 ≤ nx k := by
    unfold nx; rw [dif_pos hk]
    apply sub_nonneg.mpr
    by_cases h : 0 < w ⟨k,hk⟩
    · exact (le_div_iff₀ h).mp (hmin ⟨k,hk⟩ (by simp [eligible,h]))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos tp.le (le_of_not_gt h)) (hp k hk).le
  have sumw : ∑ k ∈ s.attach, w k • a k = 0 := by simpa using ws
  have eqn : ∑ k ∈ s, nx k • a k = b := by
    rw [← Finset.sum_attach s]
    simp only [nx,Subtype.property,dif_pos,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,sumw,smul_zero,sub_zero]
    exact (Finset.sum_attach s (fun k => x k • a k)).trans he
  let smaller := s.filter (fun k => 0 < nx k)
  have proper : smaller ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h => by
      have hh : j.val ∈ smaller := by rw [h]; exact j.property
      simp [smaller,xj] at hh⟩
  have compact : ∑ k ∈ smaller, nx k • a k = b := by
    rw [← eqn]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    have hz : nx k = 0 := le_antisymm (by simpa [smaller,hk] using hnot) (xpos _ hk)
    simp [hz]
  exact (not_lt_of_ge (Nat.find_min' hex
    (show P smaller.card from ⟨smaller,nx,rfl,(Finset.card_le_card (Finset.filter_subset _ _)).trans hq,
      fun k hk => (Finset.mem_filter.mp hk).2,compact⟩)))
     (hs ▸ Finset.card_lt_card proper)
end Jogo
