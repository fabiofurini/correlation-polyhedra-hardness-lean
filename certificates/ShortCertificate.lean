import CramerBound
import Support
import Minor

namespace Jogo
open Matrix

/-- A feasible positive combination of integer columns has a bounded
positive integer numerator certificate, using at most the original budget
and the dimension of the ambient space. -/
theorem shortIntegerCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m q b : Nat) (a : ι → Fin m → ℤ) (y : Fin m → ℤ)
    (ab : ∀ i j, |a i j| ≤ (2:ℤ)^b) (yb : ∀ j, |y j| ≤ (2:ℤ)^b)
    (feas : ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧ (∀ i ∈ s, 0 < x i) ∧
      ∑ i ∈ s, x i • (fun j => (a i j : ℚ)) = fun j => (y j : ℚ)) :
    ∃ (s : Finset ι) (D : ℤ) (p : s → ℤ), s.card ≤ q ∧ s.card ≤ m ∧ 0 < D ∧
      D ≤ (2:ℤ)^((m+b)*m) ∧ (∀ i, 0 < p i ∧ p i ≤ (2:ℤ)^((m+b)*m)) ∧
      (∀ j, ∑ i : s, p i * a i j = D*y j) := by
  classical
  obtain ⟨s,x,hq,hx,he,li⟩ :=
    independentSupport (fun i j => (a i j : ℚ)) (fun j => (y j : ℚ)) q feas
  have hm : s.card ≤ m := by simpa [Module.finrank_pi_fintype] using li.fintype_card_le_finrank
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp : Fintype.card s = s.card)).symm
  let A : Matrix (Fin m) (Fin s.card) ℚ := Matrix.of (fun j i => (a (e i) j : ℚ))
  have hinj : Function.Injective A.mulVec := by
    apply Matrix.mulVec_injective_iff.mpr
    exact li.comp e e.injective
  obtain ⟨pick,hdet⟩ := existsNonsingularRows A hinj
  let N : Matrix (Fin s.card) (Fin s.card) ℤ := Matrix.of (fun j i => a (e i) (pick j))
  have mat : N.map (Int.castRingHom ℚ) = A.submatrix pick id := rfl
  have nd : N.det ≠ 0 := by
    intro hz; apply hdet
    rw [← mat]
    change ((Int.castRingHom ℚ).mapMatrix N).det = 0
    rw [← (Int.castRingHom ℚ).map_det N,hz,map_zero]
  have hfull (j : Fin m) : ∑ i : s, x i * (a i j : ℚ) = (y j : ℚ) := by
    have H := congrFun he j
    rw [← Finset.sum_attach] at H
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H
  have neq : (N.map (Int.castRingHom ℚ)) *ᵥ (fun i => x (e i)) = fun i => (y (pick i) : ℚ) := by
    funext j
    simpa [mulVec,dotProduct,N,mul_comm] using ((e.sum_comp (fun i : s => x i * (a i (pick j) : ℚ))).trans (hfull (pick j)))
  have powBound (k : ℕ) : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega
  obtain ⟨D,p,hD,hDb,hp⟩ := rationalCramerCertificate N (fun i => y (pick i)) (fun i => x (e i))
    (fun i => hx _ (e i).property) nd neq m b (hm.trans (powBound m)) (fun _ _ => ab _ _) (fun i => yb (pick i))
  have bound : (2:ℤ)^((m+b)*s.card) ≤ (2:ℤ)^((m+b)*m) :=
    pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hm)
  refine ⟨s,D,p ∘ e.symm,hq,hm,hD,hDb.trans bound,fun i => ⟨(hp (e.symm i)).1,(hp (e.symm i)).2.1.trans bound⟩,?_⟩
  intro j
  have eqn (i : s) : (p (e.symm i) : ℚ) = (D : ℚ) * x i := by
    simpa using (hp (e.symm i)).2.2
  have cast : (∑ i : s, (p (e.symm i) : ℚ) * (a i j : ℚ)) = (D : ℚ) * (y j : ℚ) := by
    simp only [eqn,mul_assoc,← Finset.mul_sum,hfull]
  exact_mod_cast cast
end Jogo
