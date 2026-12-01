import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

namespace Jogo
open Matrix

private theorem absDetBound {r : Nat} (A : Matrix (Fin r) (Fin r) ℤ) (s b : Nat)
    (hs : r ≤ 2^s) (ha : ∀ i j, |A i j| ≤ (2:ℤ)^b) :
    |A.det| ≤ (2:ℤ)^((s+b)*r) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) ha
  simp only [Fintype.card_fin,nsmul_eq_mul] at h
  have hf : (r.factorial : ℤ) ≤ (2:ℤ)^(s*r) := by
    exact_mod_cast (show r.factorial ≤ (2:ℕ)^(s*r) by
      rw [pow_mul]
      exact Nat.factorial_le_pow r |>.trans (Nat.pow_le_pow_left hs _))
  calc
    |A.det| ≤ r.factorial * ((2:ℤ)^b)^r := h
    _ ≤ (2:ℤ)^(s*r) * ((2:ℤ)^b)^r := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.add_mul]

private theorem cramerMul {R : Type*} [CommRing R] {r : Nat}
    (A : Matrix (Fin r) (Fin r) R) (z : Fin r → R) :
    A.cramer (A *ᵥ z) = A.det • z := by
    have hm : A *ᵥ z = ∑ j : Fin r, z j • (fun i => A i j) := by
      ext i
      simp [mulVec,dotProduct,mul_comm]
    rw [hm,map_sum]
    simp only [map_smul]
    have hcol (i : Fin r) : A.cramer (fun j => A j i) = Pi.single i A.det :=
      A.cramer_row_self (fun j => A j i) i (fun _ => rfl)
    simp only [hcol]
    ext i
    simp [Pi.single_apply,Finset.sum_ite_eq',mul_comm]
/-- Cramer's rule gives bounded integral numerators and a shared positive
denominator for the positive rational solution of an integer subsystem. -/
theorem rationalCramerCertificate {r : Nat} (A : Matrix (Fin r) (Fin r) ℤ)
    (y : Fin r → ℤ) (x : Fin r → ℚ) (hx : ∀ i, 0 < x i) (hA : A.det ≠ 0)
    (eqn : (A.map (Int.castRingHom ℚ)) *ᵥ x = fun i => (y i : ℚ))
    (s b : Nat) (hs : r ≤ 2^s)
    (ab : ∀ i j, |A i j| ≤ (2:ℤ)^b) (yb : ∀ i, |y i| ≤ (2:ℤ)^b) :
    ∃ (D : ℤ) (p : Fin r → ℤ), 0 < D ∧ D ≤ (2:ℤ)^((s+b)*r) ∧
      (∀ i, 0 < p i ∧ p i ≤ (2:ℤ)^((s+b)*r) ∧ (p i : ℚ) = (D : ℚ) * x i) := by
  let B := A.map (Int.castRingHom ℚ)
  have he := cramerMul B x
  change B *ᵥ x = _ at eqn
  rw [eqn] at he
  have detCast : B.det = (A.det : ℚ) := ((Int.castRingHom ℚ).map_det A).symm
  have cCast (i : Fin r) : B.cramer (fun j => (y j : ℚ)) i = (A.cramer y i : ℚ) := by
    rw [cramer_apply,cramer_apply]
    have ec : B.updateCol i (fun j => (y j : ℚ)) = (A.updateCol i y).map (Int.castRingHom ℚ) := by
      ext k j; by_cases h : j = i <;> simp [Matrix.updateCol,B,h]
    rw [ec]
    exact ((Int.castRingHom ℚ).map_det _).symm
  refine ⟨|A.det|,fun i => |A.cramer y i|,abs_pos.mpr hA,absDetBound A s b hs ab,?_⟩
  intro i
  have hid := congrFun he i
  rw [cCast,show (B.det • x) i = B.det * x i from rfl,detCast] at hid
  have h := congrArg abs hid
  rw [abs_mul,abs_of_pos (hx i)] at h
  have final : (↑|A.cramer y i| : ℚ) = ↑|A.det| * x i := by exact_mod_cast h
  refine ⟨?_,?_,final⟩
  · have hp : (0 : ℚ) < (↑|A.cramer y i| : ℚ) := by
      rw [final]
      exact mul_pos (by exact_mod_cast abs_pos.mpr hA) (hx i)
    exact_mod_cast hp
  · change |A.cramer y i| ≤ _
    rw [cramer_apply]
    apply absDetBound _ s b hs
    intro j k
    by_cases h : k = i <;> simp [Matrix.updateCol,h,ab,yb]
end Jogo
