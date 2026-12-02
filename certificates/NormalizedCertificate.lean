import ShortCertificate
import Lifting
import Representation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! Corollary 2.8 (cor:normalized-hardness): membership of nCOR_poly(n) in NP
for arbitrary inputs, not only on the image of 𝓛.

A convex combination of nonzero generators is a positive solution of the
conic entry equations together with the equation Σ p_S = 1. The extra
equation is one more coordinate, so the support elimination
`Jogo.independentSupport` and Cramer's rule `Jogo.shortIntegerCertificate`
apply in ℚ^(n²+1): every M/B ∈ nCOR_poly(n) with at most q nonzero
generators has a decomposition with at most min(q, n²+1) generators, a
common denominator and numerators of at most (n²+1+b)(n²+1)+1 bits each,
where 2^b bounds the input numerators. -/

namespace Jogo.Lifting
open JogoDegree Finset

/-- A polynomial-size certificate for M/B ∈ nCOR_poly(n) with at most q
nonzero generators: at most n²+1 generators (n-bit masks), and the common
denominator d and every numerator at most 2^((n²+1+b)(n²+1)). -/
def ShortNFeasible (M : Fin n → Fin n → Nat) (B q b : Nat) :=
  0 < B ∧ ∃ (d : Nat) (gs : List (Generator (Fin n))), 0 < d ∧
    d ≤ 2^((n*n+1+b)*(n*n+1)) ∧ gs.length ≤ q ∧ gs.length ≤ n*n+1 ∧
    (∀ g ∈ gs, g.weight ≤ 2^((n*n+1+b)*(n*n+1))) ∧
    total gs (fun g => g.weight) = d*B ∧ ∀ i j, total gs (fun g => g.value i j) = d*M i j

private theorem sumGet {α M : Type*} [AddCommMonoid M] (rs : List α) (f : α → M) :
    ∑ k : Fin rs.length, f (rs.get k) = (rs.map f).sum := by
  conv_rhs => rw [← List.ofFn_get rs]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

private theorem totalCast {α : Type*} (rs : List α) (f : α → Nat) :
    ((total rs f : Nat) : ℚ) = ∑ k : Fin rs.length, (f (rs.get k) : ℚ) := by
  rw [sumGet rs (fun r => (f r : ℚ)),total,Nat.cast_list_sum,List.map_map]
  rfl

/-- Every decomposition can be shortened: support reduction and Cramer's
rule on the entry equations plus the mass equation. -/
theorem shortNFeasible (M : Fin n → Fin n → Nat) (B q b : Nat)
    (smallB : B ≤ 2^b) (smallM : ∀ i j, M i j ≤ 2^b) (h : NFeasible M B q) :
    ShortNFeasible M B q b := by
  classical
  obtain ⟨hB,d,gs,hd,hq,mass,eqn⟩ := h
  let L := gs.length
  let ind (k : Fin L) (ij : Fin (n*n)) : ℤ :=
    if (gs.get k).member (finProdFinEquiv.symm ij).1 &&
      (gs.get k).member (finProdFinEquiv.symm ij).2 then 1 else 0
  -- coordinates: the n² entries, then the mass
  let col (k : Fin L) : Fin (n*n+1) → ℤ := Fin.lastCases 1 (ind k)
  let y : Fin (n*n+1) → ℤ :=
    Fin.lastCases (B : ℤ) (fun ij => (M (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2 : ℤ))
  let x (k : Fin L) : ℚ := ((gs.get k).weight : ℚ) / d
  have dq : (0:ℚ) < d := by exact_mod_cast hd
  have avg (f : Generator (Fin n) → Nat) (c : Nat) (hc : total gs f = d*c) :
      ∑ k : Fin L, (f (gs.get k) : ℚ) / d = c := by
    rw [← Finset.sum_div,← totalCast,hc]; push_cast; exact mul_div_cancel_left₀ _ (ne_of_gt dq)
  have feas : ∃ (s : Finset (Fin L)) (x : Fin L → ℚ), s.card ≤ q ∧ (∀ i ∈ s, 0 < x i) ∧
      ∑ i ∈ s, x i • (fun j => (col i j : ℚ)) = fun j => (y j : ℚ) := by
    refine ⟨univ,x,by simpa [L] using hq,
      fun k _ => div_pos (by exact_mod_cast (gs.get k).positive) dq,?_⟩
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    induction j using Fin.lastCases with
    | last =>
      simp only [col,y,Fin.lastCases_last,Int.cast_one,mul_one,Int.cast_natCast]
      exact avg (fun g => g.weight) B mass
    | cast ij =>
      simp only [col,y,Fin.lastCases_castSucc,Int.cast_natCast]
      rw [← avg (fun g => g.value _ _) _ (eqn _ _)]
      apply Finset.sum_congr rfl; intro k _
      simp only [ind,x,Generator.value]; split <;> simp
  have one : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
  have ab (k : Fin L) (j : Fin (n*n+1)) : |col k j| ≤ (2:ℤ)^b := by
    induction j using Fin.lastCases with
    | last => simpa [col] using one
    | cast ij => simp only [col,Fin.lastCases_castSucc,ind]; split <;> simp [one]
  have yb (j : Fin (n*n+1)) : |y j| ≤ (2:ℤ)^b := by
    induction j using Fin.lastCases with
    | last => simp only [y,Fin.lastCases_last]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast smallB
    | cast ij =>
      simp only [y,Fin.lastCases_castSucc]; rw [abs_of_nonneg (by positivity)]
      exact_mod_cast smallM _ _
  obtain ⟨s,D,p,sq,sm,hD,hDb,hp,eqs⟩ := shortIntegerCertificate (n*n+1) q b col y ab yb feas
  let gen (k : s) : Generator (Fin n) :=
    ⟨⟨(gs.get k).member,(p k).toNat⟩,by show 0 < (p k).toNat; have := (hp k).1; omega,(gs.get k).nonempty⟩
  let out := (univ : Finset s).toList.map gen
  have outSum (f : Generator (Fin n) → Nat) : total out f = ∑ k : s, f (gen k) := by
    simp only [out,total,List.map_map]
    exact Finset.sum_map_toList _ _
  have castP (k : s) : (((p k).toNat : ℕ) : ℤ) = p k := Int.toNat_of_nonneg (hp k).1.le
  have castD : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD.le
  have smallNat (z : ℤ) (hz : z ≤ (2:ℤ)^((n*n+1+b)*(n*n+1))) :
      z.toNat ≤ 2^((n*n+1+b)*(n*n+1)) := by
    have : ((2^((n*n+1+b)*(n*n+1)) : ℕ) : ℤ) = (2:ℤ)^((n*n+1+b)*(n*n+1)) := by push_cast; rfl
    omega
  have len : out.length = s.card := by simp [out]
  refine ⟨hB,D.toNat,out,by omega,smallNat D hDb,len ▸ sq,len ▸ sm,?_,?_,?_⟩
  · intro g hg
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
    exact smallNat _ (hp k).2
  · rw [outSum]
    have E := eqs (Fin.last _)
    simp only [col,y,Fin.lastCases_last,mul_one] at E
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [castD,← E]
    exact Finset.sum_congr rfl (fun k _ => castP k)
  · intro i j
    rw [outSum]
    have E := eqs (Fin.castSucc (finProdFinEquiv (i,j)))
    simp only [col,y,Fin.lastCases_castSucc,ind,Equiv.symm_apply_apply,mul_ite,mul_one,
      mul_zero] at E
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [castD,← E]
    apply Finset.sum_congr rfl; intro k _
    simp only [gen,Generator.value]; split <;> simp_all

/-- Corollary 2.8, NP membership of the support question for arbitrary
inputs: M/B ∈ nCOR_poly(n) with at most q nonzero generators iff there is a
certificate with at most min(q, n²+1) masks and numbers of at most
(n²+1+b)(n²+1)+1 bits. -/
theorem nfeasibleIffShort (M : Fin n → Fin n → Nat) (B q b : Nat)
    (smallB : B ≤ 2^b) (smallM : ∀ i j, M i j ≤ 2^b) :
    NFeasible M B q ↔ ShortNFeasible M B q b := by
  refine ⟨shortNFeasible M B q b smallB smallM,?_⟩
  rintro ⟨hB,d,gs,hd,_,hq,_,_,mass,eqn⟩
  exact ⟨hB,d,gs,hd,hq,mass,eqn⟩

/-- Corollary 2.8, NP membership of nCOR_poly(n) for arbitrary inputs. -/
theorem nmemberIffShort (M : Fin n → Fin n → Nat) (B b : Nat)
    (smallB : B ≤ 2^b) (smallM : ∀ i j, M i j ≤ 2^b) :
    (∃ q, NFeasible M B q) ↔ ShortNFeasible M B (n*n+1) b := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨hB,d,gs,hd,db,_,hn,wb,mass,eqn⟩ := shortNFeasible M B q b smallB smallM h
    exact ⟨hB,d,gs,hd,db,hn,hn,wb,mass,eqn⟩
  · intro h
    exact ⟨n*n+1,(nfeasibleIffShort M B _ b smallB smallM).mpr h⟩

/-- The same for an arbitrary rational input A/D with integer numerators:
a negative entry gives NO, otherwise the short certificate decides. -/
theorem npolyIffShort (A : Fin n → Fin n → Int) (D q b : Nat)
    (smallD : D ≤ 2^b) (smallA : ∀ i j, A i j ≤ 2^b) :
    Representation.NPoly A D q ↔
      (∀ i j, 0 ≤ A i j) ∧ ShortNFeasible (Representation.natPart A) D q b := by
  have smallM (i j : Fin n) : Representation.natPart A i j ≤ 2^b := by
    have := smallA i j
    have e : ((2^b : ℕ) : ℤ) = (2:ℤ)^b := by push_cast; rfl
    simp only [Representation.natPart]
    omega
  constructor
  · intro h
    have nonneg : ∀ i j, 0 ≤ A i j := by
      intro i j
      by_contra hn
      exact (Representation.negative_rejected A ⟨i,j,Int.lt_of_not_ge hn⟩).2.2.1 D q h
    exact ⟨nonneg,(nfeasibleIffShort _ D q b smallD smallM).mp
      ((Representation.npoly_iff nonneg D q).mp h)⟩
  · rintro ⟨nonneg,h⟩
    exact (Representation.npoly_iff nonneg D q).mpr
      ((nfeasibleIffShort _ D q b smallD smallM).mpr h)

end Jogo.Lifting
