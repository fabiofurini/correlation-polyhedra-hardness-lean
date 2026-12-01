import ShortCertificate
import FractionalClique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-! FCC belongs to NP (paragraph after Theorem 2.1).

The paper argues with a basic optimal solution of the covering LP.
Here the same bound is obtained without LP duality: after making the
coverage exact (`FCC.normalize`), the cliques with positive weight are
reduced to a linearly independent family by the support elimination of
`Jogo.independentSupport`, choosing the sign of each elimination step so
that the total weight never increases. Linear independence in ℚ^|V| gives
at most |V| cliques, and Cramer's rule bounds the common denominator and
the numerators by 2^(|V|²). -/

namespace Jogo
open Finset Matrix

/-- Variant of `independentSupport` that also keeps the coefficient sum
below a bound T: the elimination direction is chosen with nonnegative
total, so the sum of coefficients does not increase. -/
theorem independentSupportMass {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℚ V] (a : ι → V) (b : V) (q : Nat) (T : ℚ)
    (existsRep : ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ ∑ i ∈ s, x i • a i = b ∧ ∑ i ∈ s, x i ≤ T) :
    ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ (∑ i ∈ s, x i • a i = b) ∧ ∑ i ∈ s, x i ≤ T ∧
      LinearIndependent ℚ (fun i : s => a i) := by
  classical
  let P (k : Nat) := ∃ (s : Finset ι) (x : ι → ℚ), s.card = k ∧ s.card ≤ q ∧
      (∀ i ∈ s, 0 < x i) ∧ ∑ i ∈ s, x i • a i = b ∧ ∑ i ∈ s, x i ≤ T
  have hex : ∃ k, P k := by
    obtain ⟨s,x,hq,hp,he,hT⟩ := existsRep
    exact ⟨s.card,s,x,rfl,hq,hp,he,hT⟩
  obtain ⟨s,x,hs,hq,hp,he,hT⟩ := Nat.find_spec hex
  refine ⟨s,x,hq,hp,he,hT,?_⟩
  by_contra hn
  obtain ⟨v,hv,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨w,ws,wsum,i0,wi0⟩ : ∃ w : s → ℚ, ∑ j : s, w j • a j = 0 ∧ 0 ≤ ∑ j : s, w j ∧
      ∃ j, 0 < w j := by
    by_cases h : 0 < ∑ j : s, v j ∨ (∑ j : s, v j = 0 ∧ 0 < v i)
    · refine ⟨v,hv,?_,?_⟩
      · rcases h with h | h
        · exact h.le
        · exact h.1.ge
      · rcases h with h | h
        · by_contra hc
          push_neg at hc
          have := Finset.sum_nonpos (s := (Finset.univ : Finset s)) (fun j _ => hc j)
          linarith
        · exact ⟨i,h.2⟩
    · push_neg at h
      refine ⟨fun j => -v j,?_,?_,?_⟩
      · simp only [neg_smul,Finset.sum_neg_distrib,hv,neg_zero]
      · simp only [Finset.sum_neg_distrib]
        linarith [h.1]
      · rcases lt_or_eq_of_le h.1 with hl | he0
        · by_contra hc
          push_neg at hc
          have := Finset.sum_nonneg (s := (Finset.univ : Finset s))
            (fun j _ => (neg_nonpos.mp (hc j)))
          linarith
        · have h1 := h.2 he0
          have h2 : v i < 0 := lt_of_le_of_ne h1 hi
          exact ⟨i,show 0 < -v i by linarith⟩
  let eligible := Finset.univ.filter (fun j : s => 0 < w j)
  have nonempty : eligible.Nonempty := ⟨i0,by simp [eligible,wi0]⟩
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
  have sumw' : 0 ≤ ∑ k ∈ s.attach, w k := by simpa using wsum
  have eqn : ∑ k ∈ s, nx k • a k = b := by
    rw [← Finset.sum_attach s]
    simp only [nx,Subtype.property,dif_pos,sub_smul,MulAction.mul_smul,sum_sub_distrib,← smul_sum,sumw,smul_zero,sub_zero]
    exact (Finset.sum_attach s (fun k => x k • a k)).trans he
  have mass : ∑ k ∈ s, nx k ≤ T := by
    rw [← Finset.sum_attach s]
    simp only [nx,Subtype.property,dif_pos,sum_sub_distrib,← mul_sum]
    have hx : ∑ k ∈ s.attach, x k = ∑ k ∈ s, x k := Finset.sum_attach s x
    have := mul_nonneg tp.le sumw'
    linarith
  let smaller := s.filter (fun k => 0 < nx k)
  have proper : smaller ⊂ s :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h => by
      have hh : j.val ∈ smaller := by rw [h]; exact j.property
      simp [smaller,xj] at hh⟩
  have dropZero (f : ι → V) (hf : ∀ k, nx k = 0 → f k = 0) :
      ∑ k ∈ smaller, f k = ∑ k ∈ s, f k := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hnot
    have hz : nx k = 0 := le_antisymm (by simpa [smaller,hk] using hnot) (xpos _ hk)
    exact hf k hz
  have compact : ∑ k ∈ smaller, nx k • a k = b := by
    rw [← eqn]
    exact dropZero (fun k => nx k • a k) (fun k hz => by simp [hz])
  have compactMass : ∑ k ∈ smaller, nx k ≤ T := by
    have : ∑ k ∈ smaller, nx k = ∑ k ∈ s, nx k := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      exact le_antisymm (by simpa [smaller,hk] using hnot) (xpos _ hk)
    rw [this]; exact mass
  exact (not_lt_of_ge (Nat.find_min' hex
    (show P smaller.card from ⟨smaller,nx,rfl,(Finset.card_le_card (Finset.filter_subset _ _)).trans hq,
      fun k hk => (Finset.mem_filter.mp hk).2,compact,compactMass⟩)))
     (hs ▸ Finset.card_lt_card proper)

/-- `shortIntegerCertificate` with control of the coefficient sum: the
integer numerators satisfy Σ p ≤ D·T whenever the rational solution has
Σ x ≤ T. -/
theorem shortIntegerCertificateMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m q b : Nat) (a : ι → Fin m → ℤ) (y : Fin m → ℤ) (T : ℚ)
    (ab : ∀ i j, |a i j| ≤ (2:ℤ)^b) (yb : ∀ j, |y j| ≤ (2:ℤ)^b)
    (feas : ∃ (s : Finset ι) (x : ι → ℚ), s.card ≤ q ∧ (∀ i ∈ s, 0 < x i) ∧
      ∑ i ∈ s, x i • (fun j => (a i j : ℚ)) = (fun j => (y j : ℚ)) ∧ ∑ i ∈ s, x i ≤ T) :
    ∃ (s : Finset ι) (D : ℤ) (p : s → ℤ), s.card ≤ q ∧ s.card ≤ m ∧ 0 < D ∧
      D ≤ (2:ℤ)^((m+b)*m) ∧ (∀ i, 0 < p i ∧ p i ≤ (2:ℤ)^((m+b)*m)) ∧
      (∀ j, ∑ i : s, p i * a i j = D*y j) ∧ ∑ i : s, (p i : ℚ) ≤ (D : ℚ) * T := by
  classical
  obtain ⟨s,x,hq,hx,he,hT,li⟩ :=
    independentSupportMass (fun i j => (a i j : ℚ)) (fun j => (y j : ℚ)) q T feas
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
    simpa [Matrix.mulVec,dotProduct,N,mul_comm] using ((e.sum_comp (fun i : s => x i * (a i (pick j) : ℚ))).trans (hfull (pick j)))
  have powBound (k : ℕ) : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => have := Nat.two_pow_pos k; rw [Nat.pow_succ]; omega
  obtain ⟨D,p,hD,hDb,hp⟩ := rationalCramerCertificate N (fun i => y (pick i)) (fun i => x (e i))
    (fun i => hx _ (e i).property) nd neq m b (hm.trans (powBound m)) (fun _ _ => ab _ _) (fun i => yb (pick i))
  have bound : (2:ℤ)^((m+b)*s.card) ≤ (2:ℤ)^((m+b)*m) :=
    pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hm)
  have eqn (i : s) : (p (e.symm i) : ℚ) = (D : ℚ) * x i := by
    simpa using (hp (e.symm i)).2.2
  refine ⟨s,D,p ∘ e.symm,hq,hm,hD,hDb.trans bound,fun i => ⟨(hp (e.symm i)).1,(hp (e.symm i)).2.1.trans bound⟩,?_,?_⟩
  · intro j
    have cast : (∑ i : s, (p (e.symm i) : ℚ) * (a i j : ℚ)) = (D : ℚ) * (y j : ℚ) := by
      simp only [eqn,mul_assoc,← Finset.mul_sum,hfull]
    exact_mod_cast cast
  · have hs : ∑ i : s, x i = ∑ i ∈ s, x i := Finset.sum_coe_sort s x
    have hD' : (0 : ℚ) ≤ D := by exact_mod_cast hD.le
    show ∑ i : s, (p (e.symm i) : ℚ) ≤ (D : ℚ) * T
    simp only [eqn,← Finset.mul_sum,hs]
    exact mul_le_mul_of_nonneg_left hT hD'

end Jogo

namespace Jogo.FCC
open JogoDegree Finset

/-- A certificate for FCC of polynomial size: a common denominator d and at
most m = |V| clique rows with positive numerators, every number at most
2^(m²), exact coverage d of every vertex and total weight at most d·t. -/
def ShortCover (adj : Fin m → Fin m → Bool) (t : Nat) :=
  ∃ (d : Nat) (rs : List (Row (Fin m))), 0 < d ∧ d ≤ 2^(m*m) ∧ rs.length ≤ m ∧
    (∀ r ∈ rs, 0 < r.weight ∧ r.weight ≤ 2^(m*m) ∧ IsClique adj r) ∧
    weight rs ≤ d*t ∧ ∀ i, coverage rs i = d

private theorem sumGet {α M : Type*} [AddCommMonoid M] (rs : List α) (f : α → M) :
    ∑ k : Fin rs.length, f (rs.get k) = (rs.map f).sum := by
  conv_rhs => rw [← List.ofFn_get rs]
  rw [List.map_ofFn,List.sum_ofFn]
  rfl

private theorem totalCast {α : Type*} (rs : List α) (f : α → Nat) :
    ((total rs f : Nat) : ℚ) = ∑ k : Fin rs.length, (f (rs.get k) : ℚ) := by
  rw [sumGet rs (fun r => (f r : ℚ)),total,Nat.cast_list_sum,List.map_map]
  rfl

/-- FCC ∈ NP, the bound part: every fractional clique cover of weight at
most t yields one with at most |V| cliques and numbers of at most |V|²+1
bits. -/
theorem shortCover (adj : Fin m → Fin m → Bool) (t : Nat) (h : Cover adj t) :
    ShortCover adj t := by
  classical
  obtain ⟨d,rs,hd,hw,hcl,hcov⟩ :=
    (normalize (List.finRange m) (fun i => List.mem_finRange i) adj t).mp h
  let L := rs.length
  let col (k : Fin L) (j : Fin m) : ℤ := if (rs.get k).member j then 1 else 0
  let y : Fin m → ℤ := fun _ => 1
  let s := (Finset.univ : Finset (Fin L)).filter (fun k => 0 < (rs.get k).weight)
  let x (k : Fin L) : ℚ := ((rs.get k).weight : ℚ) / d
  have dq : (0 : ℚ) < d := by exact_mod_cast hd
  have outside (f : Fin L → ℚ) (hf : ∀ k, (rs.get k).weight = 0 → f k = 0) :
      ∑ k ∈ s, f k = ∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    apply hf
    have : ¬ 0 < (rs.get k).weight := by simpa [s] using hk
    omega
  have feas : ∃ (s : Finset (Fin L)) (x : Fin L → ℚ), s.card ≤ L ∧ (∀ i ∈ s, 0 < x i) ∧
      ∑ i ∈ s, x i • (fun j => (col i j : ℚ)) = (fun j => (y j : ℚ)) ∧ ∑ i ∈ s, x i ≤ (t : ℚ) := by
    refine ⟨s,x,?_,?_,?_,?_⟩
    · simpa [L] using Finset.card_filter_le (Finset.univ : Finset (Fin L)) _
    · intro k hk
      have : 0 < (rs.get k).weight := (Finset.mem_filter.mp hk).2
      exact div_pos (by exact_mod_cast this) dq
    · funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [outside _ (fun k hk => by simp only [x,hk,Nat.cast_zero,zero_div,zero_mul])]
      have hc := totalCast rs (fun r => contribution r j)
      rw [show total rs (fun r => contribution r j) = coverage rs j from rfl,hcov j] at hc
      have : ∑ k : Fin L, x k * (col k j : ℚ) = (∑ k : Fin L, ((contribution (rs.get k) j : ℕ) : ℚ)) / d := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hm : (rs.get k).member j = true <;>
          simp only [x,col,contribution,hm,if_true,if_false,Bool.false_eq_true,Int.cast_one,
            Int.cast_zero,mul_one,mul_zero,Nat.cast_zero,zero_div]
      rw [this,← hc]
      show (d : ℚ) / d = ((1 : ℤ) : ℚ)
      rw [Int.cast_one]
      exact div_self (ne_of_gt dq)
    · rw [outside _ (fun k hk => by simp only [x,hk,Nat.cast_zero,zero_div,zero_mul])]
      have hc := totalCast rs (fun r => r.weight)
      have : ∑ k : Fin L, x k = ((total rs (fun r => r.weight) : ℕ) : ℚ) / d := by
        rw [hc,Finset.sum_div]
      rw [this,div_le_iff₀ dq]
      have : ((weight rs : ℕ) : ℚ) ≤ ((d*t : ℕ) : ℚ) := by exact_mod_cast hw
      push_cast at this
      change ((weight rs : ℕ) : ℚ) ≤ _
      linarith
  have ab (k : Fin L) (j : Fin m) : |col k j| ≤ (2:ℤ)^0 := by
    unfold col; split <;> simp
  have yb (j : Fin m) : |y j| ≤ (2:ℤ)^0 := by simp [y]
  obtain ⟨s',D,p,_,sm,hD,hDb,hp,eqs,hmass⟩ :=
    shortIntegerCertificateMass m L 0 col y (t : ℚ) ab yb feas
  simp only [Nat.add_zero] at hDb hp
  let row (k : s') : Row (Fin m) := ⟨(rs.get k).member,(p k).toNat⟩
  let out := (Finset.univ : Finset s').toList.map row
  have outSum (f : Row (Fin m) → Nat) : total out f = ∑ k : s', f (row k) := by
    simp only [out,total,List.map_map]
    exact Finset.sum_map_toList _ _
  have castP (k : s') : (((p k).toNat : ℕ) : ℤ) = p k := Int.toNat_of_nonneg (hp k).1.le
  have castD : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD.le
  have smallNat (z : ℤ) (hz : z ≤ (2:ℤ)^(m*m)) : z.toNat ≤ 2^(m*m) := by
    have : ((2^(m*m) : ℕ) : ℤ) = (2:ℤ)^(m*m) := by push_cast; rfl
    omega
  refine ⟨D.toNat,out,by omega,smallNat D hDb,?_,?_,?_,?_⟩
  · simp only [out,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_coe]
    exact sm
  · intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨by show 0 < (p k).toNat; have := (hp k).1; omega,smallNat _ (hp k).2,?_⟩
    intro i j ne hi hj
    exact hcl (rs.get k) (List.get_mem rs k) i j ne hi hj
  · rw [weight,outSum]
    have hq : ((∑ k : s', (row k).weight : ℕ) : ℚ) = ∑ k : s', (p k : ℚ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      have := castP k
      simp only [row]
      exact_mod_cast this
    have hDq : ((D.toNat * t : ℕ) : ℚ) = (D : ℚ) * t := by
      push_cast
      congr 1
      exact_mod_cast castD
    have : ((∑ k : s', (row k).weight : ℕ) : ℚ) ≤ ((D.toNat * t : ℕ) : ℚ) := by
      rw [hq,hDq]; exact hmass
    exact_mod_cast this
  · intro j
    rw [coverage,outSum]
    have E := eqs j
    simp only [col,y,mul_ite,mul_one,mul_zero] at E
    apply (Nat.cast_injective (R := ℤ))
    rw [castD,← E]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    by_cases hm : (rs.get k).member j <;> simp [contribution,row,hm,castP]

/-- Boolean verifier for FCC certificates: d > 0, total weight at most d·t,
clique supports and coverage at least d of every vertex. -/
def checkCover (adj : Fin m → Fin m → Bool) (t d : Nat) (rs : List (Row (Fin m))) : Bool :=
  decide (0 < d) && decide (weight rs ≤ d*t) &&
    rs.all (fun r => (List.finRange m).all fun i => (List.finRange m).all fun j =>
      decide (i = j) || !r.member i || !r.member j || adj i j) &&
    (List.finRange m).all (fun i => decide (d ≤ coverage rs i))

theorem checkCoverSpec (adj : Fin m → Fin m → Bool) (t d : Nat) (rs : List (Row (Fin m))) :
    checkCover adj t d rs = true ↔
      0 < d ∧ weight rs ≤ d*t ∧ (∀ r ∈ rs, IsClique adj r) ∧ ∀ i, d ≤ coverage rs i := by
  have cl (r : Row (Fin m)) : ((List.finRange m).all fun i => (List.finRange m).all fun j =>
      decide (i = j) || !r.member i || !r.member j || adj i j) = true ↔ IsClique adj r := by
    simp only [List.all_eq_true,List.mem_finRange,true_implies]
    constructor
    · intro h i j ne hi hj
      have := h i j
      simp [ne,hi,hj] at this
      exact this
    · intro h i j
      by_cases e : i = j
      · simp [e]
      · cases hi : r.member i <;> cases hj : r.member j <;> simp [e,hi,hj,h i j e]
  simp only [checkCover,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    true_implies,cl]
  tauto

/-- FCC ∈ NP: a fractional clique cover of weight at most t exists iff the
verifier accepts a certificate with at most |V| cliques whose denominator
and numerators are at most 2^(|V|²). -/
theorem fccInNP (adj : Fin m → Fin m → Bool) (t : Nat) :
    Cover adj t ↔ ∃ (d : Nat) (rs : List (Row (Fin m))),
      checkCover adj t d rs = true ∧ d ≤ 2^(m*m) ∧ rs.length ≤ m ∧
      ∀ r ∈ rs, r.weight ≤ 2^(m*m) := by
  constructor
  · intro h
    obtain ⟨d,rs,hd,db,len,rows,hw,cov⟩ := shortCover adj t h
    refine ⟨d,rs,?_,db,len,fun r hr => (rows r hr).2.1⟩
    exact (checkCoverSpec adj t d rs).mpr
      ⟨hd,hw,fun r hr => (rows r hr).2.2,fun i => Nat.le_of_eq (cov i).symm⟩
  · rintro ⟨d,rs,ok,_⟩
    obtain ⟨hd,hw,hc,hcov⟩ := (checkCoverSpec adj t d rs).mp ok
    exact ⟨d,rs,hd,hw,hc,hcov⟩

/-- Equivalently, `Cover` and `ShortCover` coincide. -/
theorem coverIffShort (adj : Fin m → Fin m → Bool) (t : Nat) :
    Cover adj t ↔ ShortCover adj t := by
  constructor
  · exact shortCover adj t
  · rintro ⟨d,rs,hd,_,_,rows,hw,cov⟩
    exact ⟨d,rs,hd,hw,fun r hr => (rows r hr).2.2,fun i => Nat.le_of_eq (cov i).symm⟩

end Jogo.FCC
