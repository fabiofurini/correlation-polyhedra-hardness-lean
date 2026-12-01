import ShortCertificate
import Verifier
import BitCost

namespace Jogo
open Finset JogoDegree

private def column (mask : Fin n → Bool) (ij : Fin (n*n)) : ℤ :=
  if mask ((finProdFinEquiv.symm ij).1) && mask ((finProdFinEquiv.symm ij).2) then 1 else 0

private theorem certificateOfGenerators {n : Nat} (gs : List (Generator (Fin n))) :
    ∃ (s : Finset (Fin n → Bool)) (w : (Fin n → Bool) → Nat), s.card ≤ gs.length ∧
      (∀ a ∈ s, 0 < w a ∧ ∃ i, a i) ∧
      ∀ j, (∑ a ∈ s, (w a : ℤ) * column a j) =
        (total gs (fun g => g.value (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) : ℤ) := by
  classical
  induction gs with
  | nil => exact ⟨∅,fun _ => 0,by simp,by simp,by simp [total]⟩
  | cons g gs ih =>
    obtain ⟨s,w,hs,hw,eqn⟩ := ih
    let a := g.member
    let nw := fun x => (if x = a then g.weight else 0) + if x ∈ s then w x else 0
    refine ⟨insert a s,nw,?_,?_,?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact ⟨by simp [nw,g.positive],g.nonempty⟩
      · exact ⟨by simp [nw,hx,(hw x hx).1], (hw _ hx).2⟩
    · intro j
      have extSum :
          ∑ x ∈ insert a s, ((if x ∈ s then w x else 0 : Nat) : ℤ) * column x j =
            ∑ x ∈ s, (w x : ℤ) * column x j := by
        rw [← Finset.sum_subset (Finset.subset_insert a s) (f := fun x => ((if x ∈ s then w x else 0 : Nat) : ℤ) * column x j) (by intro i _ h; simp [h])]
        exact Finset.sum_congr rfl (by intro i h; simp [h])
      have first :
          ∑ x ∈ insert a s, ((if x = a then g.weight else 0 : Nat) : ℤ) * column x j =
            (g.weight : ℤ) * column a j := by
        simp [apply_ite (Int.ofNat),ite_mul,Finset.sum_ite_eq']
      simp only [nw,Nat.cast_add,add_mul,Finset.sum_add_distrib,extSum,first,eqn,total,List.map_cons,List.sum_cons]
      simp only [column,a,Generator.value]
      split <;> simp

theorem shortConeCertificate {n : Nat} (A : Fin n → Fin n → Nat) (q b : Nat)
    (bound : ∀ i j, A i j ≤ 2^b) (feasible : Verifier.Feasible A q) :
    ∃ (s : Finset (Fin n → Bool)) (D : ℤ) (p : s → ℤ),
      s.card ≤ q ∧ s.card ≤ n*n ∧ 0 < D ∧ D ≤ (2:ℤ)^((n*n+b)*(n*n)) ∧
      (∀ i, 0 < p i ∧ p i ≤ (2:ℤ)^((n*n+b)*(n*n))) ∧
      (∀ i j, ∑ a : s, (if a.val i && a.val j then p a else 0) = D * (A i j : ℤ)) := by
  classical
  obtain ⟨d,gs,hd,hq,hval⟩ := feasible
  obtain ⟨s,w,hs,hw,heq⟩ := certificateOfGenerators gs
  let y (j : Fin (n*n)) : ℤ := A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have ab (a) (j : Fin (n*n)) : |column a j| ≤ (2:ℤ)^b := by
    have H : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
    unfold column; split <;> simp_all
  have yb (j) : |y j| ≤ (2:ℤ)^b := by
    dsimp [y]; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast bound (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have cert : ∑ a ∈ s, ((w a : ℚ) / d) • (fun j => (column a j : ℚ)) = fun j => (y j : ℚ) := by
    funext j
    have e := heq j
    rw [hval] at e
    have h : (∑ a ∈ s, (w a : ℚ) * (column a j : ℚ)) = (d : ℚ) * (y j : ℚ) := by
      exact_mod_cast e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    calc
      _ = ∑ a ∈ s, ((w a : ℚ) * (column a j : ℚ)) * (d : ℚ)⁻¹ :=
        Finset.sum_congr rfl (fun a _ => by ac_rfl)
      _ = (y j : ℚ) := by
        rw [← Finset.sum_mul,h,mul_comm (d : ℚ),mul_assoc,
          mul_inv_cancel₀ (by exact_mod_cast (ne_of_gt hd)),mul_one]
  obtain ⟨t,D,p,tq,tm,dp,db,pb,eqn⟩ :=
    shortIntegerCertificate (n*n) q b column y ab yb
      ⟨s,fun a => (w a : ℚ) / d,hs.trans hq,
        fun a ha => div_pos (by exact_mod_cast (hw a ha).1) (by exact_mod_cast hd),cert⟩
  refine ⟨t,D,p,tq,tm,dp,db,pb,?_⟩
  intro i j
  have E := eqn (finProdFinEquiv (i,j))
  simp only [y,column,Equiv.symm_apply_apply] at E
  simpa only [mul_ite,mul_one,mul_zero] using E

private theorem bitsOfBound (x w : Nat) (h : x < 2^w) :
    ∃ bits : Binary.Bits, bits.length = w ∧ Binary.val bits = x := by
  induction w generalizing x with
  | zero => exact ⟨[],rfl,by simp at h; simp [Binary.val]; omega⟩
  | succ w ih =>
    have hh : x / 2 < 2^w := by rw [Nat.pow_succ] at h; omega
    obtain ⟨bits,len,value⟩ := ih _ hh
    refine ⟨decide (x % 2 = 1) :: bits,by simp [len],?_⟩
    by_cases h0 : x % 2 = 1 <;> simp [Binary.val,value,h0] <;> omega

/-- A feasible cone instance has a certificate accepted by the actual
binary verifier. It uses at most n² masks and one common denominator,
each coefficient and the denominator taking at most the indicated width. -/
theorem shortBinaryCertificate {n : Nat} (A : Fin n → Fin n → Binary.Bits) (q b : Nat)
    (bound : ∀ i j, Binary.val (A i j) ≤ 2^b)
    (feasible : Verifier.Feasible (fun i j => Binary.val (A i j)) q) :
    ∃ (d : Binary.Bits) (ts : List (Binary.Term n)),
      let width := (n*n+b)*(n*n)+1
      d.length = width ∧ ts.length ≤ q ∧ ts.length ≤ n*n ∧
        (∀ t ∈ ts, t.coefficient.length = width) ∧ Binary.check A q d ts = true := by
  classical
  obtain ⟨s,D,p,hq,hn,hD,hDb,hp,eqs⟩ := shortConeCertificate _ q b bound feasible
  let k := (n*n+b)*(n*n)
  have castD : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD.le
  have castP (i : s) : ((p i).toNat : ℤ) = p i := Int.toNat_of_nonneg (hp i).1.le
  have convert (z : ℤ) (hz : z ≤ (2:ℤ)^k) : z.toNat < 2^(k+1) := by
    have le : z.toNat ≤ (2:ℕ)^k := by
      by_cases h : 0 ≤ z
      · have zz : (z.toNat : ℤ) ≤ (2:ℤ)^k := by rw [Int.toNat_of_nonneg h]; exact hz
        exact_mod_cast zz
      · simp [Int.toNat_eq_zero.mpr (le_of_not_ge h)]
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ]; omega
  obtain ⟨d,dl,dv⟩ := bitsOfBound D.toNat (k+1) (convert D hDb)
  have each (a : s) := bitsOfBound (p a).toNat (k+1) (convert _ (hp a).2)
  choose encoded encLen encVal using each
  let validMask (a : s) : Prop := ∃ i, a.val i
  let chosen : Finset s := Finset.univ.filter validMask
  let toTerm (a : s) : Binary.Term n := ⟨a.val,encoded a⟩
  let ts := chosen.toList.map toTerm
  have len : ts.length = chosen.card := by simp [ts]
  have sub : chosen.card ≤ s.card := by
    simpa using Finset.card_le_card (Finset.filter_subset validMask (Finset.univ : Finset s))
  refine ⟨d,ts,dl,len ▸ sub.trans hq,len ▸ sub.trans hn,?_,?_⟩
  · intro t h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact encLen a
  change Binary.check A q d ts = true
  unfold Binary.check
  have posD : Binary.equal d [] = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have he := Binary.equalSpec d [] |>.mp h
    rw [dv] at he
    have H : 0 < D.toNat := by exact_mod_cast (show 0 < (D.toNat : ℤ) by rw [castD]; exact hD)
    simp [Binary.val] at he; omega
  have eqv (a : s) (i j : Fin n) :
      Binary.val (Binary.masked (toTerm a) i j) = if a.val i && a.val j then (p a).toNat else 0 := by
    rw [Binary.maskedSpec]
    by_cases h : a.val i && a.val j <;> simp [Binary.contribution,toTerm,encVal,Binary.val,h]
  simp only [posD,Bool.not_false,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    have hmem : a ∈ chosen := by simpa using ha
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hmem).2
    have hpos : 0 < (p a).toNat := by
      exact_mod_cast (show 0 < ((p a).toNat : ℤ) by rw [castP]; exact (hp a).1)
    refine ⟨List.any_eq_true.mpr ⟨i,Binary.finMem i,hi⟩,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro h
    have z := (Binary.equalSpec (encoded a) []).mp h
    simp [encVal,Binary.val] at z
    omega
  · intro i _ j _
    rw [← Binary.paddedRowSpec,Binary.paddedRowCheck,Binary.equalSpec,Binary.sumSpec,Binary.mulSpec,dv]
    have actual :
        ((ts.map (Binary.masked · i j)).map Binary.val).sum =
          ∑ a ∈ chosen, if a.val i && a.val j then (p a).toNat else 0 := by
      simp only [ts,List.map_map,Function.comp_def,eqv]
      rw [← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList]; rfl
    rw [actual]
    have join : (∑ a ∈ chosen, if a.val i && a.val j then p a else 0) =
        ∑ a : s, if a.val i && a.val j then p a else 0 := by
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro a _ ha
      have hh : ¬ validMask a := by simpa [chosen] using ha
      have hfalse : a.val i = false := Bool.eq_false_iff.mpr (fun hi => hh ⟨i,hi⟩)
      simp [hfalse]
    apply (Nat.cast_injective (R := ℤ))
    push_cast
    simpa only [castP,castD,join] using eqs i j
end Jogo

namespace Jogo
/-- Each support is an n-bit mask. Including the denominator, the
certificate payload has size at most (n²+1) times n plus the width. -/
theorem binaryCertificatePayload {n : Nat} (A : Fin n → Fin n → Binary.Bits) (q b : Nat)
    (bound : ∀ i j, Binary.val (A i j) ≤ 2^b)
    (feasible : Verifier.Feasible (fun i j => Binary.val (A i j)) q) :
    ∃ (d : Binary.Bits) (ts : List (Binary.Term n)),
      Binary.check A q d ts = true ∧
        d.length + (ts.map (fun t => n + t.coefficient.length)).sum ≤
          let w := (n*n+b)*(n*n)+1
          w + (n*n)*(n+w) := by
  obtain ⟨d,ts,dl,_,nt,cs,ok⟩ := shortBinaryCertificate A q b bound feasible
  refine ⟨d,ts,ok,?_⟩
  let w := (n*n+b)*(n*n)+1
  have sum (xs : List (Binary.Term n)) (h : ∀ t ∈ xs, t.coefficient.length = w) :
      (xs.map (fun t => n+t.coefficient.length)).sum = xs.length*(n+w) := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul, h t (by simp)]
      rw [ih (fun t ht => h t (by simp [ht])), Nat.add_comm]
  change d.length + _ ≤ w + _
  rw [dl,sum ts cs]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ nt) _
end Jogo

namespace Jogo
/-- The bounded binary certificate characterizes feasibility on all inputs. -/
theorem feasibleIffShortBinary {n : Nat} (A : Fin n → Fin n → Binary.Bits) (q b : Nat)
    (bound : ∀ i j, Binary.val (A i j) ≤ 2^b) :
    Verifier.Feasible (fun i j => Binary.val (A i j)) q ↔
      ∃ (d : Binary.Bits) (ts : List (Binary.Term n)),
        Binary.check A q d ts = true ∧
          d.length + (ts.map (fun t => n + t.coefficient.length)).sum ≤
            let w := (n*n+b)*(n*n)+1
            w + (n*n)*(n+w) := by
  constructor
  · exact binaryCertificatePayload A q b bound
  · rintro ⟨d,ts,ok,_⟩
    rw [Binary.checkSpec] at ok
    exact (Verifier.correctness (List.finRange n) Binary.finMem _ q).mpr
      ⟨Binary.val d,ts.map Binary.decodeTerm,ok⟩
end Jogo
