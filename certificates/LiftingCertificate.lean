import Lifting
import FCCProduct

/-! NP membership in Theorem 2.1 and Corollary 2.8, via the verified binary
cone checker `Jogo.Binary.check` and `Jogo.shortBinaryCertificate`. -/

namespace Jogo.Lifting
open Jogo.Binary

/-- Theorem 2.1, membership of Problem 1 in NP: a matrix with binary
numerators (entries at most 2^b) lies in COR_cone(n) iff the binary checker
accepts, with budget n², a certificate of the stated polynomial size. -/
theorem problem1InNP (A : Fin n → Fin n → Bits) (b : Nat)
    (small : ∀ i j, val (A i j) ≤ 2^b) :
    FCC.ConeMember (fun i j => val (A i j)) ↔
      ∃ (d : Bits) (ts : List (Term n)),
        check A (n*n) d ts = true ∧
        d.length + (ts.map (fun t => n+t.coefficient.length)).sum ≤
          let w := (n*n+b)*(n*n)+1
          w+(n*n)*(n+w) :=
  FCC.coneShortCheck A b small

/-- Theorem 2.1 composed with the certificate: Γ = A/B lies in COR_poly(n)
iff the binary cone checker accepts a polynomial-size certificate for the
lifted matrix 𝓛(Γ), computed entrywise by `binaryLift`. -/
theorem liftCertificate (A : Fin n → Fin n → Bits) (B : Bits) (b : Nat)
    (hB : 0 < val B) (smallB : val B ≤ 2^b) (smallA : ∀ i j, val (A i j) ≤ 2^b) :
    (∃ q, Polytope.Feasible (fun i j => val (A i j)) (val B) q) ↔
      ∃ (d : Bits) (ts : List (Term (n+1))),
        check (binaryLift A B) ((n+1)*(n+1)) d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have small (i j : Fin (n+1)) : val (binaryLift A B i j) ≤ 2^b := by
    rw [binaryLiftSpec]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [smallA,smallB]
  have e : (fun i j => val (binaryLift A B i j)) = lift (fun u v => val (A u v)) (val B) := by
    funext i j; exact binaryLiftSpec A B i j
  rw [thm21 _ _ hB,← e]
  exact FCC.coneShortCheck _ _ small

/-- Corollary 2.8, NP membership of the support question on the image of
𝓛: for every q, 𝓛(A/B) ∈ nCOR_poly(n+1) with at most q nonzero
generators iff the binary cone checker accepts a certificate with budget q
of the stated size (the mass equation is automatic on the image of 𝓛). -/
theorem normalizedCertificate (A : Fin n → Fin n → Bits) (B : Bits) (q b : Nat)
    (hB : 0 < val B) (smallB : val B ≤ 2^b) (smallA : ∀ i j, val (A i j) ≤ 2^b) :
    NFeasible (lift (fun i j => val (A i j)) (val B)) (val B) q ↔
      ∃ (d : Bits) (ts : List (Term (n+1))),
        check (binaryLift A B) q d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have small (i j : Fin (n+1)) : val (binaryLift A B i j) ≤ 2^b := by
    rw [binaryLiftSpec]
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [smallA,smallB]
  have e : (fun i j => val (binaryLift A B i j)) = lift (fun u v => val (A u v)) (val B) := by
    funext i j; exact binaryLiftSpec A B i j
  rw [← (liftCoincide _ _ q hB).2,← (liftCoincide _ _ q hB).1,← e]
  exact feasibleIffShortBinary _ _ _ small

end Jogo.Lifting
