import GaugeGraph
import PolytopeCertificate

namespace Jogo.Gauge
open Jogo.Binary

/-- Membership in a scaled correlation polytope has an accepted binary
certificate of polynomial size, via the homogenizing vertex of 2.7. -/
theorem shortGaugeCertificate (A : Fin n → Fin n → Bits) (B : Bits) (b : Nat)
    (hB : 0 < val B) (smallB : val B ≤ 2^b)
    (smallA : ∀ i j, val (A i j) ≤ 2^b) :
    AtMost (fun i j => val (A i j)) (val B) ↔
      ∃ (d : Bits) (ts : List (Term (n+1))),
        check (Polytope.binaryAugmented A B) ((n+1)*(n+1)) d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have h (i j : Fin (n+1)) : val (Polytope.binaryAugmented A B i j) ≤ 2^b := by
    refine Fin.cases ?_ (fun u => ?_) i
    · exact Fin.cases smallB (fun v => smallA v v) j
    · exact Fin.cases (smallA u u) (smallA u) j
  have e : (fun i j => val (Polytope.binaryAugmented A B i j)) =
      Polytope.augmented (fun u v => val (A u v)) (val B) := by
    funext i j
    exact Polytope.binaryAugmentedSpec A B i j
  rw [polyEquivalence _ _ hB]
  have equiv : (∃ q, Polytope.Feasible (fun i j => val (A i j)) (val B) q) ↔
      FCC.ConeMember (fun i j => val (Polytope.binaryAugmented A B i j)) := by
    simp only [Polytope.augmentedEquivalence _ _ _ hB,e,FCC.ConeMember]
  exact equiv.trans (FCC.coneShortCheck _ _ h)

end Jogo.Gauge
