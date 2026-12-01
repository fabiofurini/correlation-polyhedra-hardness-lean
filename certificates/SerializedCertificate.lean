import ConeCertificate
import UniformCost

namespace Jogo.Serialized
open Jogo.Binary

/-- The serialized X3C reduction and the short binary certificate theorem
meet at the matrix decoded from the actual output bitstring. -/
theorem reducedCertificate {s : Bits} {X : Instance} (ok : parse s = some X) :
    let o := build X
    let w := (o.dimension*o.dimension + entryWidth X)*(o.dimension*o.dimension)+1
    decodeOutput (reduce s) = some o ∧
      (SourceYes s ↔ ∃ (d : Bits) (ts : List (Term o.dimension)),
        check o.binaryEntry (val o.threshold) d ts = true ∧
        d.length + (ts.map (fun t => o.dimension + t.coefficient.length)).sum ≤
          w + (o.dimension*o.dimension)*(o.dimension+w)) := by
  dsimp only
  have dec : decodeOutput (reduce s) = some (build X) := (serializedPromise ok).1
  have entry (i j : Fin (build X).dimension) :
      val ((build X).binaryEntry i j) ≤ 2 ^ entryWidth X := by
    exact Nat.le_trans (Nat.le_of_lt (fits _)) (Nat.pow_le_pow_right (by decide) (targetEntryWidth X i j))
  refine ⟨dec,?_⟩
  have h : SourceYes s ↔ (build X).Yes := by
    simpa [TargetYes,dec] using reductionCorrect s
  exact h.trans (feasibleIffShortBinary _ _ _ entry)

end Jogo.Serialized
