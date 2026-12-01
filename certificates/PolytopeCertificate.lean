import ConeCertificate
import BinaryPolytope

namespace Jogo.Polytope
open Jogo.Binary

/-- The normalization equation costs one extra vertex in the reused checker.
All entries of the augmented matrix are copied from A or the denominator. -/
theorem shortConvexCertificate (A : Fin n → Fin n → Bits) (B : Bits) (q b : Nat)
    (hB : 0 < val B) (smallB : val B ≤ 2^b)
    (smallA : ∀ i j, val (A i j) ≤ 2^b) :
    Feasible (fun i j => val (A i j)) (val B) q ↔
      ∃ (d : Bits) (ts : List (Jogo.Binary.Term (n+1))),
        check (binaryAugmented A B) q d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have h (i j : Fin (n+1)) : val (binaryAugmented A B i j) ≤ 2^b := by
    refine Fin.cases ?_ (fun u => ?_) i
    · exact Fin.cases smallB (fun v => smallA v v) j
    · exact Fin.cases (smallA u u) (smallA u) j
  have e : (fun i j => val (binaryAugmented A B i j)) =
      augmented (fun u v => val (A u v)) (val B) := by
    funext i j
    exact binaryAugmentedSpec A B i j
  rw [augmentedEquivalence _ _ _ hB,← e]
  exact feasibleIffShortBinary _ _ _ h


theorem serializedX3CCertificate {s : Bits} {X : Jogo.Serialized.Instance}
    (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    let B := denominator o.binaryEntry [true]
    let r := (o.dimension+1)*(o.dimension+1)
    let w := (r+(Jogo.Serialized.entryWidth X+o.dimension+2))*r+1
    Jogo.Serialized.SourceYes s ↔
      ∃ (d : Bits) (ts : List (Jogo.Binary.Term (o.dimension+1))),
        check (binaryAugmented o.binaryEntry B) (val (plus o.threshold [true])) d ts = true ∧
        d.length + (ts.map (fun t => (o.dimension+1)+t.coefficient.length)).sum ≤
          w+r*((o.dimension+1)+w) := by
  dsimp only
  let o := Jogo.Serialized.build X
  let b := Jogo.Serialized.entryWidth X+o.dimension+2
  have pos : 0 < val (denominator o.binaryEntry [true]) := by
    rw [denominatorSpec]; simp [val]
  have wd : (denominator o.binaryEntry [true]).length ≤ b := by
    apply Nat.le_trans (denominatorWidth _ _ (Jogo.Serialized.entryWidth X+1) _ _)
    · dsimp [b]; omega
    · simp [Jogo.Serialized.entryWidth]
    · intro i
      exact Nat.le_trans (Jogo.Serialized.targetEntryWidth X i i) (by omega)
  have bound (p : Bits) (hp : p.length ≤ b) : val p ≤ 2^b :=
    Nat.le_trans (Nat.le_of_lt (fits p)) (Nat.pow_le_pow_right (by decide) hp)
  exact (serializedX3C ok).1.trans
    (shortConvexCertificate _ _ _ b pos (bound _ wd) (fun i j =>
      bound _ (Nat.le_trans (Jogo.Serialized.targetEntryWidth X i j) (by dsimp [b]; omega))))

end Jogo.Polytope
