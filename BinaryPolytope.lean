import UniformCost
import Polytope

namespace Jogo.Polytope
open Jogo.Binary

/-- The numerators stay unchanged. Add the trace numerator to the old
common denominator to implement the paper's scaling. -/
def denominator (A : Fin n → Fin n → Bits) (D : Bits) : Bits :=
  plus D (sum ((List.finRange n).map fun i => A i i))

theorem denominatorSpec (A : Fin n → Fin n → Bits) (D : Bits) :
    val (denominator A D) = val D + trace (List.finRange n) (fun i j => val (A i j)) := by
  simp [denominator,plusSpec,sumSpec,trace,JogoDegree.total,List.map_map,Function.comp_def]

theorem binaryReduction (A : Fin n → Fin n → Bits) (D q : Bits) (positive : 0 < val D) :
    Verifier.Feasible (fun i j => val (A i j)) (val q) ↔
      Feasible (fun i j => val (A i j)) (val (denominator A D)) (val (plus q [true])) := by
  rw [denominatorSpec,plusSpec]
  exact manuscriptReduction _ finMem _ _ _ positive

def scalingGates (A : Fin n → Fin n → Bits) (D q : Bits) :=
  let terms := (List.finRange n).map fun i => A i i
  sumGates terms + addGates (max D.length (sum terms).length) + addGates (max q.length 1)

theorem scalingGatesBound (A : Fin n → Fin n → Bits) (D q : Bits)
    (w : Nat) (hd : D.length ≤ w) (hq : q.length ≤ w)
    (ha : ∀ i, (A i i).length ≤ w) :
    scalingGates A D q ≤ 5*n*(w+n) + 5*(w+n) + 5*(w+1) := by
  let terms := (List.finRange n).map fun i => A i i
  have H : ∀ t ∈ terms, t.length ≤ w := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact ha i
  have e : terms.length = n := by simp [terms]
  have s := sumGatesBound terms w H
  have l := sumWidth terms w H
  rw [e] at s l
  change sumGates terms + addGates (max D.length (sum terms).length) +
    addGates (max q.length 1) ≤ _
  rw [addGatesExact,addGatesExact]
  omega

theorem denominatorWidth (A : Fin n → Fin n → Bits) (D : Bits) (w : Nat)
    (hd : D.length ≤ w) (ha : ∀ i, (A i i).length ≤ w) :
    (denominator A D).length ≤ w+n+1 := by
  have H := sumWidth ((List.finRange n).map fun i => A i i) w (by
    intro t ht; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht; exact ha i)
  simp only [List.length_map,List.length_finRange] at H
  unfold denominator
  rw [plusWidth]
  omega

def binaryAugmented (A : Fin n → Fin n → Bits) (B : Bits) (i j : Fin (n+1)) : Bits :=
  Fin.cases (Fin.cases B (fun v => A v v) j) (fun u =>
    Fin.cases (A u u) (A u) j) i

theorem binaryAugmentedSpec (A : Fin n → Fin n → Bits) (B : Bits) (i j : Fin (n+1)) :
    val (binaryAugmented A B i j) = augmented (fun u v => val (A u v)) (val B) i j := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

/-- Composing with the output of the X3C reduction gives the polytope
hardness equivalence on the same serialized source language. -/
theorem serializedX3C {s : Bits} {X : Jogo.Serialized.Instance} (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    let B := denominator o.binaryEntry [true]
    let q := plus o.threshold [true]
    (Jogo.Serialized.SourceYes s ↔ Feasible (fun i j => val (o.binaryEntry i j)) (val B) (val q)) ∧
      Feasible (fun i j => val (o.binaryEntry i j)) (val B)
        (Jogo.Serialized.vertexCount X + Jogo.Serialized.edgeCount X + 1) := by
  dsimp only
  have h := Jogo.Serialized.reductionCorrect s
  have dec := (Jogo.Serialized.serializedPromise ok).1
  have hx : Jogo.Serialized.SourceYes s ↔ (Jogo.Serialized.build X).Yes := by
    simpa [Jogo.Serialized.TargetYes,dec] using h
  refine ⟨hx.trans (binaryReduction _ _ _ (by decide)),?_⟩
  rw [denominatorSpec]
  exact (manuscriptReduction _ finMem _ _ _ (by decide)).mp (Jogo.Serialized.validTarget X)

end Jogo.Polytope
