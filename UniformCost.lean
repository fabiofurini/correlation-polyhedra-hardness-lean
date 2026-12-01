import UniformReduction

namespace Jogo.Serialized
open Jogo.Binary

/-- Gate count for an unordered edge scan with e edges and v-bit endpoints.
The bound includes all four comparisons and a population count. -/
def scanBound (e v : Nat) := e*(8*v+7) + 5*e*(1+e)

/-- The implementation runs at most two scans per matrix position. Each
diagonal requires a row sum and one addition. The threshold uses a
three-bit constant multiplier and two additions. -/
def arithmeticBudget (v e w : Nat) :=
  2*v*v*scanBound e v + v*(5*v*(1+e+v)+5*(1+e+v)) + 40*(w+1)

theorem weightGates (X : Instance) (x y : Vert X) :
    edgeListWeightGates (encodedEdges X) (vertexBits X x) (vertexBits X y)
      (vertexCount X) ≤ scanBound (edgeCount X) (vertexCount X) := by
  simpa [scanBound,encodedEdges,edgesLength] using
    edgeListWeightGatesBound (encodedEdges X) (vertexBits X x) (vertexBits X y) (vertexCount X)

private theorem sumEach {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (bound : ∀ a ∈ xs, f a ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using
      Nat.add_le_add (bound a (by simp)) (ih (fun b hb => bound b (by simp [hb])))

def scanGates (X : Instance) (x y : Vert X) :=
  edgeListWeightGates (encodedEdges X) (vertexBits X x) (vertexBits X y) (vertexCount X)

def rowAdditionGates (X : Instance) (x : Vert X) :=
  let bits := (vertices X).map fun y => if x = y then [] else binaryWeight X x y
  sumGates bits + addGates (max 1 (sum bits).length)

def thresholdGates (X : Instance) :=
  mulGates 3 X.m +
    addGates (max (3+X.m) X.nu) +
    addGates (max (vertexCount X) (max (3+X.m) X.nu+1))

def reductionGates (X : Instance) :=
  ((vertices X).map fun x =>
    ((vertices X).map fun y => 2 * scanGates X x y).sum + rowAdditionGates X x).sum +
    thresholdGates X

theorem rowAdditionBound (X : Instance) (x : Vert X) :
    rowAdditionGates X x ≤ 5*vertexCount X*(1+edgeCount X+vertexCount X) +
      5*(1+edgeCount X+vertexCount X) := by
  let bits := (vertices X).map fun y => if x = y then [] else binaryWeight X x y
  have bound : ∀ b ∈ bits, b.length ≤ 1+edgeCount X := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    split
    · simp
    · exact weightWidth X x y
  have hs := sumGatesBound bits _ bound
  have hl := sumWidth bits _ bound
  have len : bits.length = vertexCount X := by simp [bits,verticesLength]
  rw [len] at hs hl
  change sumGates bits + addGates (max 1 (sum bits).length) ≤ _
  rw [addGatesExact]
  omega

theorem thresholdGatesBound (X : Instance) : thresholdGates X ≤ 40*(thresholdWidth X+1) := by
  have h := mulGatesBound 3 X.m
  unfold thresholdGates thresholdWidth
  rw [addGatesExact,addGatesExact]
  omega

theorem reductionGatesBound (X : Instance) :
    reductionGates X ≤ arithmeticBudget (vertexCount X) (edgeCount X) (thresholdWidth X) := by
  let v := vertexCount X
  let e := edgeCount X
  let scan := scanBound e v
  let add := 5*v*(1+e+v)+5*(1+e+v)
  have scanRow (x : Vert X) : ((vertices X).map fun y => 2 * scanGates X x y).sum ≤ v*(2*scan) := by
    simpa only [verticesLength] using sumEach (vertices X) (fun y => 2 * scanGates X x y) (2*scan)
      (fun y _ => Nat.mul_le_mul_left 2 (weightGates X x y))
  have all := sumEach (vertices X)
    (fun x => ((vertices X).map fun y => 2 * scanGates X x y).sum + rowAdditionGates X x) (v*(2*scan)+add)
    (fun x _ => Nat.add_le_add (scanRow x) (rowAdditionBound X x))
  have out := Nat.add_le_add all (thresholdGatesBound X)
  rw [verticesLength,Nat.mul_add] at out
  have ae : v*(v*(2*scan)) = 2*v*v*scan := by ac_rfl
  rw [ae] at out
  exact out

/-- Uniform schedule for the serialized implementation.
The first term charges the two header scans, the three label reads per
row, and the nine distinctness comparisons per row. The second charges
vertex/edge enumeration, identifier lookups, encoding and output writes.
The last term charges the Boolean arithmetic. Indexed accesses may be
implemented by scans. Each charged field or index operation is padded
to the displayed square bound on bit operations. -/
def scheduledWork (inputLength v e w bytes gates : Nat) :=
  32*(inputLength+1)*(inputLength+1)^2 +
    (v+e+bytes+2*v*v*(e+1)+1) * (inputLength+v+e+w+1)^2 + gates

/-- Invalid inputs use only the parsing schedule. -/
def runWork (s : Bits) : Nat :=
  match parse s with
  | none => 32*(s.length+1)*(s.length+1)^2
  | some X => scheduledWork s.length (vertexCount X) (edgeCount X) (thresholdWidth X)
      (wireOutput (build X)).length (reductionGates X)

def polynomialWireBound (l : Nat) :=
  6*l + 2*(12*l+5) + 2 + (6*l)*((6*l)*(2*(18*l+2)+1))

def polynomialGateBound (l : Nat) :=
  arithmeticBudget (6*l) (12*l) (12*l+5)

def polynomialWorkBound (l : Nat) :=
  scheduledWork l (6*l) (12*l) (12*l+5) (polynomialWireBound l) (polynomialGateBound l)

private theorem dimensionBounds {s : Bits} {X : Instance} (ok : parse s = some X) :
    vertexCount X ≤ 6*s.length ∧ edgeCount X ≤ 12*s.length ∧ thresholdWidth X ≤ 12*s.length+5 := by
  have h := parsedCounts ok
  unfold thresholdWidth vertexCount edgeCount
  omega

theorem outputPolynomial {s t : Bits} (h : wireRun s = some t) : t.length ≤ polynomialWireBound s.length := by
  unfold wireRun run at h
  cases ok : parse s with
  | none => simp [ok] at h
  | some X =>
    simp [ok] at h
    subst t
    obtain ⟨v,e,w⟩ := dimensionBounds ok
    have entry : entryWidth X ≤ 18*s.length+2 := by unfold entryWidth; omega
    apply Nat.le_trans (wireSize X)
    unfold wireSizeBound polynomialWireBound
    exact Nat.add_le_add (by omega)
      (Nat.mul_le_mul v (Nat.mul_le_mul v (by omega)))

private theorem arithmeticMono {v e w V E W : Nat} (hv : v ≤ V) (he : e ≤ E) (hw : w ≤ W) :
    arithmeticBudget v e w ≤ arithmeticBudget V E W := by
  have hscan : scanBound e v ≤ scanBound E V := by
    unfold scanBound
    exact Nat.add_le_add (Nat.mul_le_mul he (by omega))
      (Nat.mul_le_mul (by omega) (by omega))
  have hsum : 1+e+v ≤ 1+E+V := by omega
  unfold arithmeticBudget
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hv) hscan
    · exact Nat.mul_le_mul hv (Nat.add_le_add (Nat.mul_le_mul (by omega) hsum) (by omega))
  · omega

theorem polynomialWork (s : Bits) : runWork s ≤ polynomialWorkBound s.length := by
  unfold runWork polynomialWorkBound
  cases ok : parse s with
  | none => simp only [scheduledWork]; omega
  | some X =>
    obtain ⟨v,e,w⟩ := dimensionBounds ok
    have out := outputPolynomial (s := s) (t := wireOutput (build X)) (by simp [wireRun,run,ok])
    have gates := Nat.le_trans (reductionGatesBound X) (arithmeticMono v e w)
    have scans : 2*vertexCount X*vertexCount X*(edgeCount X+1) ≤
        2*(6*s.length)*(6*s.length)*(12*s.length+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) v) (by omega)
    unfold scheduledWork
    apply Nat.add_le_add _ gates
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem serializedReduction (s : Bits) :
    (SourceYes s ↔ TargetYes (reduce s)) ∧ (reduce s).length ≤ polynomialWireBound s.length ∧
      runWork s ≤ polynomialWorkBound s.length := by
  refine ⟨reductionCorrect s,?_,polynomialWork s⟩
  unfold reduce
  cases h : wireRun s with
  | none => simp
  | some t => exact outputPolynomial h


/-- The promise concerns cone membership regardless of the budget. -/
theorem serializedPromise {s : Bits} {X : Instance} (ok : parse s = some X) :
    decodeOutput (reduce s) = some (build X) ∧
      Verifier.Feasible (fun i j => val ((build X).binaryEntry i j)) (vertexCount X + edgeCount X) := by
  simpa [reduce,wireRun,run,ok,decodeWire] using validTarget X

end Jogo.Serialized
