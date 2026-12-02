import GaugeCertificate
import SerializedCertificate
import CutPolyhedra

/-! # Corollaries 2.9 and 2.10: NP membership and hardness compositions

The transport theorems `BQP.bqpInverse`, `Cut.polyInverse` and
`Cut.coneInverse` hold for every rational input point. Composing them with
the short certificate theorems of Theorems 2.2, 2.6 and 2.7 gives, for an
arbitrary rational point of the Boolean quadric polytope or of the cut
polyhedra, a membership test consisting of an entrywise sign check of the
preimage and a polynomial-size certificate accepted by the existing binary
checker. The preimage matrix is computed from the input and written in fixed
width by `enc`.

Bit bounds: input entries and denominators of magnitude at most `2^b`. The
BQP preimage copies input entries, so the bound stays `b`. The inverse
covariance map `psi2` doubles the denominator and its entries are
`2z_{0i}` or `z_{0i}+z_{0j}-z_{ij}`, so the bound becomes `b+2`. For
`ρ·CUT_poly` with `ρ = r/s`, the scaled point has numerators `s·z` and
denominator `D·r`, so the bound becomes `2b+2`. -/

namespace Jogo.RelatedNP
open Jogo.Binary

/-! ## Fixed-width encoding of the computed preimage -/

/-- Write the nonnegative part of an integer in `b+1` bits. -/
def enc (b : Nat) (x : Int) : Bits := Jogo.Serialized.encode x.toNat (b+1)

@[simp] theorem encLength (b : Nat) (x : Int) : (enc b x).length = b+1 := by
  simp [enc]

theorem encVal (b : Nat) (x : Int) (h : x ≤ 2^b) : val (enc b x) = x.toNat := by
  apply Jogo.Serialized.encodeValue
  have : x.toNat ≤ 2^b := Int.toNat_le.mpr (by exact_mod_cast h)
  rw [Nat.pow_succ]; have := Nat.two_pow_pos b; omega

theorem encSmall (b : Nat) (x : Int) (h : x ≤ 2^b) : val (enc b x) ≤ 2^b := by
  rw [encVal b x h]
  exact Int.toNat_le.mpr (by exact_mod_cast h)

theorem encNat (b B : Nat) (h : B ≤ 2^b) : val (enc b B) = B := by
  rw [encVal b B (by exact_mod_cast h)]; simp

/-! ## Corollary 2.9: the Boolean quadric polytope -/

/-- Numerators of the symmetric preimage `Γ` of `(x,y)/B`, over the denominator `B`. -/
def bqpMatrix (b : Nat) (x : Fin n → Int) (y : Fin n → Fin n → Int) (i j : Fin n) : Bits :=
  enc b (BQP.coordInv x y i j)

theorem coordInv_le (b : Nat) (x : Fin n → Int) (y : Fin n → Fin n → Int)
    (smallX : ∀ i, |x i| ≤ 2^b) (smallY : ∀ i j, i < j → |y i j| ≤ 2^b) (i j : Fin n) :
    BQP.coordInv x y i j ≤ 2^b := by
  unfold BQP.coordInv
  split
  · exact (abs_le.mp (smallX i)).2
  · rename_i h1
    split
    · rename_i h2; exact (abs_le.mp (smallY i j h2)).2
    · rename_i h2
      exact (abs_le.mp (smallY j i (lt_of_le_of_ne (not_lt.mp h2) (fun e => h1 e.symm)))).2

theorem bqpMatrixVal (b : Nat) (x : Fin n → Int) (y : Fin n → Fin n → Int)
    (smallX : ∀ i, |x i| ≤ 2^b) (smallY : ∀ i j, i < j → |y i j| ≤ 2^b) :
    (fun i j => val (bqpMatrix b x y i j)) = fun i j => (BQP.coordInv x y i j).toNat := by
  funext i j; exact encVal b _ (coordInv_le b x y smallX smallY i j)

/-- Corollary 2.9, NP side of the Carathéodory version: a rational point
`(x,y)/B` is a convex combination of at most `q` BQP vertices iff the
preimage is entrywise nonnegative and the checker of Theorem 2.7 accepts a
certificate of polynomial size. -/
theorem bqpCertificate (x : Fin n → Int) (y : Fin n → Fin n → Int) (B q b : Nat)
    (hB : 0 < B) (smallB : B ≤ 2^b)
    (smallX : ∀ i, |x i| ≤ 2^b) (smallY : ∀ i j, i < j → |y i j| ≤ 2^b) :
    BQP.Feasible x y B q ↔
      (∀ i j, 0 ≤ BQP.coordInv x y i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (bqpMatrix b x y) (enc b B)) q d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have hBv := encNat b B smallB
  have C := Polytope.shortConvexCertificate (bqpMatrix b x y) (enc b B) q b (by rw [hBv]; exact hB)
    (by rw [hBv]; exact smallB) (fun i j => encSmall b _ (coordInv_le b x y smallX smallY i j))
  rw [bqpMatrixVal b x y smallX smallY, hBv] at C
  rw [BQP.bqpInverse]
  exact and_congr_right fun _ => C

/-- Corollary 2.9, NP side of membership: `(x,y)/B` lies in the Boolean
quadric polytope iff the preimage is nonnegative and the gauge checker of
Theorem 2.6 accepts a certificate of polynomial size. -/
theorem bqpMembershipCertificate (x : Fin n → Int) (y : Fin n → Fin n → Int) (B b : Nat)
    (hB : 0 < B) (smallB : B ≤ 2^b)
    (smallX : ∀ i, |x i| ≤ 2^b) (smallY : ∀ i j, i < j → |y i j| ≤ 2^b) :
    (∃ q, BQP.Feasible x y B q) ↔
      (∀ i j, 0 ≤ BQP.coordInv x y i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (bqpMatrix b x y) (enc b B)) ((n+1)*(n+1)) d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+b)*r+1
          w+r*((n+1)+w) := by
  have hBv := encNat b B smallB
  have G := Gauge.shortGaugeCertificate (bqpMatrix b x y) (enc b B) b (by rw [hBv]; exact hB)
    (by rw [hBv]; exact smallB) (fun i j => encSmall b _ (coordInv_le b x y smallX smallY i j))
  rw [bqpMatrixVal b x y smallX smallY, hBv, Gauge.polyEquivalence _ _ hB] at G
  rw [exists_congr fun q => BQP.bqpInverse x y B q, exists_and_left]
  exact and_congr_right fun _ => G

/-! ## Corollary 2.10: the cut polytope and the cut cone -/

/-- Numerators of `2·Φ⁻¹(z)`, i.e. of the preimage of `z/B` over the denominator `2B`. -/
def cutMatrix (b : Nat) (z : Option (Fin n) → Option (Fin n) → Int) (i j : Fin n) : Bits :=
  enc (b+2) (Cut.psi2 z i j)

theorem psi2_le (b : Nat) (z : Option (Fin n) → Option (Fin n) → Int)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) (i j : Fin n) :
    Cut.psi2 z i j ≤ 2^(b+2) := by
  have e : (2:Int)^(b+2) = 4 * 2^b := by rw [pow_succ, pow_succ]; ring
  have p : (0:Int) ≤ 2^b := by positivity
  have root (k : Fin n) := abs_le.mp (smallZ none (some k) (by simp))
  unfold Cut.psi2
  split
  · have := root i; rw [e]; linarith
  · rename_i hij
    have := root i; have := root j
    have := abs_le.mp (smallZ (some i) (some j) (by simpa using hij))
    rw [e]; linarith

theorem cutMatrixVal (b : Nat) (z : Option (Fin n) → Option (Fin n) → Int)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    (fun i j => val (cutMatrix b z i j)) = fun i j => (Cut.psi2 z i j).toNat := by
  funext i j; exact encVal (b+2) _ (psi2_le b z smallZ i j)

theorem doubleSmall (b B : Nat) (h : B ≤ 2^b) : 2*B ≤ 2^(b+2) := by
  rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- Corollary 2.10, NP side of the Carathéodory version for `CUT_poly(n+1)`. -/
theorem cutPolyCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (B q b : Nat) (hB : 0 < B) (smallB : B ≤ 2^b)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    Cut.PolyFeasible z B q ↔
      (∀ i j, 0 ≤ Cut.psi2 z i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (cutMatrix b z) (enc (b+2) (2*B))) q d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+(b+2))*r+1
          w+r*((n+1)+w) := by
  have hBv : val (enc (b+2) (2*(B:Int))) = 2*B := by
    simpa using encNat (b+2) (2*B) (doubleSmall b B smallB)
  have C := Polytope.shortConvexCertificate (cutMatrix b z) (enc (b+2) (2*B)) q (b+2)
    (by rw [hBv]; omega) (by rw [hBv]; exact doubleSmall b B smallB)
    (fun i j => encSmall (b+2) _ (psi2_le b z smallZ i j))
  rw [cutMatrixVal b z smallZ, hBv] at C
  rw [Cut.polyInverse z symm]
  exact and_congr_right fun _ => C

/-- Corollary 2.10, NP side of membership in `CUT_poly(n+1)`. -/
theorem cutPolyMembershipCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (B b : Nat) (hB : 0 < B) (smallB : B ≤ 2^b)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    (∃ q, Cut.PolyFeasible z B q) ↔
      (∀ i j, 0 ≤ Cut.psi2 z i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (cutMatrix b z) (enc (b+2) (2*B))) ((n+1)*(n+1)) d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+(b+2))*r+1
          w+r*((n+1)+w) := by
  have hBv : val (enc (b+2) (2*(B:Int))) = 2*B := by
    simpa using encNat (b+2) (2*B) (doubleSmall b B smallB)
  have G := Gauge.shortGaugeCertificate (cutMatrix b z) (enc (b+2) (2*B)) (b+2)
    (by rw [hBv]; omega) (by rw [hBv]; exact doubleSmall b B smallB)
    (fun i j => encSmall (b+2) _ (psi2_le b z smallZ i j))
  rw [cutMatrixVal b z smallZ, hBv, Gauge.polyEquivalence _ _ (by omega)] at G
  rw [exists_congr fun q => Cut.polyInverse z symm B q, exists_and_left]
  exact and_congr_right fun _ => G

/-- Corollary 2.10, NP side of the Carathéodory version for `CUT_cone(n+1)`:
conic combination of at most `q` nonzero cut vectors. -/
theorem cutConeCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (q b : Nat) (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    Cut.ConeFeasible z q ↔
      (∀ i j, 0 ≤ Cut.psi2 z i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term n)),
        check (cutMatrix b z) q d ts = true ∧
        d.length + (ts.map (fun t => n + t.coefficient.length)).sum ≤
          let w := (n*n+(b+2))*(n*n)+1
          w + (n*n)*(n+w) := by
  have C := feasibleIffShortBinary (cutMatrix b z) q (b+2)
    (fun i j => encSmall (b+2) _ (psi2_le b z smallZ i j))
  rw [cutMatrixVal b z smallZ] at C
  rw [Cut.coneInverse z symm]
  exact and_congr_right fun _ => C

/-- Corollary 2.10, NP side of membership in `CUT_cone(n+1)`. -/
theorem cutConeMembershipCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (b : Nat) (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    (∃ q, Cut.ConeFeasible z q) ↔
      (∀ i j, 0 ≤ Cut.psi2 z i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term n)),
        check (cutMatrix b z) (n*n) d ts = true ∧
        d.length + (ts.map (fun t => n + t.coefficient.length)).sum ≤
          let w := (n*n+(b+2))*(n*n)+1
          w + (n*n)*(n+w) := by
  have C := FCC.coneShortCheck (cutMatrix b z) (b+2)
    (fun i j => encSmall (b+2) _ (psi2_le b z smallZ i j))
  rw [cutMatrixVal b z smallZ] at C
  rw [exists_congr fun q => Cut.coneInverse z symm q, exists_and_left]
  exact and_congr_right fun _ => C

/-! ## Corollary 2.10: scaled cut polytopes `ρ·CUT_poly(n+1)`, `ρ = r/s` -/

theorem scaledSmall (b s : Nat) (z : Option (Fin n) → Option (Fin n) → Int)
    (smallS : s ≤ 2^b) (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    ∀ u v, u ≠ v → |(s : Int) * z u v| ≤ 2^(2*b) := by
  intro u v huv
  rw [abs_mul, Nat.abs_cast, two_mul, pow_add]
  exact mul_le_mul (by exact_mod_cast smallS) (smallZ u v huv) (abs_nonneg _) (by positivity)

theorem scaledSymm (s : Nat) (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) : ∀ u v, (s : Int) * z u v = (s : Int) * z v u := by
  intro u v; rw [symm]

/-- Corollary 2.10, NP side of membership in `ρ·CUT_poly(n+1)`: the point
`z/D` with `ρ = r/s`. All of `z`, `D`, `r`, `s` have magnitude at most `2^b`. -/
theorem scaledMembershipCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (D r s b : Nat) (hD : 0 < D) (hr : 0 < r)
    (smallD : D ≤ 2^b) (smallR : r ≤ 2^b) (smallS : s ≤ 2^b)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    (∃ q, Cut.ScaledFeasible z D r s q) ↔
      (∀ i j, 0 ≤ Cut.psi2 (fun u v => (s : Int) * z u v) i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (cutMatrix (2*b) (fun u v => (s : Int) * z u v))
          (enc (2*b+2) (2*((D*r : Nat) : Int)))) ((n+1)*(n+1)) d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+(2*b+2))*r+1
          w+r*((n+1)+w) := by
  unfold Cut.ScaledFeasible
  exact cutPolyMembershipCertificate _ (scaledSymm s z symm) (D*r) (2*b) (Nat.mul_pos hD hr)
    (by rw [two_mul, Nat.pow_add]; exact Nat.mul_le_mul smallD smallR)
    (scaledSmall b s z smallS smallZ)

/-- Carathéodory version for `ρ·CUT_poly(n+1)` (at most `q` cut vectors). -/
theorem scaledCertificate (z : Option (Fin n) → Option (Fin n) → Int)
    (symm : ∀ u v, z u v = z v u) (D r s q b : Nat) (hD : 0 < D) (hr : 0 < r)
    (smallD : D ≤ 2^b) (smallR : r ≤ 2^b) (smallS : s ≤ 2^b)
    (smallZ : ∀ u v, u ≠ v → |z u v| ≤ 2^b) :
    Cut.ScaledFeasible z D r s q ↔
      (∀ i j, 0 ≤ Cut.psi2 (fun u v => (s : Int) * z u v) i j) ∧
      ∃ (d : Bits) (ts : List (Binary.Term (n+1))),
        check (Polytope.binaryAugmented (cutMatrix (2*b) (fun u v => (s : Int) * z u v))
          (enc (2*b+2) (2*((D*r : Nat) : Int)))) q d ts = true ∧
        d.length + (ts.map (fun t => (n+1)+t.coefficient.length)).sum ≤
          let r := (n+1)*(n+1)
          let w := (r+(2*b+2))*r+1
          w+r*((n+1)+w) := by
  unfold Cut.ScaledFeasible
  exact cutPolyCertificate _ (scaledSymm s z symm) (D*r) q (2*b) (Nat.mul_pos hD hr)
    (by rw [two_mul, Nat.pow_add]; exact Nat.mul_le_mul smallD smallR)
    (scaledSmall b s z smallS smallZ)

/-! ## Hardness side: the forward maps composed with the reductions -/

/-- A matrix in the correlation cone is symmetric. -/
theorem coneSymm {V : Type} (A : V → V → Nat) (q : Nat) (h : Verifier.Feasible A q) (i j : V) :
    A i j = A j i := by
  obtain ⟨d, gs, hd, _, eqn⟩ := h
  have e : JogoDegree.total gs (fun g => g.value i j) = JogoDegree.total gs (fun g => g.value j i) :=
    Maps.total_congr gs _ _ fun g => by unfold Generator.value; rw [Bool.and_comm]
  rw [eqn i j, eqn j i] at e
  exact Nat.eq_of_mul_eq_mul_left hd e

/-- Problem 1 (fractional clique cover, Theorem 2.3) to membership in `CUT_cone`. -/
theorem cutConeFCC (m t : Nat) (adj : Fin m → Fin m → Bool) (sym : ∀ i j, adj i j = adj j i) :
    FCC.Cover adj t ↔ ∃ q, Cut.ConeFeasible (Cut.natPhi (FCC.coneMatrix m t adj)) q :=
  (FCC.structuredReduction m t adj sym).trans (Cut.coneMembership _)

/-- Problem 2 (Theorem 2.5) to the cut cone: the serialized X3C instance is a
yes-instance iff `Φ` of the output matrix is a conic combination of at most
`q` nonzero cut vectors; `Φ` of the output always lies in `CUT_cone`. -/
theorem cutConeX3C {s : Bits} {X : Jogo.Serialized.Instance} (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    (Jogo.Serialized.SourceYes s ↔
      Cut.ConeFeasible (Cut.natPhi (fun i j => val (o.binaryEntry i j))) (val o.threshold)) ∧
    Cut.ConeFeasible (Cut.natPhi (fun i j => val (o.binaryEntry i j)))
      (Jogo.Serialized.vertexCount X + Jogo.Serialized.edgeCount X) := by
  dsimp only
  have dec := Jogo.Serialized.serializedPromise ok
  have h : Jogo.Serialized.SourceYes s ↔ (Jogo.Serialized.build X).Yes := by
    simpa [Jogo.Serialized.TargetYes, dec.1] using Jogo.Serialized.reductionCorrect s
  exact ⟨h.trans (Cut.coneIff _ _), (Cut.coneIff _ _).mp dec.2⟩

/-- Problem 5 (Theorem 2.7) to `CUT_poly`: Carathéodory number, with promise. -/
theorem cutPolyX3C {s : Bits} {X : Jogo.Serialized.Instance} (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    let B := Polytope.denominator o.binaryEntry [true]
    let q := plus o.threshold [true]
    (Jogo.Serialized.SourceYes s ↔
      Cut.PolyFeasible (Cut.natPhi (fun i j => val (o.binaryEntry i j))) (val B) (val q)) ∧
    Cut.PolyFeasible (Cut.natPhi (fun i j => val (o.binaryEntry i j))) (val B)
      (Jogo.Serialized.vertexCount X + Jogo.Serialized.edgeCount X + 1) := by
  dsimp only
  have h := Polytope.serializedX3C ok
  exact ⟨h.1.trans (Cut.polyIff _ _ _), (Cut.polyIff _ _ _).mp h.2⟩

/-- Problem 5 (Theorem 2.7) to the Boolean quadric polytope: Carathéodory
number, with promise. The output matrix is symmetric by its cone promise. -/
theorem bqpX3C {s : Bits} {X : Jogo.Serialized.Instance} (ok : Jogo.Serialized.parse s = some X) :
    let o := Jogo.Serialized.build X
    let A := fun i j => val (o.binaryEntry i j)
    let B := Polytope.denominator o.binaryEntry [true]
    let q := plus o.threshold [true]
    (Jogo.Serialized.SourceYes s ↔
      BQP.Feasible (BQP.coordX (fun i j => (A i j : Int))) (BQP.coordY (fun i j => (A i j : Int)))
        (val B) (val q)) ∧
    BQP.Feasible (BQP.coordX (fun i j => (A i j : Int))) (BQP.coordY (fun i j => (A i j : Int)))
      (val B) (Jogo.Serialized.vertexCount X + Jogo.Serialized.edgeCount X + 1) := by
  dsimp only
  have symm := coneSymm _ _ (Jogo.Serialized.serializedPromise ok).2
  have h := Polytope.serializedX3C ok
  exact ⟨h.1.trans (BQP.bqpIff _ symm _ _), (BQP.bqpIff _ symm _ _).mp h.2⟩

/-- Problem 4 (Theorem 2.6, threshold part of the input) to membership in
`CUT_poly`: the scaled clique instance as a cut polytope membership query. -/
theorem cutPolyClique {s : Nat} (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r) (hs : 1 < s) :
    let b := FCC.indexedProduct a r
    let G := GaugeGraph.ofAdj b
    FCC.CliqueOfSize a (r+1) ↔
      ∃ q, Cut.PolyFeasible (Cut.natPhi (GaugeGraph.matrix G))
        (2*GaugeGraph.edgeNumber b+(s-1)) q :=
  (GaugeGraph.cliqueIffScaled a sym diag r hr hs).1.trans (Cut.polyMembership _ _)

/-- Problem 4 (Theorem 2.6, fixed `ρ = P/Q`) to membership in `ρ·CUT_poly`. -/
theorem scaledCutClique {s : Nat} (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r P Q : Nat) (hr : 0 < r) (hs : 1 < s)
    (hP : 0 < P) (hQ : 0 < Q) :
    let b := FCC.indexedProduct a r
    let G := GaugeGraph.ofAdj b
    FCC.CliqueOfSize a (r+1) ↔
      ∃ k, Cut.ScaledFeasible (Cut.natPhi (fun i j => P*GaugeGraph.matrix G i j))
        (Q*(2*GaugeGraph.edgeNumber b+(s-1))) P Q k := by
  dsimp only
  refine (GaugeGraph.cliqueIffFixed a sym diag r P Q hr hs hP hQ).1.trans ?_
  rw [← Cut.scaledMembership]
  constructor
  · rintro ⟨_, _, _, h⟩; exact h
  · intro h; exact ⟨Nat.mul_pos hQ (by omega), hP, hQ, h⟩

end Jogo.RelatedNP
