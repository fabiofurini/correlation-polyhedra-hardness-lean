import RelatedPolyhedraNP

/-! # Corollary 2.9, first claim: hardness of membership in the Boolean quadric polytope

The paper derives the first claim of Corollary 2.9 (membership in the Boolean quadric
polytope is NP-hard) from the NP-hardness of membership in `COR_poly(n)` (Problem 3,
Pitowsky), which is external and not formalized. Theorem 2.6 (Problem 4, `ρ` part of the
input) gives a self-contained alternative: its output is a rational matrix `Γ/ρ` and the
Clique instance is a yes-instance iff `Γ/ρ ∈ COR_poly`. This file composes that reduction
with the coordinate map of Corollary 2.9 (`BQP.bqpIff`).

`BQP.Feasible` is stated for points indexed by `Fin n`, while Theorem 2.6 produces a
matrix indexed by `Vertex m p = Fin m ⊕ Fin p` (graph vertices, then edges). The output is
relabelled by the explicit equivalence `finSumFinEquiv : Fin m ⊕ Fin p ≃ Fin (m + p)`
(`inl i ↦ i`, `inr e ↦ m + e`); `Polytope.feasible_reindex` shows that relabelling the
index set does not change membership or the number of generators.

* `Polytope.feasible_reindex`: `Polytope.Feasible` is invariant under relabelling.
* `RelatedNP.bqpReindex`: any symmetric matrix on a finite type, relabelled to `Fin N`,
  lies in `COR_poly` with at most `q` generators iff its BQP coordinates lie in the
  Boolean quadric polytope with at most `q` vertices.
* `RelatedNP.corPolyCliqueFin`: Clique ⇔ `COR_poly` membership of the relabelled
  Theorem 2.6 matrix (Problem 3 for instances produced from Clique).
* `RelatedNP.bqpClique`: Clique ⇔ membership in the Boolean quadric polytope of the
  coordinate image of the relabelled Theorem 2.6 matrix.
-/

namespace Jogo.Polytope
open JogoDegree

/-- Relabel the support of a term along `f : W → V`. -/
def Term.comap (f : W → V) (t : Term V) : Term W := ⟨⟨fun w => t.member (f w), t.weight⟩, t.positive⟩

theorem feasible_comap (e : V ≃ W) {A : W → W → Nat} {B q : Nat} (h : Feasible A B q) :
    Feasible (fun i j => A (e i) (e j)) B q := by
  obtain ⟨hB, d, ts, hd, hq, hm, eqn⟩ := h
  refine ⟨hB, d, ts.map (Term.comap e), hd, by simpa using hq, ?_, fun i j => ?_⟩
  · rw [Maps.total_map]; exact hm
  · rw [Maps.total_map]; exact eqn (e i) (e j)

/-- Membership in `COR_poly` with at most `q` generators does not depend on the labels of
the rows and columns. -/
theorem feasible_reindex (e : V ≃ W) (A : V → V → Nat) (B q : Nat) :
    Feasible A B q ↔ Feasible (fun i j => A (e.symm i) (e.symm j)) B q := by
  constructor
  · exact feasible_comap e.symm
  · intro h
    simpa using feasible_comap e h

end Jogo.Polytope

namespace Jogo.RelatedNP

/-- Corollary 2.9 on an arbitrary finite index type: relabel to `Fin N` along `e`, then
apply the coordinate map. -/
theorem bqpReindex {V : Type} {N : Nat} (e : V ≃ Fin N) (A : V → V → Nat)
    (symm : ∀ i j, A i j = A j i) (B q : Nat) :
    Polytope.Feasible A B q ↔
      BQP.Feasible (BQP.coordX (fun i j => (A (e.symm i) (e.symm j) : Int)))
        (BQP.coordY (fun i j => (A (e.symm i) (e.symm j) : Int))) B q :=
  (Polytope.feasible_reindex e A B q).trans (BQP.bqpIff _ (fun _ _ => symm _ _) B q)

/-- Problem 4 (Theorem 2.6, `ρ = 2|E|+(s-1)` part of the input) read as membership in
`COR_poly`: the Clique instance `(a, r+1)` is a yes-instance iff the relabelled output
matrix divided by `ρ` lies in `COR_poly(s·r + |E|)`. -/
theorem corPolyCliqueFin {s : Nat} (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r) (hs : 1 < s) :
    let b := FCC.indexedProduct a r
    let G := GaugeGraph.ofAdj b
    let A : Fin (s*r + GaugeGraph.edgeNumber b) → Fin (s*r + GaugeGraph.edgeNumber b) → Nat :=
      fun i j => GaugeGraph.matrix G (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    FCC.CliqueOfSize a (r+1) ↔ ∃ q, Polytope.Feasible A (2*GaugeGraph.edgeNumber b+(s-1)) q := by
  dsimp only
  exact (GaugeGraph.cliqueIffScaled a sym diag r hr hs).1.trans
    (exists_congr fun q => Polytope.feasible_reindex finSumFinEquiv _ _ q)

/-- Corollary 2.9, first claim, from Problem 4 (Theorem 2.6) and Clique: the Clique
instance `(a, r+1)` is a yes-instance iff the rational point `(x,y)/ρ`, where `(x,y)` are
the Boolean quadric coordinates (`x_i = Γ_ii`, `y_ij = Γ_ij`, `i < j`) of the relabelled
output matrix `Γ` of Theorem 2.6 and `ρ = 2|E|+(s-1)`, lies in the Boolean quadric
polytope. -/
theorem bqpClique {s : Nat} (a : Fin s → Fin s → Bool) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = false) (r : Nat) (hr : 0 < r) (hs : 1 < s) :
    let b := FCC.indexedProduct a r
    let G := GaugeGraph.ofAdj b
    let A : Fin (s*r + GaugeGraph.edgeNumber b) → Fin (s*r + GaugeGraph.edgeNumber b) → Nat :=
      fun i j => GaugeGraph.matrix G (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    FCC.CliqueOfSize a (r+1) ↔
      ∃ q, BQP.Feasible (BQP.coordX (fun i j => (A i j : Int)))
        (BQP.coordY (fun i j => (A i j : Int))) (2*GaugeGraph.edgeNumber b+(s-1)) q := by
  dsimp only
  obtain ⟨h, q0, cone⟩ := GaugeGraph.cliqueIffScaled a sym diag r hr hs
  exact h.trans (exists_congr fun q => bqpReindex finSumFinEquiv _ (coneSymm _ q0 cone) _ q)

end Jogo.RelatedNP
