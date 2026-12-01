# Formalization details

This document describes, result by result, how the paper is represented in Lean and what each module proves. For installation and the verification procedure see [README.md](README.md). Theorem numbers are those of the paper.

## Theorem 2.5: the EWCD reduction in Section 2.2

The standard-library project checks the mathematical reduction underlying Theorem 2.5.

| Result | Lean theorem |
| --- | --- |
| Weighted-degree double count | JogoDegree.weightedDegree |
| Off-diagonal equations force every positive nonsingleton support to be a clique | Jogo.extractCliques |
| Every vertex forces a positive singleton coefficient | Jogo.thresholdLowerBound (and its proof) |
| Decomposition into arbitrary generators meets the target budget iff EWCD meets the source budget | Jogo.reduction |
| Every edge-list input yields a feasible matrix using at most n + number of edges generators | Jogo.rawPromise |
| Exact shift of the minimum support by n | Jogo.rawOptimum |
| Dense target matrix and bound on diagonal numerators | Jogo.targetEntry, Jogo.diagonalBound |

A finite vertex type is presented with a duplicate-free, exhaustive list. The edge matrix stores zero on nonedges. A generator has a nonempty Boolean support and a positive weight. RawCone starts from arbitrary lists of these generators. The proof splits off singleton supports, combines their coefficients, and counts the surviving singletons. Repeated nonsingletons are permitted on both sides; a list budget counts every occurrence.

The input uses integer numerators over a positive common denominator B. Each certificate existentially chooses a further positive denominator d. Thus an input weight w/B has numerator d*w in certificate units. Rational-to-common-denominator conversion is part of the mathematical interpretation of this representation. In the optimality statement, Minimum means that the threshold is attained and is no larger than any feasible threshold.

The construction computes one row sum per vertex and writes the dense matrix. The checked bound for each diagonal numerator is B + nM, where M bounds all input numerators. The later modules establish the X3C equivalence and certificate bit bounds.

A clean build checks all four modules. The main equivalence and minimum theorem use only Lean's standard propext, Classical.choice and Quot.sound axioms.

## Appendix A and certificate verification

Gadget.modes verifies the selected and idle decompositions against the twelve private and three shared edges. Gadget.localFacts checks every nine-bit support using kernel reduction. GadgetBudget.lean proves sixRequired and sevenRequired for arbitrary positive weighted local rows. The latter uses both the busy edge and the residual edge equations. Gadget.saturation proves the final arithmetic implication of the two global counting inequalities.

Verifier.correctness proves that the executable Boolean verifier accepts exactly those nonnegative integer-numerator matrices admitting a conic certificate within the support budget, with an existential common denominator. It applies to arbitrary target matrices in that representation.


## Global counting and binary arithmetic

GadgetGraph defines the glued graph for an arbitrary indexed family of triples. It proves injectivity of each gadget embedding, confinement of every clique containing a private vertex to its gadget, and classification of public-only nonsingleton cliques as single element edges. GlobalCover.partitionFromBlocks extracts an exact cover as a list permutation from grouped local certificates. Its explicit premises include the local edge equations, element coverage and the budget after grouping.

DeterminantBits.detMagnitude bounds a Laplace expansion on an r-by-r integer matrix by 2^((s+b)*r) when r ≤ 2^s and entries have magnitude at most 2^b. BinaryArithmetic proves exactness and output widths of a ripple-carry adder and a schoolbook multiplier on lists of bits.

## Forward implication from X3C

Assemble.exactCoverEdges proves that the global list of emitted edges is a permutation of all private gadget edges and all element edges. Forward.exactCoverToEWCD constructs unit-weight clique generators and checks every off-diagonal entry. Forward.exactCoverToCone composes this construction with the cone reduction and derives the number of selected triples from the universe size and the exact-cover hypothesis.

## Complete mathematical reduction from X3C

Inverse.exactCoverIffCone proves both directions from an arbitrary exact-cover-by-triples instance to the target correlation matrix. InverseEdges.unitEdge checks that different gadget or element edge identifiers never double-count the same unordered vertex pair. Projection.projectedRow restricts a positive global clique to a nine-bit local row. Assign.assign assigns every positive generator to its private owner or to an outside element edge while preserving its contributions. Inverse.ewcdToExactCover transports all weighted edge equations and the support budget into the block counting theorem.


## Short certificates and binary costs

The `certificates` subproject pins mathlib for the linear algebra. From that directory run `lake exe cache get` and `lake build`. The top-level project still uses Lean's standard library.

- `Jogo.independentSupport` eliminates a positive coefficient along any linear dependence of a minimum-support rational representation.
- `Jogo.existsNonsingularRows` extracts a square row minor of a matrix with independent columns.
- `Jogo.shortIntegerCertificate` applies Cramer's rule to the minor and preserves every equation of the original system.
- `Jogo.shortBinaryCertificate` connects the result to the actual Boolean verifier. Every feasible instance with entries of magnitude at most 2^b admits an accepted certificate with at most n² masks and common-denominator coefficient fields of width (n²+b)n²+1. `Jogo.binaryCertificatePayload` gives the total payload bound.
- `Jogo.Binary.checkSpec` proves that acceptance is equivalent to acceptance by the conic verifier on the decoded values. `verifierGatesBound` proves a polynomial fixed-width Boolean gate count for the arithmetic and validity checks. The budget comparison uses the known slot count and the separately supplied threshold.
- `Jogo.Binary.targetBitsSpec` and `targetGatesBound` check the dense matrix construction from a binary weight matrix and its gate count. `edgeListWeightSpec` and `edgeListWeightGatesBound` check unordered edge counting for binary endpoint fields, taking the stated vertex width to bound both endpoints of every comparison. `budgetBitsSpec` checks the composite reduction's threshold.

## Serialized reduction

`Jogo.Serialized.reduce` is one executable function from bitstrings to bitstrings. The X3C input format contains two unary counts terminated by zero, for one third of the universe size and the number of triples. Each triple then contains three fixed-width little-endian binary vertex labels. The width is the universe size. The output encodes the dimension, binary threshold and row-major matrix. Each binary field is preceded by its unary length. The common matrix denominator is one. A malformed source maps to the empty string, which the target parser rejects.

- `parseSerialize` proves that every indexed X3C instance round-trips. `decodeWire` proves the same for every output of the construction.
- `reductionCorrect` proves the YES equivalence directly on strings. The target language depends only on the decoded matrix and threshold. `serializedPromise` establishes cone membership for the image of every valid source, including NO instances.
- `serializedReduction` combines the decision equivalence with polynomial bounds in the input bit length on output size and on the scheduled bit-operation count. The schedule accounts for parsing, index and field operations, dense graph and matrix construction, threshold computation, and output writes. The Boolean arithmetic part is counted separately by `reductionGates` and bounded by `reductionGatesBound`.
- `Jogo.Serialized.reducedCertificate` in the certificate project connects the matrix emitted by the reduction to the verified binary certificate checker and its polynomial payload bound.

The cost model charges Boolean gates and padded field and index operations in an explicit uniform schedule. The formal result gives the bounds in this model. A simulation of the schedule by a particular machine, or a time theorem for the Lean evaluator, would require a separate semantics proof. X3C NP-completeness is the external starting result of the paper.

## Theorem 2.7: correlation polytope

For an input matrix A/D, the scaling in Theorem 2.7 is represented by keeping the numerator matrix A and replacing D by D + trace A.

- `Jogo.Polytope.manuscriptReduction` proves both implications at thresholds q and q+1. `zeroRequired` proves that every feasible convex certificate for the scaled matrix contains the empty support. `minimumShift` gives the exact difference in minimum support, including the zero matrix.
- `Jogo.Polytope.serializedX3C` composes the binary scaling with the serialized reduction and gives a convex decomposition for every valid source, including NO instances. `scalingGatesBound` and `denominatorWidth` bound the extra binary operations and the new denominator width.
- `Jogo.Polytope.augmentedEquivalence` adds a homogenizing vertex whose diagonal records the sum of coefficients. Its cross entries force that vertex into each positive support. This lets the convex checker reuse the conic verifier and the minimum-support and Cramer arguments. `shortConvexCertificate` proves the general polynomial payload bound. `serializedX3CCertificate` composes it with the hardness construction.

The cost statements use the same explicit binary operation model as the cone project. The common-denominator representation accommodates arbitrary nonnegative rational entries.

## Fractional Clique Cover and structured cone membership

- `Jogo.FCC.normalize` converts a fractional cover to exact coverage by splitting rows and removing a vertex from the excess part. Every other coverage and the budget are preserved. Empty rows can be discarded.
- `Jogo.FCC.cliqueIffProductCover` checks the Cartesian-product reduction in Proposition 2.2, including the layer-or-fiber classification and the lower bound on fractional cover mass.
- `Jogo.FCC.structuredReduction` checks the structured membership reduction in Theorem 2.3. The converse reads an exact cover from the entries incident to the new vertex. The forward proof uses residual edge masses and singleton corrections.
- `Jogo.FCC.structuredCliqueCheck` composes the two reductions with the short binary certificate theorem. `coneMatrixOffDiagonal` checks the 0–1 restriction and `structuredOutputSize` bounds the width of the dense output entries. The source hardness of Clique is the external starting result. These modules establish mathematical correctness and output and certificate sizes. They do not include a separate cost schedule for constructing this dense matrix.

## Theorem 2.6 and the gauge lemma

- `Jogo.Gauge.polyEquivalence` verifies that a conic decomposition of total mass at most B is equivalent to convex membership of A/B. The slack is represented by the empty support.
- `Jogo.GaugeGraph.exactCoverIffMass` verifies the gadget equations in both directions. Each auxiliary vertex contributes 2 to the mass budget. The remaining mass is the weight of an exact FCC. The forward proof uses the four coefficients from the paper for each edge.
- `Jogo.GaugeGraph.cliqueIffScaled` and `cliqueIffFixed` compose with Proposition 2.2 for the input-threshold and fixed positive rational threshold cases. Each construction preserves the cone promise on valid source instances. The variable case retains 0–1 off-diagonal entries. The entry and edge count bounds give polynomial output dimensions and encoding length for the Clique family with r+1 ≤ s.
- `Jogo.Gauge.shortGaugeCertificate` proves that scaled membership has a polynomial-size certificate accepted by the existing binary checker after homogenization.

### Executable construction and cost

`GaugeExecutable.lean` scans the upper triangle of a dense adjacency table and proves that every edge is enumerated exactly once. `matrixBitsSpec` relates the binary matrix entries to the gadget proof. `executableCliqueVariable` and `executableCliqueFixed` prove the decision equivalence and cone promise for the actual outputs. `dense` emits rows in vertex order, with the original vertices before the auxiliary vertices.

`cliqueWorkBound` proves a polynomial bound on the explicit schedule, including product-table construction, enumeration, index and field operations, and arithmetic on the binary matrix and threshold fields. The schedule assumes a dense source adjacency table and permits sequential access. `variablePayload` and `fixedPayload` bound the matrix payload. The model is the same kind of accounted bit-operation schedule as for Theorem 2.5. A machine-semantics simulation of the schedule remains separate.

## Theorem 2.1, Corollary 2.8 and FCC ∈ NP

These modules check the lifting map of Section 2.1 and its use for the normalized correlation polytope. They also check the NP membership argument for Fractional Clique Cover. `Lifting.lean` belongs to the standard-library project. `LiftingCertificate.lean` and `FCCMembership.lean` belong to the `certificates` subproject. Build from `certificates` with `lake build`.

### Representation

A rational matrix Γ is given as A/B with natural numerators A and a positive common denominator B. Then 𝓛(Γ) = (lift A B)/B. The matrix `Jogo.Lifting.lift A B` has the block A, the last column and last row diag A, and the corner B. The new vertex n+1 of the paper is `Fin.last n`. The lemmas `lift_block`, `lift_column`, `lift_row` and `lift_corner` state these four entry formulas, and `lift_symm` states that the map preserves symmetry.

- `Polytope.Feasible A B q` states that A/B is a convex combination of at most q correlation generators. The empty support is allowed.
- `Verifier.Feasible M q` states that M is a conic combination of at most q nonzero generators. Each certificate chooses its own denominator d. Cone membership is invariant under positive scaling (`Jogo.Lifting.coneScale`). Hence `Verifier.Feasible (lift A B) q` states that 𝓛(A/B) ∈ COR_cone(n+1) with at most q generators.
- `Jogo.Lifting.NFeasible M B q` is new. It states that M/B is a convex combination of at most q nonzero generators, that is, M/B ∈ nCOR_poly with at most q generators. Each coefficient is g.weight/(d·B).

A budget q counts list entries, so repeated supports count once per occurrence, as in the rest of the project. The membership versions quantify over q.

### Theorem 2.1 (thm:p1)

| Result | Lean theorem |
| --- | --- |
| Forward direction: 𝓛(Γ) = Σ p_S X_{S∪{n+1}} with the same coefficients | `Jogo.Lifting.liftDecomposition` |
| Converse argument: every positive generator for 𝓛(Γ) contains n+1 | `Jogo.Lifting.containsNew` |
| Converse argument: the coefficients sum to one (weights sum to d·B) | `Jogo.Lifting.massOne` |
| Converse argument: deleting n+1 gives a convex decomposition of Γ | `Jogo.Lifting.restrictDecomposition` |
| Γ ∈ COR_poly(n) with ≤ q generators ⇔ 𝓛(Γ) ∈ COR_cone(n+1) with ≤ q generators | `Jogo.Lifting.thm21Support` |
| Γ ∈ COR_poly(n) ⇔ 𝓛(Γ) ∈ COR_cone(n+1) | `Jogo.Lifting.thm21` |
| Agreement with the homogenization `Polytope.augmented` of Theorem 2.7, which puts the new vertex first | `Jogo.Lifting.liftAugmented`, `thm21ViaAugmented` |
| Problem 1 ∈ NP: membership iff the verified binary checker accepts a certificate with at most n² masks and polynomial payload | `Jogo.Lifting.problem1InNP` (restates `Jogo.FCC.coneShortCheck`) |
| The reduction composed with the checker: Γ ∈ COR_poly(n) iff the checker accepts a short certificate for `binaryLift A B` | `Jogo.Lifting.liftCertificate` |

`binaryLift` copies binary entries and performs no arithmetic. `binaryLiftSpec` relates it to `lift`. The NP-hardness of Problem 3 (Pitowsky) is the external starting result. No cost schedule is given for `binaryLift`.

### Corollary 2.8 (cor:normalized-hardness)

| Result | Lean theorem |
| --- | --- |
| Γ ∈ COR_poly(n) with ≤ q generators ⇔ 𝓛(Γ) ∈ nCOR_poly(n+1) with ≤ q nonzero generators (X_S ↦ X_{S∪{n+1}}, X_∅ ↦ X_{n+1}) | `Jogo.Lifting.cor28` |
| Membership form | `Jogo.Lifting.cor28Membership` |
| The minimum number of generators is preserved | `Jogo.Lifting.cor28Minimum` |
| On the image of 𝓛, membership with ≤ q generators in COR_cone, COR_poly and nCOR_poly coincide | `Jogo.Lifting.liftCoincide` |
| Promise version from X3C: composition with the trace scaling of Theorem 2.7 and the serialized X3C reduction | `Jogo.Lifting.normalizedX3C` |
| On the image of 𝓛, the support question has a short certificate for the verified binary checker | `Jogo.Lifting.normalizedCertificate` |

`normalizedX3C` gives both the decision equivalence and the promise. Every valid source instance yields a matrix in nCOR_poly.

### FCC ∈ NP

The paper argues with a basic optimal solution of the covering LP. The formal proof needs no LP theory. `FCC.normalize` first makes the coverage exact. The positive cliques are then reduced to a linearly independent family. `Jogo.independentSupportMass` is a variant of `independentSupport` that chooses each elimination direction with nonnegative total, so the total weight never increases. `Jogo.shortIntegerCertificateMass` applies Cramer's rule as in `shortIntegerCertificate` and also keeps the weight bound.

| Result | Lean theorem |
| --- | --- |
| Support elimination that does not increase the coefficient sum | `Jogo.independentSupportMass` |
| Cramer certificate with weight control | `Jogo.shortIntegerCertificateMass` |
| Every fractional clique cover of weight ≤ t gives one with ≤ \|V\| cliques, exact coverage and all numbers ≤ 2^(\|V\|²) | `Jogo.FCC.shortCover`, `coverIffShort` |
| Boolean verifier for FCC certificates and its specification | `Jogo.FCC.checkCover`, `checkCoverSpec` |
| FCC ∈ NP: cover exists iff the verifier accepts a certificate with ≤ \|V\| rows and numbers ≤ 2^(\|V\|²) | `Jogo.FCC.fccInNP` |

The threshold t is a natural number, as in `FCC.Cover`. This covers every instance produced by Proposition 2.2. The verifier is an executable Boolean function. No gate count or cost schedule is proved for it.

### Build and axioms

The command `lake build` in `certificates` builds all three modules, and `lake build` in the top directory builds `Lifting`. The new modules use no `sorry`, `native_decide` or new axioms. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem listed above. The core lifting results (`thm21`, `thm21Support`, `cor28`, `containsNew`, `massOne`) use only `propext` and `Quot.sound`.

### Scope

- The formal statements use the common-denominator representation. There is no separate theorem over `Matrix (Fin n) (Fin n) ℚ`.
- NP membership of nCOR_poly for matrices outside the image of 𝓛 is not formalized. The paper does not need it for Corollary 2.8.
- `binaryLift` and the FCC verifier have no proved cost schedules. Both are entrywise copies or direct checks.

## Corollaries 2.9 and 2.10 and the numerical examples

These modules check the coordinate map to the Boolean quadric polytope, the covariance map to the cut polyhedra, and the small examples of the paper. `BooleanQuadric`, `CutPolyhedra` and `MapExamples` belong to the standard-library project and are built by `lake build` in this directory. `CorrelationMapsField` belongs to the `certificates` project and is built by `lake build` there.

### Representation

The top-level modules use the common-denominator form of the rest of the project. `Polytope.Feasible A B q` says that A/B is a convex combination of at most q correlation generators, including the empty support. `Verifier.Feasible A q` says that A is a conic combination of at most q nonempty generators. A list budget counts every occurrence.

The vertices of K_{n+1} are `Option V`. The root 0 is `none`, and the vertex i of [n] is `some i`. A vector of ℝ^{E_{n+1}} is a function `z : Option V → Option V → Int`. Its coordinate on the edge {u,v} is `z u v` with u ≠ v. A cut term carries an arbitrary shore T ⊆ {0,…,n}, which may contain the root, and a positive weight. The point is z/B.

A BQP point is a pair `x : Fin n → Int`, `y : Fin n → Fin n → Int`. The coordinate y_ij is read at `y i j` with i < j. The vertices are (x_S, y_S) for S ⊆ [n].

The images of the nonnegative numerator matrices A have integer coordinates, possibly negative off the root edges. Every rational edge vector or BQP point is covered by the inverse statements. The inverse covariance map involves a division by 2. It is represented by `psi2`, which returns 2Γ, and the denominator of Γ becomes 2B.

`CorrelationMapsField` restates both corollaries with coefficients in a field K with 2 ≠ 0. This includes K = ℝ, which gives the polyhedra of the paper literally. Combinations are lists of (support, coefficient) pairs with nonnegative coefficients. A scaled polytope ρP is given by coefficients summing to ρ.

### Corollary 2.9: Boolean quadric polytope

| Result | Lean theorem |
| --- | --- |
| Coordinate map sends X_S to (x_S, y_S) | Jogo.BQP.coord_gen, Jogo.FieldMaps.coord_gen |
| Distinct sets give distinct vertices | Jogo.BQP.vertex_injective, Jogo.FieldMaps.vertex_injective |
| Coordinate map is a linear bijection 𝕊^n ≅ K^n × K^{n(n-1)/2} | Jogo.FieldMaps.coordEquiv; in integers Jogo.BQP.coordInv_coord, coord_coordInv, coord_linear |
| Same coefficients on both sides | Jogo.BQP.sameCoefficients |
| A/B ∈ COR_poly(n) with ≤ q generators iff its coordinates are in the BQP with ≤ q vertices | Jogo.BQP.bqpIff |
| Every rational point (x,y)/B: BQP membership with ≤ q vertices iff the symmetric preimage is nonnegative and in COR_poly(n) with ≤ q generators | Jogo.BQP.bqpInverse |
| Membership without a budget | Jogo.BQP.bqpMembership |
| Field and real versions, scaled | Jogo.FieldMaps.corScaled_iff_bqp, real_corPoly_iff_bqp |

### Corollary 2.10: cut polytope and cut cone

| Result | Lean theorem |
| --- | --- |
| Φ(X_S) = δ(S) with 0 ∉ S | Jogo.Cut.phi_gen, Jogo.FieldMaps.phi_gen |
| δ(T) = δ(T') iff T' = T or T' is the complement of T | Jogo.Cut.delta_eq_iff, delta_compl |
| Every cut has a unique representative shore avoiding the root | Jogo.Cut.unique_rooted |
| S ↦ δ(S) with 0 ∉ S is injective; a cut is nonzero iff its rooted shore is nonempty | Jogo.Cut.rooted_injective, rooted_nonzero |
| Φ is injective; the inverse formulas 2Γ_ii = 2z_0i and 2Γ_ij = z_0i + z_0j − z_ij | Jogo.Cut.phi_injective, psi2_phi, phi_psi2 |
| Φ is a linear isomorphism 𝕊^n ≅ K^{E_{n+1}} with the stated inverse | Jogo.FieldMaps.covarianceEquiv, psi_phi, phi_psi |
| Same coefficients on both sides | Jogo.Cut.lift_equations, Jogo.FieldMaps.phi_comb |
| Γ ∈ COR_poly(n) with ≤ q generators iff Φ(Γ) ∈ CUT_poly(n+1) with ≤ q cut vectors | Jogo.Cut.polyIff |
| Γ ∈ COR_cone(n) with ≤ q nonempty generators iff Φ(Γ) ∈ CUT_cone(n+1) with ≤ q nonzero cut vectors | Jogo.Cut.coneIff |
| Γ ∈ ρ·COR_poly(n) iff Φ(Γ) ∈ ρ·CUT_poly(n+1), ρ = r/s | Jogo.Cut.scaledIff |
| Membership without a budget | Jogo.Cut.polyMembership, coneMembership, scaledMembership |
| Every symmetric rational z, convex and conic | Jogo.Cut.polyInverse, coneInverse |
| Field and real versions | Jogo.FieldMaps.corScaled_iff_cut, corCone_iff_cut, cutScaled_preimage, cutCone_preimage, real_corPoly_iff_cut, real_corCone_iff_cut, real_corScaled_iff_cut |

The backward proofs replace each shore T by the shore {i : T(i) ≠ T(0)}, which avoids the root and has the same cut vector. This handles cut vectors that a shore shares with its complement, and lists that contain both. The weights and the list length are unchanged, so the generator counts agree in both directions. In the conic case, a nonzero cut vector corresponds exactly to a nonempty set.

### Numerical examples (`MapExamples.lean`)

Each displayed decomposition is checked by `decide` on integer numerators. `Decomp A ts` states A = Σ w_t X_{S_t}. With denominator D the coefficients are w_t/D. Vertex i of the paper is index i−1.

| Manuscript example | Lean theorem |
| --- | --- |
| Eqs. (intro-conic-example) and (intro-convex-example) | intro_examples |
| Problem 1: yes and no instance (c ≤ a) | problem1 |
| Problem 2: κ_cone = 3 and κ_cone([[2,1],[1,1]]) = 2 | problem2 |
| Problem 3: yes instance, two no instances | problem3 |
| Problem 4: Γ/2 ∈ (r/s)·COR_poly(2) iff r/s ≥ 2 | problem4 |
| Problem 5: κ_poly = 4 and κ_poly([[1,1/3],[1/3,1/3]]) = 2 | problem5 |
| Lifting example of Sect. 2.1 | lifting_example |
| After Thm 2.1: Γ/5 and 𝓛(Γ/5) | thm21_decomp, thm21_poly, thm21_lift, thm21_liftCone, thm21_augmented |
| After Thm 2.2 | thm22_example |
| After Thm 2.4: matrices, decompositions, κ_cone(Γ) = 3, κ_cone(Γ̂) = 5 | thm24_examples, kappaConeΓ, kappaConePath (with ewcdK2, ewcdPath and Jogo.rawOptimum) |
| After Thm 2.6: matrix from the construction rules, both decompositions, μ(Γ) = 6 | thm26_example, thm26_gauge (dual certificate Y5, gaugeDual) |
| After Thm 2.7: Γ/7 and κ_poly(Γ/7) = 4 | thm27_decomp, kappaPolyΓ7 (with Polytope.minimumShift) |
| After Cor 2.8 | cor28_example |
| After Cor 2.9: (3/5,3/5,2/5) | cor29_example, cor29_feasible, cor29_viaMap |
| After Cor 2.10: Φ(Γ) = (3,3,2) = 2δ({1,2}) + δ({1}) + δ({2}) | cor210_phi, cor210_cuts, cor210_cone, cor210_viaMap, cor210_poly |
| Sect. 3: [[1,2],[2,4]] is completely positive and violates Γ_12 ≤ Γ_11 | cp_example |

No arithmetic error was found in these examples.

### Scope

The modules prove the linear bijections, the bijection between rooted shores and cut vectors, and the transport of decompositions with equal coefficients and budgets. They do not prove that the X_S are the vertices of COR_poly(n), or that the nonzero cut vectors span the extreme rays of CUT_cone(n+1). The transport arguments do not need these facts. NP-completeness is not restated here. It follows by composing these equivalences with the formalized reductions, and the maps are coordinate relabelings and integer linear combinations of the input entries.

### Build

Run `lake build` in this directory for the three standard-library modules, and `lake build` in `certificates` for `CorrelationMapsField`. Both builds finish without `sorry`. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Section 3.1: polynomial cases

The modules `certificates/CorrelationCone.lean` and `certificates/DiagonalDominance.lean` check Propositions 3.1 and 3.2, Corollary 3.3 and the clique remark of Section 3.1 of the paper. They are roots of the `ConeCertificate` library in the mathlib subproject. Run `lake build` from `certificates`.

| Result | Lean theorem |
| --- | --- |
| Proposition 3.1: cone ⇒ completely positive, PSD, nonnegative, Γ_ij ≤ min(Γ_ii, Γ_jj) | Jogo.PolyCases.prop_cp |
| Proposition 3.1 for verifier certificates | Jogo.PolyCases.prop_cp_feasible, feasibleCorCone |
| [[1,2],[2,4]] is completely positive and not in the cone | Jogo.PolyCases.cpExample_spec |
| Identity Σ p_S + Σ_{i<j} Γ_ij = tr Γ + Σ C(\|S\|-1,2) p_S | Jogo.PolyCases.gaugeIdentity |
| Lower bound μ(Γ) ≥ tr Γ − Σ_{i<j} Γ_ij | Jogo.PolyCases.gaugeLowerBound |
| Proposition 3.2: membership and Carathéodory bound | Jogo.PolyCases.dominantFeasible |
| Proposition 3.2: gauge | Jogo.PolyCases.dominantAtMost_iff, dominantGauge |
| Proposition 3.2: real cone membership | Jogo.PolyCases.dominantCorCone |
| Corollary 3.3: strict diagonal dominance, gauge, hardness | Jogo.PolyCases.ewcdDominant, ewcdGauge, ewcdHardness |
| Positive generators have clique supports; bounded clique number | Jogo.PolyCases.supportClique, boundedClique |

### Proposition 3.1

`CorCone Γ` is Eq. (corcone) over the reals: Γ = Σ_{S ⊆ V} p_S X_S with p ≥ 0, summed over all subsets of a finite vertex type. `CompletelyPositive Γ` asks for an entrywise nonnegative n×k matrix M with Γ = M Mᵀ. The proof uses the paper's matrix with columns √p_S x_S, reindexed by `Fintype.equivFin`. Positive semidefiniteness is mathlib's `Matrix.PosSemidef`, obtained from `posSemidef_self_mul_conjTranspose`. The inequality Γ_ij ≤ Γ_ii is proved from Eq. (entries), not from complete positivity.

`feasibleCorCone` transports a certificate of `Verifier.Feasible A q` to the real cone. The coefficient of a generator is its numerator divided by the common denominator d. Hence `prop_cp_feasible` applies Proposition 3.1 to the real matrix of the numerators and gives A_ij ≤ min(A_ii, A_jj) for the numerators.

### Proposition 3.2

Matrices are numerator matrices `A : V → V → ℕ` over an arbitrary positive common denominator, as in the rest of the project. Entrywise nonnegativity is part of this representation, and `Symm A` expresses membership in 𝕊ⁿ. A linear order on V is used only to write the sums over i < j. `Gauge.AtMost A B` says μ(A) ≤ B in the same units.

- `gaugeIdentity` holds for every family of generators whose entry sums equal d·A. It is written without subtraction: Σ p_S + d·Σ_{i<j} A_ij = d·tr A + Σ C(|S|−1,2) p_S. The proof counts the diagonal and upper-triangle contributions of each generator and uses 1 + C(k,2) = k + C(k−1,2) for k ≥ 1.
- `gaugeLowerBound` gives tr A ≤ B + Σ_{i<j} A_ij from any certificate of `AtMost A B`, without further hypotheses.
- `dominantDecomposition` builds the pair and singleton decomposition of the proof. Rows with zero coefficient are dropped. Its total mass follows from the identity, since every support has at most two vertices.
- `dominantFeasible` is the membership claim together with the Carathéodory bound κ ≤ #{i<j : A_ij > 0} + #{i : A_ii > Σ_{j≠i} A_ij}.
- `dominantCorCone` transports the membership to the real cone `CorCone` of Proposition 3.1.
- `dominantAtMost_iff` proves μ(A) ≤ B ⇔ tr A ≤ B + Σ_{i<j} A_ij for every B. `dominantGauge` states that tr A − Σ_{i<j} A_ij is the minimum threshold, using `Jogo.Minimum`.

### Corollary 3.3

`ewcdMatrix vs B w` is the entry formula of `Jogo.target` (`targetEntry'`): diagonal B + deg_w(i) and off-diagonal w_ij, in units of 1/B. For a duplicate-free exhaustive vertex list and B > 0:

- `ewcdDominant` proves Γ_ii − Σ_{j≠i} Γ_ij = B, i.e. 1 in real units, so the matrix is strictly diagonally dominant.
- `ewcdGauge` proves μ(Γ) = n·B + Σ_{i<j} w_ij in numerators, i.e. n + Σ_{edges} w_ij, for symmetric w. `graphWeight_symm` provides symmetry for weights built from an edge list.
- `ewcdHardness` restates Theorem 2.5 (`Jogo.reduction`) as EWCD(w, k) ⇔ `Verifier.Feasible (ewcdMatrix vs B w) (n + k)`, through `rawCone_iff`.

### Clique remark

`supportClique` shows that, in every conic certificate, every generator with a positive coefficient has a support whose distinct vertices are pairwise adjacent in the support graph G_Γ. It generalizes `Jogo.extractCliques` to arbitrary matrices. `boundedClique` derives that every support has at most ω₀ vertices when every clique of G_Γ does. The enumeration count O(n^ω₀) and the linear programming step are not formalized.

The counterexample also shows that complete positivity does not imply cone membership. The general failure of the other converses, such as doubly nonnegative matrices that are not completely positive, is not formalized.

All main theorems use only the standard propext, Classical.choice and Quot.sound axioms.

## Theorem 3.4: extension complexity of the correlation cone

`certificates/ExtensionComplexity.lean` checks Theorem 3.4 (thm:cone-extension-complexity) of the paper over the reals with mathlib. The lower bound depends on the theorem of Kaibel and Weltge, xc(COR_poly(n)) = 2^Ω(n). That theorem is not proved. It enters only as the explicit hypothesis `Jogo.XC.KaibelWeltge : Prop`, so the formal result reads "Kaibel–Weltge implies Theorem 3.4". It is a root of the `ConeCertificate` library, so `lake build` from `certificates` checks it. `#print axioms` reports only propext, Classical.choice and Quot.sound for every theorem in the table.

| Result | Lean theorem |
| --- | --- |
| Upper bound: an extended formulation with 2^n − 1 inequalities | Jogo.XC.cone_hasEF, Jogo.XC.xc_cone_le |
| Σ = 𝓛(COR_poly(n)) | Jogo.XC.corSection_eq |
| Σ is COR_cone(n+1) cut by n+1 linear equations | Jogo.XC.corSection_eq_inter |
| Adding equations keeps the inequality count | Jogo.XC.HasEF.inter_eqns |
| Transfer along affine maps (preimage, image, injective case both ways) | Jogo.XC.HasEF.preimage, Jogo.XC.HasEF.image, Jogo.XC.hasEF_image_iff, Jogo.XC.xc_image |
| Injectivity of the lifting map | Jogo.XC.lift_injective |
| EF of COR_cone(n+1) gives EF of COR_poly(n) | Jogo.XC.hasEF_poly_of_cone, Jogo.XC.xc_poly_le_xc_cone |
| Lower bound with the index shift | Jogo.XC.cone_EF_lower |
| Theorem 3.4 | Jogo.XC.cone_extension_complexity |

### Definitions

Matrices live in `Matrix (Fin n) (Fin n) ℝ`, that is, ℝ^(n×n). `X S` is `vecMulVec x_S x_S`. `CORcone n` and `CORpoly n` are written exactly as Eqs. (corcone) and (corpolytope): nonnegative coefficients indexed by all `S : Finset (Fin n)`, with sum one for the polytope. `poly_eq_convexHull` identifies `CORpoly n` with mathlib's convex hull of the generators.

An extended formulation of `P ⊆ E` with `m` inequalities (`HasEF P m`) consists of `k` auxiliary real variables, finitely many linear equations `A_j(x,y) = a_j` and exactly `m` linear inequalities `B_i(x,y) ≤ b_i` on `E × ℝ^k`. The condition is that `P` equals the projection onto `E` of the polyhedron they define. Equations are free and only inequalities are counted. This is the usual definition, and the number of facets of an extension is at most the number of inequalities of any description of it. `xc P` is `sInf {m | HasEF P m}`. Every set used here has an extended formulation (`cone_hasEF`, `poly_hasEF`), so the infimum is attained and the convention `sInf ∅ = 0` never applies.

`HasEF.of_fintype` allows an arbitrary finite-dimensional auxiliary space and arbitrary finite index types, and returns the canonical form. `HasEF.zero_affine` and `not_hasEF_poly_one_zero` check that the definition is not trivial: a set with an extended formulation without inequalities is closed under affine lines, so the segment COR_poly(1) has none.

### The hypothesis

`KaibelWeltge` says that there are c > 0 and n₁ such that, for all n ≥ n₁, every extended formulation of `CORpoly n` has at least 2^(cn) inequalities (real power `(2:ℝ)^(c*n)`). `kaibelWeltge_iff_xc` proves that this is equivalent to the same bound on `xc (CORpoly n)`. Extension complexity is invariant under injective affine maps (`xc_image`). Hence the choice of ambient space ℝ^(n×n), instead of symmetric matrices or the Boolean quadric coordinates, does not change the hypothesis. The explicit bound of Kaibel and Weltge, xc(COR(n)) ≥ 1.5^n, would give the hypothesis with c = log₂ 1.5. That constant comes from the literature and is not part of the formal check.

### Proof structure

The upper bound uses the auxiliary variables p_S for all 2^n subsets, the n² entry equations Γ = Σ p_S X_S and the 2^n − 1 inequalities −p_S ≤ 0 for S ≠ ∅. The variable p_∅ is free because X_∅ = 0.

For the lower bound, `corSection_eq` follows the proof of Theorem 2.1 (thm:p1). The equations Γ_ii = Γ_(i,n+1) force p_T = 0 for every T that meets [n] and misses n+1. The upper-left block is then the convex combination with weights p_T [n+1 ∈ T] of the generators X_(T ∩ [n]). The bottom-right equation gives weight sum one. Symmetry of cone elements gives the bottom row. Adding the n+1 equations of Σ (`inter_eqns`) and pulling back along the injective affine lifting map `liftAff` (`preimage`, with `Set.preimage_image_eq`) gives `hasEF_poly_of_cone`.

For the index shift, if the hypothesis holds with (c, n₁), the theorem holds with c' = c/2 and n₀ = max(n₁+1, 2). For n = n'+1 ≥ n₀ we get 2^((c/2)(n'+1)) ≤ 2^(cn') ≤ xc(COR_poly(n')) ≤ xc(COR_cone(n)), using n' ≥ 1.

### Scope

The formalization works over ℝ and does not connect to the rational `Verifier.Feasible` and `Polytope.Feasible` of the top-level project. The section Σ could be replaced by the preimage 𝓛⁻¹(COR_cone(n+1)) = COR_poly(n) directly. The formal proof keeps the paper's route through Σ and the image equality.
