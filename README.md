# Correlation polyhedra hardness: verified in Lean

[![verify](https://github.com/fabiofurini/correlation-polyhedra-hardness-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/fabiofurini/correlation-polyhedra-hardness-lean/actions/workflows/verify.yml)

This repository contains a complete, machine-checked proof of **every numbered result** of the paper

> A. Caprara, F. Furini, C. Gentile, L. Liberti, A. Lodi.
> **Hardness of some decision problems over correlation polyhedra.**

The paper cites this repository as the container of its Lean proofs. Theorem, proposition and corollary numbers below are those of the paper.

The proofs are written in [Lean 4](https://lean-lang.org/), a proof assistant whose kernel checks every step, using the [mathlib](https://github.com/leanprover-community/mathlib4) library. You do not need to know Lean to re-run the check: one script does everything.

## Quick start

```sh
# 1. install Lean's version manager (once)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
source ~/.elan/env

# 2. get this repository
git clone https://github.com/fabiofurini/correlation-polyhedra-hardness-lean.git
cd correlation-polyhedra-hardness-lean

# 3. verify everything
./scripts/verify.sh
```

If the last line printed is

```
OK: all modules build, and every declaration depends only on propext, Classical.choice and Quot.sound.
```

then every proof in the repository has been checked by Lean on your machine. The same check runs automatically on GitHub at every change; the badge above shows its status.

## What is in this repository

| Path | What it contains |
|---|---|
| [`scripts/verify.sh`](scripts/verify.sh) | One-command verification (see [How the verification works](#how-the-verification-works)). |
| `*.lean` (top level) | Proofs that need only Lean's standard library: the reductions, the X3C gadget, executable checkers, bit-level costs, the maps of Corollaries 2.8–2.10, the numerical examples. |
| [`certificates/`](certificates/) | Proofs that use mathlib (linear algebra, real matrices, polyhedra): NP certificates, Prop. 2.2, Theorems 2.3 and 2.6, Sect. 3. |
| [`certificates/AxiomCheck.lean`](certificates/AxiomCheck.lean) | The axiom audit run in the last step of the verification. |
| [`FORMALIZATION.md`](FORMALIZATION.md) | Detailed, result-by-result description: how each statement of the paper is represented in Lean and what exactly is proved. |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | The automatic check on GitHub. |

## Where is the proof of each result

Click a statement to open the file at the line where it is stated; the proof follows it.

| Result in the paper | Main Lean statements (click to open) | Where the proof is |
|---|---|---|
| Lemma 1.1 (correlation gauge) | [`Jogo.Gauge.polyEquivalence`](Gauge.lean#L13) | [`Gauge.lean`](Gauge.lean) |
| Theorem 2.1 (Problem 1: membership in the correlation cone) | [`Jogo.Lifting.thm21`](Lifting.lean#L189)<br>[`Jogo.Lifting.thm21Support`](Lifting.lean#L178)<br>[`Jogo.Lifting.problem1InNP`](certificates/LiftingCertificate.lean#L13) | [`Lifting.lean`](Lifting.lean), [`certificates/LiftingCertificate.lean`](certificates/LiftingCertificate.lean) |
| FCC belongs to NP (Sect. 2.1) | [`Jogo.FCC.fccInNP`](certificates/FCCMembership.lean#L331) | [`certificates/FCCMembership.lean`](certificates/FCCMembership.lean) |
| Proposition 2.2 (FCC is NP-hard) | [`Jogo.FCC.cliqueIffProductCover`](certificates/FCCProduct.lean#L177)<br>[`Jogo.FCC.normalize`](CutPolyhedra.lean#L216) | [`certificates/FCCProduct.lean`](certificates/FCCProduct.lean), [`FractionalClique.lean`](FractionalClique.lean) |
| Theorem 2.3 (cone membership with 0–1 off-diagonal entries) | [`Jogo.FCC.structuredReduction`](certificates/FCCConstruction.lean#L208)<br>[`Jogo.FCC.structuredCliqueCheck`](certificates/FCCProduct.lean#L307) | [`certificates/FCCConstruction.lean`](certificates/FCCConstruction.lean), [`certificates/FCCProduct.lean`](certificates/FCCProduct.lean) |
| Theorem 2.4 and Appendix A (EWCD is NP-hard) | [`Jogo.X3C.exactCoverIffCone`](Inverse.lean#L122)<br>[`Jogo.X3C.exactCoverToCone`](Forward.lean#L117)<br>[`Jogo.X3C.ewcdToExactCover`](Inverse.lean#L75) | [`Gadget.lean`](Gadget.lean), [`GadgetBudget.lean`](GadgetBudget.lean), [`GlobalCover.lean`](GlobalCover.lean), [`GadgetGraph.lean`](GadgetGraph.lean), [`Assemble.lean`](Assemble.lean), [`Forward.lean`](Forward.lean), [`InverseEdges.lean`](InverseEdges.lean), [`Projection.lean`](Projection.lean), [`Assign.lean`](Assign.lean), [`Inverse.lean`](Inverse.lean) |
| Theorem 2.5 (Problem 2: Carathéodory number in the cone) | [`Jogo.decision_iff`](Reduction.lean#L109)<br>[`Jogo.optimum`](Reduction.lean#L190)<br>[`Jogo.Serialized.serializedReduction`](UniformCost.lean#L166)<br>[`Jogo.shortBinaryCertificate`](certificates/ConeCertificate.lean#L95) | [`Reduction.lean`](Reduction.lean), [`Generators.lean`](Generators.lean), [`UniformReduction.lean`](UniformReduction.lean), [`UniformCost.lean`](UniformCost.lean), [`certificates/ConeCertificate.lean`](certificates/ConeCertificate.lean) |
| Theorem 2.6 (Problem 4: scaled correlation polytope) | [`Jogo.GaugeGraph.exactCoverIffMass`](certificates/GaugeGraph.lean#L305)<br>[`Jogo.GaugeGraph.cliqueIffScaled`](certificates/GaugeGraph.lean#L417)<br>[`Jogo.GaugeGraph.cliqueIffFixed`](certificates/GaugeGraph.lean#L456)<br>[`Jogo.Gauge.shortGaugeCertificate`](certificates/GaugeCertificate.lean#L9) | [`certificates/GaugeGraph.lean`](certificates/GaugeGraph.lean), [`certificates/GaugeExecutable.lean`](certificates/GaugeExecutable.lean), [`certificates/GaugeCertificate.lean`](certificates/GaugeCertificate.lean) |
| Theorem 2.7 (Problem 5: Carathéodory number in the polytope) | [`Jogo.Polytope.manuscriptReduction`](Polytope.lean#L141)<br>[`Jogo.Polytope.minimumShift`](Polytope.lean#L147)<br>[`Jogo.Polytope.shortConvexCertificate`](certificates/PolytopeCertificate.lean#L9) | [`Polytope.lean`](Polytope.lean), [`BinaryPolytope.lean`](BinaryPolytope.lean), [`certificates/PolytopeCertificate.lean`](certificates/PolytopeCertificate.lean) |
| Corollary 2.8 (normalized correlation polytope) | [`Jogo.Lifting.cor28`](Lifting.lean#L250)<br>[`Jogo.Lifting.liftCoincide`](Lifting.lean#L274)<br>[`Jogo.Lifting.normalizedX3C`](Lifting.lean#L313) | [`Lifting.lean`](Lifting.lean) |
| Corollary 2.9 (Boolean quadric polytope) | [`Jogo.BQP.bqpIff`](BooleanQuadric.lean#L150)<br>[`Jogo.BQP.bqpInverse`](BooleanQuadric.lean#L164)<br>[`Jogo.FieldMaps.real_corPoly_iff_bqp`](certificates/CorrelationMapsField.lean#L444) | [`BooleanQuadric.lean`](BooleanQuadric.lean), [`certificates/CorrelationMapsField.lean`](certificates/CorrelationMapsField.lean) |
| Corollary 2.10 (cut polytope and cut cone) | [`Jogo.Cut.polyIff`](CutPolyhedra.lean#L276)<br>[`Jogo.Cut.coneIff`](CutPolyhedra.lean#L323)<br>[`Jogo.Cut.scaledIff`](CutPolyhedra.lean#L348)<br>[`Jogo.FieldMaps.real_corCone_iff_cut`](certificates/CorrelationMapsField.lean#L438) | [`CutPolyhedra.lean`](CutPolyhedra.lean), [`certificates/CorrelationMapsField.lean`](certificates/CorrelationMapsField.lean) |
| Proposition 3.1 (complete positivity) | [`Jogo.PolyCases.prop_cp`](certificates/CorrelationCone.lean#L88)<br>[`Jogo.PolyCases.cpExample_spec`](certificates/CorrelationCone.lean#L101) | [`certificates/CorrelationCone.lean`](certificates/CorrelationCone.lean) |
| Proposition 3.2 (diagonally dominant matrices) | [`Jogo.PolyCases.gaugeIdentity`](certificates/DiagonalDominance.lean#L181)<br>[`Jogo.PolyCases.dominantFeasible`](certificates/DiagonalDominance.lean#L382)<br>[`Jogo.PolyCases.dominantGauge`](certificates/DiagonalDominance.lean#L396) | [`certificates/DiagonalDominance.lean`](certificates/DiagonalDominance.lean) |
| Corollary 3.3 (gauge vs. support) | [`Jogo.PolyCases.ewcdDominant`](certificates/DiagonalDominance.lean#L470)<br>[`Jogo.PolyCases.ewcdGauge`](certificates/DiagonalDominance.lean#L480)<br>[`Jogo.PolyCases.ewcdHardness`](certificates/DiagonalDominance.lean#L508) | [`certificates/DiagonalDominance.lean`](certificates/DiagonalDominance.lean) |
| Theorem 3.4 (extension complexity of the cone) | [`Jogo.XC.cone_extension_complexity`](certificates/ExtensionComplexity.lean#L636)<br>[`Jogo.XC.corSection_eq`](certificates/ExtensionComplexity.lean#L485)<br>[`Jogo.XC.KaibelWeltge`](certificates/ExtensionComplexity.lean#L604) (hypothesis) | [`certificates/ExtensionComplexity.lean`](certificates/ExtensionComplexity.lean) |
| Numerical examples of the paper | `Jogo.MapExamples.*` | [`MapExamples.lean`](MapExamples.lean) |

A guide to every file is at the [end of this page](#index-of-all-files).

## How the verification works

`./scripts/verify.sh` runs five steps and stops at the first failure.

| Step | Command it runs | What it checks |
|---|---|---|
| 1 | `grep` over all `.lean` files | No `sorry` (unfinished proof), `admit`, `axiom`, `native_decide`, `implemented_by` or `@[extern]`. |
| 2 | `lake build` | The standard-library project compiles, so Lean has checked all of its proofs. |
| 3 | `cd certificates && lake exe cache get` | Downloads the precompiled mathlib for the exact pinned version. This saves hours of compilation. |
| 4 | `lake build` | The mathlib project compiles. It imports every module, so all proofs are checked together. |
| 5 | `lake env lean AxiomCheck.lean` | Lists the axioms that every theorem and definition depends on. Only the three standard axioms of Lean are allowed. |

The audit in step 5 prints a line like

```
AXIOMCHECK constants=2152 axioms_used=[Quot.sound, Classical.choice, propext] bad_count=0 bad=[]
```

**Requirements:** macOS or Linux (on Windows, use WSL), `git`, `curl`, an internet connection and about 6 GB of disk space (mostly mathlib). **Time:** about 20–40 minutes the first time, mostly downloads; later runs take a few minutes.

**Running the steps by hand** gives the same result:

```sh
lake build
cd certificates
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## Inspect a single result

To print the exact statement of a theorem and the axioms it uses, create a file `certificates/Check.lean` such as

```lean
import ExtensionComplexity
#check @Jogo.XC.cone_extension_complexity
#print axioms Jogo.XC.cone_extension_complexity
```

and run `lake env lean Check.lean` inside `certificates/`. The module to import is the file name without `.lean`; it is listed in the table above for each result.

## What you have to trust

A formal proof guarantees that the Lean statements follow from the axioms. What remains to trust is listed here.

1. **Lean and mathlib.** The Lean kernel (version 4.19.0, pinned in [`lean-toolchain`](lean-toolchain)) and mathlib (a fixed commit, pinned in [`certificates/lake-manifest.json`](certificates/lake-manifest.json)).
2. **Three standard axioms.** `propext`, `Classical.choice` and `Quot.sound`. They are part of Lean's usual logic and are used by mathlib throughout. Step 5 checks that nothing else is used.
3. **Classical results the paper builds on.** These are not re-proved:
   - Exact Cover by 3-Sets and Clique are NP-complete (Karp; Garey and Johnson);
   - membership in the correlation polytope is NP-hard (Pitowsky);
   - the extension complexity of the correlation polytope grows exponentially (Kaibel and Weltge). Theorem 3.4 is proved assuming this bound, stated as the explicit hypothesis [`KaibelWeltge`](certificates/ExtensionComplexity.lean#L604).

   Everything the paper proves on top of these results is checked: the reductions in both directions, the promise conditions, the polynomial size of the outputs and the polynomial-size certificates for membership in NP.
4. **That the Lean statements say what the paper says.** Rational matrices are represented by integer numerators over a positive common denominator, and decomposition budgets count list entries. [`FORMALIZATION.md`](FORMALIZATION.md) explains the representation of each result. It also lists the few points left out on purpose; they are remarks that the proofs do not use.

## Index of all files

<details>
<summary>Click to expand: one line per Lean file</summary>

**Foundations**

| File | Content |
|---|---|
| [`JogoDegree.lean`](JogoDegree.lean) | Basic objects: weighted rows, list sums |
| [`Reduction.lean`](Reduction.lean) | Theorem 2.5 core: EWCD ⇔ cone decomposition with n+k generators |
| [`Generators.lean`](Generators.lean) | Arbitrary generators; equivalence with the singleton/nonsingleton split |
| [`Construction.lean`](Construction.lean) | The target matrix of Theorem 2.5 and its entry bounds |
| [`Verifier.lean`](Verifier.lean) | Executable certificate checker for cone membership and its correctness |
| [`Polytope.lean`](Polytope.lean) | Convex decompositions; Theorem 2.7 |
| [`FractionalClique.lean`](FractionalClique.lean) | Fractional clique cover; normalization to exact coverage |
| [`Gauge.lean`](Gauge.lean) | Lemma 1.1 |

**X3C reduction (Theorem 2.4, Appendix A)**

| File | Content |
|---|---|
| [`Gadget.lean`](Gadget.lean) | The 9-vertex gadget and its two modes, checked exhaustively |
| [`GadgetBudget.lean`](GadgetBudget.lean) | Local lower bounds (six and seven generators) |
| [`GlobalCover.lean`](GlobalCover.lean) | Extracting an exact cover from local certificates |
| [`GadgetGraph.lean`](GadgetGraph.lean) | The glued graph and the location of its cliques |
| [`Assemble.lean`](Assemble.lean) | Global edge list |
| [`Forward.lean`](Forward.lean) | Exact cover ⇒ cheap decomposition |
| [`InverseEdges.lean`](InverseEdges.lean) | No edge is counted twice |
| [`Projection.lean`](Projection.lean) | Restriction of a global clique to a gadget |
| [`Assign.lean`](Assign.lean) | Assignment of every generator to a gadget or an element edge |
| [`Inverse.lean`](Inverse.lean) | Cheap decomposition ⇒ exact cover; the full equivalence |

**Encodings and bit costs**

| File | Content |
|---|---|
| [`BinaryArithmetic.lean`](BinaryArithmetic.lean) | Bit-level adder and multiplier, proved exact |
| [`BinaryVerifier.lean`](BinaryVerifier.lean) | Bit-level certificate checker |
| [`BitCost.lean`](BitCost.lean) | Gate counts of the checker |
| [`BinaryConstruction.lean`](BinaryConstruction.lean) | Bit-level construction of the target matrix |
| [`DeterminantBits.lean`](DeterminantBits.lean) | Determinant size bounds |
| [`UniformReduction.lean`](UniformReduction.lean) | The reduction as one function from bitstrings to bitstrings |
| [`UniformCost.lean`](UniformCost.lean) | Polynomial bounds on its size and operation count |
| [`BinaryPolytope.lean`](BinaryPolytope.lean) | Bit-level scaling for Theorem 2.7 |

**Lifting map, related polyhedra and examples**

| File | Content |
|---|---|
| [`Lifting.lean`](Lifting.lean) | Theorem 2.1 and Corollary 2.8 |
| [`BooleanQuadric.lean`](BooleanQuadric.lean) | Corollary 2.9 |
| [`CutPolyhedra.lean`](CutPolyhedra.lean) | Corollary 2.10 |
| [`MapExamples.lean`](MapExamples.lean) | All numerical examples of the paper |

**certificates/ (uses mathlib)**

| File | Content |
|---|---|
| [`Support.lean`](certificates/Support.lean), [`Minor.lean`](certificates/Minor.lean), [`CramerBound.lean`](certificates/CramerBound.lean), [`ShortCertificate.lean`](certificates/ShortCertificate.lean) | Carathéodory-type support reduction and Cramer's rule: certificates of polynomial size |
| [`ConeCertificate.lean`](certificates/ConeCertificate.lean), [`SerializedCertificate.lean`](certificates/SerializedCertificate.lean), [`PolytopeCertificate.lean`](certificates/PolytopeCertificate.lean) | Membership in NP for Problems 1, 2, 5 and the composed reductions |
| [`FCCConstruction.lean`](certificates/FCCConstruction.lean), [`FCCProduct.lean`](certificates/FCCProduct.lean) | Proposition 2.2 and Theorem 2.3 |
| [`FCCMembership.lean`](certificates/FCCMembership.lean) | FCC belongs to NP |
| [`LiftingCertificate.lean`](certificates/LiftingCertificate.lean) | Theorem 2.1: certificates |
| [`GaugeGraph.lean`](certificates/GaugeGraph.lean), [`GaugeExecutable.lean`](certificates/GaugeExecutable.lean), [`GaugeCertificate.lean`](certificates/GaugeCertificate.lean) | Theorem 2.6 |
| [`CorrelationMapsField.lean`](certificates/CorrelationMapsField.lean) | Corollaries 2.9 and 2.10 over ℝ (any field with 2 ≠ 0) |
| [`CorrelationCone.lean`](certificates/CorrelationCone.lean) | Proposition 3.1 |
| [`DiagonalDominance.lean`](certificates/DiagonalDominance.lean) | Proposition 3.2 and Corollary 3.3 |
| [`ExtensionComplexity.lean`](certificates/ExtensionComplexity.lean) | Theorem 3.4 |
| [`AxiomCheck.lean`](certificates/AxiomCheck.lean) | Axiom audit of every declaration |

</details>

## License

The Lean code and documentation in this repository are released under the [Apache License 2.0](LICENSE), the license of Lean and mathlib. Copyright 2026 A. Caprara, F. Furini, C. Gentile, L. Liberti, A. Lodi.
