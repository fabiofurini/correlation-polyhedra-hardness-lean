import JogoDegree
import Reduction
import Generators
import Construction
import Gadget
import GadgetBudget
import Verifier
import GlobalCover
import GadgetGraph
import DeterminantBits
import BinaryArithmetic
import Assemble
import Forward
import InverseEdges
import Projection
import Assign
import Inverse
import BinaryVerifier
import BitCost
import BinaryConstruction
import UniformReduction
import UniformCost
import Polytope
import BinaryPolytope
import FractionalClique
import Gauge
import Lifting
import BooleanQuadric
import CutPolyhedra
import MapExamples
import UnitWeight
import Representation
import Support
import Minor
import CramerBound
import ShortCertificate
import ConeCertificate
import SerializedCertificate
import PolytopeCertificate
import FCCConstruction
import FCCProduct
import GaugeGraph
import GaugeCertificate
import GaugeExecutable
import FCCMembership
import LiftingCertificate
import CorrelationMapsField
import CorrelationCone
import DiagonalDominance
import ExtensionComplexity
import StrongBounds
import NormalizedCertificate
import DiagonalDominanceReal
import RelatedPolyhedraNP
import RealRational
import CorrelationVertices
import BQPMembership
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [`JogoDegree, `Reduction, `Generators, `Construction, `Gadget, `GadgetBudget, `Verifier, `GlobalCover, `GadgetGraph, `DeterminantBits, `BinaryArithmetic, `Assemble, `Forward, `InverseEdges, `Projection, `Assign, `Inverse, `BinaryVerifier, `BitCost, `BinaryConstruction, `UniformReduction, `UniformCost, `Polytope, `BinaryPolytope, `FractionalClique, `Gauge, `Lifting, `BooleanQuadric, `CutPolyhedra, `MapExamples, `UnitWeight, `Representation, `Support, `Minor, `CramerBound, `ShortCertificate, `ConeCertificate, `SerializedCertificate, `PolytopeCertificate, `FCCConstruction, `FCCProduct, `GaugeGraph, `GaugeCertificate, `GaugeExecutable, `FCCMembership, `LiftingCertificate, `CorrelationMapsField, `CorrelationCone, `DiagonalDominance, `ExtensionComplexity, `StrongBounds, `NormalizedCertificate, `DiagonalDominanceReal, `RelatedPolyhedraNP, `RealRational, `CorrelationVertices, `BQPMembership]
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array (Name × Name) := #[]
  let mut used : NameSet := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      let str := name.toString
      let compilerAux := ["_cstage", "._spec", "._at.", "_elambda", "_rarg", "._boxed", "._lambda", "._closed", "._unsafe_rec", "._override"].any (fun p => (str.splitOn p).length > 1)
      if roots.contains mod && !compilerAux then
        n := n + 1
        let axs ← liftCoreM (collectAxioms name)
        for a in axs do
          used := used.insert a
          unless ok.contains a do bad := bad.push (name, a)
  logInfo m!"AXIOMCHECK constants={n} axioms_used={used.toList} bad_count={bad.size} bad={bad.toList.take 20}"
