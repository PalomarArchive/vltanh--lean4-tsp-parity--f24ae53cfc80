module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all TSP
import all TSP.Amplifier
import all TSP.Assembly
import all TSP.Balance
import all TSP.Block
import all TSP.Budget
import all TSP.Completeness
import all TSP.Compressed
import all TSP.Decode
import all TSP.Defs
import all TSP.Gadgets
import all TSP.Homogeneous
import all TSP.Intervals
import all TSP.Local
import all TSP.Mean
import all TSP.Mixed
import all TSP.Parity
import all TSP.Parity.Assembly
import all TSP.Parity.AssemblyDegree
import all TSP.Parity.Balance
import all TSP.Parity.Bank
import all TSP.Parity.Barrier
import all TSP.Parity.BarrierCheck
import all TSP.Parity.BarrierPlane
import all TSP.Parity.BarrierRate
import all TSP.Parity.BarrierWeights
import all TSP.Parity.Base
import all TSP.Parity.Bill
import all TSP.Parity.Board
import all TSP.Parity.BoardDecode
import all TSP.Parity.BoardEuler
import all TSP.Parity.BoardLower
import all TSP.Parity.BoardMesh
import all TSP.Parity.BoardMetric
import all TSP.Parity.BoardService
import all TSP.Parity.BoardUpper
import all TSP.Parity.Boundary
import all TSP.Parity.BoundaryFlip
import all TSP.Parity.BoundarySpec
import all TSP.Parity.Bridge
import all TSP.Parity.BridgePoly
import all TSP.Parity.BridgeTerms
import all TSP.Parity.CheckRead
import all TSP.Parity.Circuit
import all TSP.Parity.Close
import all TSP.Parity.Compare
import all TSP.Parity.Components
import all TSP.Parity.Connect
import all TSP.Parity.Connected
import all TSP.Parity.Contraction
import all TSP.Parity.Cost
import all TSP.Parity.Count
import all TSP.Parity.Credits
import all TSP.Parity.CubicCheck
import all TSP.Parity.Cyclic
import all TSP.Parity.Decision
import all TSP.Parity.Degree
import all TSP.Parity.DenseCount
import all TSP.Parity.DenseExistence
import all TSP.Parity.DenseIslands
import all TSP.Parity.DenseMode
import all TSP.Parity.DenseMoment
import all TSP.Parity.DenseSpec
import all TSP.Parity.Density
import all TSP.Parity.Distances
import all TSP.Parity.Envelope
import all TSP.Parity.EnvelopeTests
import all TSP.Parity.Euler
import all TSP.Parity.Existence
import all TSP.Parity.Formula
import all TSP.Parity.Gap
import all TSP.Parity.Graph
import all TSP.Parity.GraphCycles
import all TSP.Parity.GraphLabels
import all TSP.Parity.GraphLimit
import all TSP.Parity.GraphTable
import all TSP.Parity.GraphicAssign
import all TSP.Parity.GraphicBill
import all TSP.Parity.GraphicGap
import all TSP.Parity.GraphicLocal
import all TSP.Parity.GraphicMetric
import all TSP.Parity.GraphicPlan
import all TSP.Parity.GraphicRead
import all TSP.Parity.GraphicRow
import all TSP.Parity.GraphicTest
import all TSP.Parity.Groups
import all TSP.Parity.Incidence
import all TSP.Parity.Islands
import all TSP.Parity.Join
import all TSP.Parity.Jump
import all TSP.Parity.JumpGap
import all TSP.Parity.JumpMetric
import all TSP.Parity.Lift
import all TSP.Parity.LocalCut
import all TSP.Parity.LocalRow
import all TSP.Parity.Mesh
import all TSP.Parity.Mixture
import all TSP.Parity.Mode
import all TSP.Parity.Moment
import all TSP.Parity.Network
import all TSP.Parity.PackedGraph
import all TSP.Parity.PartCount
import all TSP.Parity.Parts
import all TSP.Parity.Path
import all TSP.Parity.Payment
import all TSP.Parity.Piece
import all TSP.Parity.Poly
import all TSP.Parity.PortGraph
import all TSP.Parity.PortPairs
import all TSP.Parity.Precision
import all TSP.Parity.Product
import all TSP.Parity.Projected
import all TSP.Parity.Projection
import all TSP.Parity.Rate
import all TSP.Parity.Readback
import all TSP.Parity.RealIntervals
import all TSP.Parity.Reduction
import all TSP.Parity.Routed
import all TSP.Parity.RoutedXor
import all TSP.Parity.Routes
import all TSP.Parity.Routing
import all TSP.Parity.RoutingGreedy
import all TSP.Parity.Shortcut
import all TSP.Parity.Signing
import all TSP.Parity.SingleBank
import all TSP.Parity.SingleCount
import all TSP.Parity.SingleLabels
import all TSP.Parity.SingleMatching
import all TSP.Parity.SingleMetric
import all TSP.Parity.SinglePacking
import all TSP.Parity.SinglePoly
import all TSP.Parity.SingleRate
import all TSP.Parity.SingleShape
import all TSP.Parity.SingleSigning
import all TSP.Parity.Sockets
import all TSP.Parity.Source
import all TSP.Parity.Spec
import all TSP.Parity.StarBoard
import all TSP.Parity.Strip
import all TSP.Parity.Subdivision
import all TSP.Parity.TreeIncidence
import all TSP.Parity.TreeLabels
import all TSP.Parity.TreeMetric
import all TSP.Parity.TreePacking
import all TSP.Parity.TreeSigning
import all TSP.Parity.TwoScale
import all TSP.Parity.UnitAssign
import all TSP.Parity.UnitNet
import all TSP.Parity.UnitPieces
import all TSP.Parity.UnitRead
import all TSP.Parity.UnitShortest
import all TSP.Parity.UnitSimple
import all TSP.Parity.Weighted
import all TSP.Parity.WeightedGap
import all TSP.Parity.WeightedOrder
import all TSP.Parity.Weights
import all TSP.Problem
import all TSP.Profiles
import all TSP.Quantitative
import all TSP.Rescale
import all TSP.Tail
import all TSP.Transfer
import all TSP.Weighted
import all Palomar.Solution

/-! Trace the paper's named results through the proof modules and audit the axioms
of every library declaration, including private helpers and the comparator solution. -/

open Lean Elab Command
namespace Audit

meta def paperResults : List (String × Name) :=
  [("Star pairing", ``Star.rich),
   ("Metric reduction", ``Star.reduction),
   ("Network construction", ``Star.upper),
   ("Network projection", ``Star.lower),
   ("Paths", ``Star.path_reduction),
   ("Joint decay", ``TSP.Mix.decay),
   ("Mixture", ``TSP.Rates.mixture),
   ("Weighted mixture", ``TSP.Rates.weightedMixture),
   ("Matching", ``Dense.graph),
   ("Single tree matching", ``Single.graph),
   ("Single tree reduction", ``Single.reduction),
   ("Real interval bounds", ``TSP.Mix.realIntervals),
   ("Weighted graph", ``Weighted.preserve),
   ("Weighted reduction", ``Dense.Tree.weighted),
   ("Graph barrier", ``TSP.Parity.PortGraph.finite_bound),
   ("Graph limit", ``TSP.Parity.PortGraph.graph_limit),
   ("Asymptotic ceiling", ``TSP.Parity.framework_limit),
   ("Framework bound", ``TSP.Parity.barrier),
   ("Ceiling", ``TSP.Barrier.ceiling),
   ("Signed network construction", ``Board.upper),
   ("Signed network projection", ``Board.lower),
   ("Terminal distances", ``Board.paths),
   ("Mixed metric reduction", ``Dense.Tree.reduction),
   ("Labeling gap", ``Dense.Bill.reduction),
   ("Order comparison", ``Fixture.transfer),
   ("Degree four graphic", ``Fixture.graphic_four),
   ("Degree three graphic", ``Fixture.graphic_three),
   ("Degree four jumps", ``Fixture.jump_four),
   ("Degree three jumps", ``Fixture.jump_three),
   ("Affine distances", ``Fixture.scaled_test),
   ("Routing", ``Routing.placement),
   ("Transfer", ``TSP.Mixed.transfer),
   ("Real intervals", ``TSP.Rates.realUniformDecay),
   ("Individual blocks", ``TSP.Rates.uniformDecay)]

meta def solutionResults : List Name :=
  [``Fixture.graphicTours,
   ``Fixture.subcubicTours,
   ``Fixture.twoTours,
   ``Fixture.twoSubcubicTours,
   ``Fixture.scaledTours,
   ``TSP.Rates.uniformDecay,
   ``TSP.Rates.realUniformDecay,
   ``TSP.Rates.mixture,
   ``TSP.Rates.weightedMixture,
   ``TSP.Mixed.decision,
   ``TSP.Mixed.ratios,
   ``Star.arbitrarilyLarge,
   ``Star.unboundedGap,
   ``Star.xorGap,
   ``Star.compareCost,
   ``Star.metricTSP,
   ``Star.ratio99,
   ``Star.pathTSP,
   ``TSP.Barrier.realDecay,
   ``TSP.Barrier.strictBounds,
   ``TSP.Barrier.commonCeiling,
   ``Single.singleTours,
   ``Weighted.degreeThree,
   ``TSP.Parity.frameworkBound,
   ``TSP.Parity.PortGraph.graphBound,
   ``TSP.Parity.PortGraph.graphCeiling,
   ``Dense.mixedGraph,
   ``Dense.Block.profileIdentity,
   ``Dense.Tree.mixedTours,
   ``Dense.Tree.ratio68,
   ``Dense.Bill.billGap]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TSP).isPrefixOf m || m == `Palomar.Solution

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results reached from `root` through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  for n in solutionResults ++ paperResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    logInfo m!"{n} uses {axs}"
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- Match each result to the labels in its docstring.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
