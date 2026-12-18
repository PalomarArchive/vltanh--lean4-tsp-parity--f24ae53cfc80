module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all Parity
import all Parity.Balance
import all Parity.Bank
import all Parity.Barrier
import all Parity.BarrierCheck
import all Parity.BarrierPlane
import all Parity.BarrierRate
import all Parity.BarrierWeights
import all Parity.Base
import all Parity.Bill
import all Parity.Boundary
import all Parity.BoundaryFlip
import all Parity.BoundarySpec
import all Parity.Bridge
import all Parity.BridgePoly
import all Parity.BridgeTerms
import all Parity.Circuit
import all Parity.Components
import all Parity.Connect
import all Parity.Contraction
import all Parity.Cost
import all Parity.Count
import all Parity.Decision
import all Parity.Degree
import all Parity.DenseCount
import all Parity.DenseExistence
import all Parity.DenseIslands
import all Parity.DenseMode
import all Parity.DenseMoment
import all Parity.DenseSpec
import all Parity.Distances
import all Parity.Envelope
import all Parity.EnvelopeTests
import all Parity.Euler
import all Parity.Existence
import all Parity.Formula
import all Parity.Gap
import all Parity.Graph
import all Parity.Groups
import all Parity.Incidence
import all Parity.Islands
import all Parity.Lift
import all Parity.Mesh
import all Parity.Mixture
import all Parity.Mode
import all Parity.Moment
import all Parity.Network
import all Parity.Path
import all Parity.Payment
import all Parity.Poly
import all Parity.Product
import all Parity.Projection
import all Parity.Rate
import all Parity.Readback
import all Parity.Reduction
import all Parity.Routes
import all Parity.Shortcut
import all Parity.Signing
import all Parity.Source
import all Parity.Spec
import all Parity.Subdivision
import all Parity.Weights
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
import all TSP.Problem
import all TSP.Profiles
import all TSP.Quantitative
import all TSP.Rescale
import all TSP.Tail
import all TSP.Transfer
import all TSP.Weighted
import all TSPBounds.Solution
import all TSPMetric.Solution

/-! Trace the paper's named results through the proof modules and audit the axioms
of every library declaration, including private helpers and the comparator solutions. -/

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
   ("Ceiling", ``TSP.Barrier.ceiling),
   ("Labeling gap", ``Dense.Bill.reduction),
   ("Transfer", ``TSP.Mixed.transfer),
   ("Individual blocks", ``TSP.Rates.uniformDecay)]

meta def solutionResults : List Name :=
  [``TSP.Rates.uniformDecay,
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
   ``Dense.mixedGraph,
   ``Dense.Block.profileIdentity,
   ``Dense.Bill.billGap]

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`TSP).isPrefixOf m || (`Parity).isPrefixOf m ||
    [`TSPMetric.Solution, `TSPBounds.Solution].contains m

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
