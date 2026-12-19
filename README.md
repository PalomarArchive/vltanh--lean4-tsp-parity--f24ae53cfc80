# A parity framework for approximation hardness in TSP, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-tsp-approximation-hardness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-tsp-approximation-hardness/actions/workflows/lean.yml?query=branch%3Amain)

How much does a tour have to pay when occurrences of a Boolean variable disagree? The reduction from regular ternary XOR to metric TSP represents each variable by a graph. Its density $a$ is the number of vertices per occurrence. The limiting factor is

$$
R(a)=1+\frac{1}{18a+8}.
$$

The mixed construction proves the gap for $68/67\approx1.014925$. The metric gap rises from **1.2500%** with stars to **1.4706%** with a three-port tree and **1.4937%** with mixed trees. The minority inequality and a sublinear bound on vertex-disjoint cycles give an asymptotic ceiling of $36/35\approx1.028571$. Whether that ceiling is attainable remains open.

[Manuscript (PDF)](docs/paper/main.pdf) · [Manuscript source](docs/paper/) · [Regular XOR promise](https://eccc.weizmann.ac.il/report/2002/073/)

![A star with a port at its center, a four-port tree with one hub, and a six-port tree with adjacent hubs. Each leaf has three free sockets.](docs/figures/blocks.svg)

*Each orange tip represents a literal occurrence. Matching the teal sockets joins the blocks into a variable graph. From left to right, the cost in vertices per occurrence is $4$, $13/4$, and $10/3$.*

## Definitions

Label each edge and port by a bit. A vertex is **mixed** if it sees both bits. A labeling is **even** if every vertex sees an even number of ones. If $d$ of the $2K$ ports carry a one, rounding to the majority changes $\min(d,2K-d)$ occurrences. The key inequality is

$$
\#\{\text{mixed vertices}\}\ \ge\ \min(d,2K-d).
$$

Stars satisfy the inequality for every labeling of a suitable pairing. For the trees it suffices to test even labelings, because a tour has even degree at every vertex. [Star pairing](TSP/Parity/Spec.lean) · [Even completions](TSP/Parity/Groups.lean) · [Cost transfer](TSP/Defs.lean)

## Results

The [Challenge](Palomar/Challenge.lean) states the bounds and the [Solution](Palomar/Solution.lean) proves them from the library. The tree results guarantee a cost gap for some finite shape and signing. The tree blocks and two incidences of each sign at every vertex are properties of the [proof witnesses](docs/results.md#tree-witnesses-and-cost-gaps).

| Declaration | Statement |
| --- | --- |
| `Star.arbitrarilyLarge` | Connected star pairings satisfy the minority inequality and bounds on disjoint closed trails and edge sets. |
| `Star.unboundedGap`, `Star.xorGap`, `Star.compareCost` | A balanced XOR instance gives a network whose approximate connected even flows distinguish the promises. |
| `Star.metricTSP`, `Star.pathTSP` | An explicit integer metric gives the cost test for tours and prescribed paths below $81/80$. |
| `Star.ratio99` | The metric test applies in particular at $99/98$. |
| `Dense.Block.profileIdentity` | The block profile sums the best even completion of each boundary string. |
| `TSP.Barrier.realDecay`, `Dense.mixedGraph` | Joint decay for $499$ four-port trees and $141$ six-port trees yields a pairing with the even minority inequality and a bound on disjoint edge sets. |
| `Single.singleTours` | The tour and prescribed path cost gap holds below $69/68$. The proof uses three-port trees. |
| `Dense.Tree.mixedTours`, `Dense.Tree.ratio68` | The gap holds below $96552/95131$, in particular at $68/67$. The proof mixes four-port and six-port trees. |
| `Weighted.degreeThree` | Replace each city by a path to preserve the gap in a graph of maximum degree three with positive integer lengths. |
| `Dense.Bill.billGap` | The labeling cost separates the XOR promises below $96552/95131$. |
| `TSP.Barrier.strictBounds`, `TSP.Barrier.commonCeiling` | At $x=79/80$ the common-weight test forces the metric threshold below $16443/16201$. |
| `TSP.Rates.uniformDecay`, `TSP.Rates.realUniformDecay` | Homogeneous polynomial comparisons for a single tree and a star at integer and real coordinates. |
| `TSP.Rates.mixture`, `TSP.Rates.weightedMixture` | Integer polynomial inequalities for the smaller mixtures. |
| `TSP.Parity.PortGraph.graphBound`, `TSP.Parity.PortGraph.graphCeiling` | The minority inequality and sublinear vertex-disjoint cycle packing force asymptotic density at least $3/2$ and a factor at most $36/35$. |
| `TSP.Parity.frameworkBound` | For $P$ ports, $V$ vertices and disjoint collision packing bounded by $b$, the incidence conditions imply $3P \le 2V+48+20b$. |
| `TSP.Mixed.decision`, `TSP.Mixed.ratios` | Given a realization, a cost test transfers the promise to metric, graphic and two-distance instances at the corresponding ratios. |
| `Fixture.graphicTours`, `Fixture.subcubicTours` | [Graphic tours and prescribed paths](TSP/Parity/GraphicGap.lean) give $30560/30357$ at degree four and $247525/246104$ at degree three. |
| `Fixture.twoTours`, `Fixture.twoSubcubicTours` | [Distances one and two](TSP/Parity/JumpGap.lean) give $403/402$ at unit degree four and $411/410$ at unit degree three. |
| `Fixture.scaledTours` | [Affine rescaling](TSP/Parity/TwoScale.lean) gives the corresponding factors for a strengthened triangle inequality. |

Lean starts from the regular XOR promise. The NP-hardness interpretation uses the external XOR theorem and the polynomial running time arguments in the paper.

## Proof outline

With $m$ balanced rows and $J$ checkers the baseline is $3J+4m$. Each mixed vertex pays for one change during majority rounding. Each failed row costs one more unit. Stars use $J=12m$, so the limiting costs per row are $40$ and $40+1/2$. Their ratio is $81/80$.

Each balanced row uses three occurrences. If $a=V/P$, the consistency cost is $9a$ per row, so the baseline is $9a+4$. A group with $u$ four-port trees and $w$ six-port trees has $a=(13u+20w)/(4u+6w)$.

| Graph | Vertices per port | Metric factor | Gap |
| --- | ---: | ---: | ---: |
| Stars | $4$ | $81/80=1.012500$ | 1.2500% |
| Three-port trees | $10/3$ | $69/68\approx1.014706$ | 1.4706% |
| Mixed trees with $(u,w)=(499,141)$ | $9307/2842$ | $96552/95131\approx1.014937$ | 1.4937% |

The common-weight test requires $24u<85w$. A gap above $1.5\%$ would require $u>12w$. Other choices of graph face a [structural bound](docs/paper/sections/barrier.tex). A port touching only small parts either forces a cycle or gives an even labeling that violates the minority inequality. Counting the edges joining the parts to the ports yields $a\ge 3/2-o(1)$ when every family of vertex-disjoint cycles has size $o(P)$.

| Stage | Lean |
| --- | --- |
| Pair stars and balance occurrences | [Islands](TSP/Parity/Islands.lean), [Source](TSP/Parity/Source.lean) |
| Build a connected flow and decode it | [Lift](TSP/Parity/Lift.lean), [Projection](TSP/Parity/Projection.lean) |
| Compute distances and compare orders | [Reduction](TSP/Parity/Reduction.lean), [Decision](TSP/Parity/Decision.lean), [Path](TSP/Parity/Path.lean) |
| Check the tree and star estimates over the reals | [RealIntervals](TSP/Parity/RealIntervals.lean) |
| Count even completions and prove decay | [Boundary](TSP/Parity/Boundary.lean), [Product](TSP/Parity/Product.lean) |
| Match trees, round labels and bound the ratio | [Mixture](TSP/Parity/Mixture.lean), [Bill](TSP/Parity/Bill.lean), [BarrierWeights](TSP/Parity/BarrierWeights.lean) |
| Connect mixed trees and compare orders | [Signing](TSP/Parity/TreeSigning.lean), [Packing](TSP/Parity/TreePacking.lean), [Network](TSP/Parity/BoardMetric.lean), [Reduction](TSP/Parity/TreeMetric.lean) |
| Bound the density and metric factor | [Density](TSP/Parity/Density.lean) |
| Transfer costs given a realization | [Decode](TSP/Decode.lean), [Mixed](TSP/Mixed.lean) |

## Prior work

Chlebík and Chlebíková give the regular XOR promise and develop weighted amplifiers for TSP. The parity construction measures disagreement by counting mixed vertices. The prescribed path proof uses Lavergne's duplicate-hub construction. The strengthened triangle inequality follows by adapting the affine transfer of Liu, Spalding-Jamieson and Zheng. [Literature and formal precedents](docs/prior-work.md)

## Verification

Lean and Mathlib are pinned at `v4.36.0`. Run from the repository root. [Verification guide](docs/verification.md)

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Comparator configuration](Palomar/comparator.json) · [Palomar metadata](Palomar/formalization.yaml)

## Layout

```text
TSP/      parity pairings, metric reductions, polynomial bounds and cost transfer
Palomar/  Challenge, Solution, Comparator configuration and metadata
docs/     manuscript, figures, result map, prior work and verification guide
scripts/  axiom audit, proof citation checks and integer calculations
```

[Library entry point](TSP.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
