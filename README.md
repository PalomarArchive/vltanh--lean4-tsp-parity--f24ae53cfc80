# A parity framework for approximation hardness in TSP, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-tsp-approximation-hardness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-tsp-approximation-hardness/actions/workflows/lean.yml?query=branch%3Amain)

How much does a tour have to pay when occurrences of the same Boolean variable disagree? Pairing stars gives a reduction from regular ternary XOR to the metric traveling salesman problem (TSP). Lean proves the gap for tours and paths with prescribed endpoints at every rational factor from $1$ up to but excluding **$81/80$**. Mixing trees raises the threshold to **$96552/95131$** for a labeling problem. The manuscript gives the construction that realizes this stronger bound by tours. [Manuscript (PDF)](docs/paper/main.pdf) · [Manuscript source](docs/paper/) · [Regular XOR promise](https://eccc.weizmann.ac.il/report/2002/073/)

![A star with a port at its center, a four-port tree with one hub, and a six-port tree with adjacent hubs. Each leaf has three free sockets.](docs/figures/blocks.svg)

*Each orange tip represents a literal occurrence. Matching the teal sockets joins the blocks into a variable graph. From left to right, the cost in vertices per occurrence is $4$, $13/4$, and $20/6$.*

## Definitions

Label each edge and port by a bit. A vertex is **mixed** if it sees both bits. A labeling is **even** if every vertex sees an even number of ones. If $d$ of the $2K$ ports carry a one, rounding to the majority changes $\min(d,2K-d)$ occurrences. The key inequality is

$$
\#\{\text{mixed vertices}\}\ \ge\ \min(d,2K-d).
$$

Stars satisfy the inequality for every labeling of a suitable pairing. For the trees it suffices to test even labelings, because a tour has even degree at every vertex. [Star pairing](TSP/Parity/Spec.lean) · [Even completions](TSP/Parity/Groups.lean) · [Cost transfer](TSP/Defs.lean)

## Results

The Challenge states the bounds independently of the proof library. The Solution gives the proofs in `Star`, `Dense` and `TSP`. [Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) · [Result and proof map](docs/results.md)

| Declaration | Statement |
| --- | --- |
| `Star.arbitrarilyLarge` | Connected star pairings satisfy the minority inequality and bounds on disjoint closed trails and edge sets. |
| `Star.unboundedGap`, `Star.xorGap`, `Star.compareCost` | A balanced XOR instance gives a network whose approximate connected even flows distinguish the promises. |
| `Star.metricTSP`, `Star.pathTSP` | An explicit integer metric gives the cost test for tours and prescribed paths below $81/80$. |
| `Star.ratio99` | The metric test applies in particular at $99/98$. |
| `Dense.Block.profileIdentity` | The block profile sums the best even completion of each boundary string. |
| `TSP.Barrier.realDecay`, `Dense.mixedGraph` | Joint decay for $499$ four-port trees and $141$ six-port trees yields a pairing with the even minority inequality and a bound on disjoint edge sets. |
| `Dense.Bill.billGap` | The labeling cost separates the XOR promises below $96552/95131$. |
| `TSP.Barrier.strictBounds`, `TSP.Barrier.commonCeiling` | At $x=79/80$ the common-weight test forces the metric threshold below $16443/16201$. |
| `TSP.Rates.uniformDecay`, `TSP.Rates.mixture`, `TSP.Rates.weightedMixture` | Integer polynomial inequalities certify individual blocks and additional mixtures. |
| `TSP.Mixed.decision`, `TSP.Mixed.ratios` | Given a realization, a cost test transfers the promise to metric, graphic and two-distance instances at the corresponding ratios. |

For the mixed construction, the Lean proof stops before joining components into tours. The [application proof](docs/paper/appendices/applications.tex) supplies the realization. The NP-hardness interpretation uses the external XOR theorem and polynomial-time arguments on paper.

## Proof outline

With $m$ balanced rows and $J$ checkers the baseline is $3J+4m$. Each mixed vertex pays for one change during majority rounding. Each failed row costs one more unit. Stars use $J=12m$, so the limiting costs per row are $40$ and $40+1/2$. Their ratio is $81/80$.

A block with $V$ vertices and $P$ ports uses $3V/P$ checkers per row. The limiting factor becomes

$$
1+\frac{1}{2(4+9V/P)}.
$$

The four-port tree is the cheapest of the pictured blocks, but its weighted count is too large near a balanced cut. Multiplying the block counts before estimating them lets the six-port tree offset this excess. The mixture uses $9307$ vertices for $2842$ ports, giving $96552/95131$.

| Stage | Lean |
| --- | --- |
| Pair stars and balance occurrences | [Islands](TSP/Parity/Islands.lean), [Source](TSP/Parity/Source.lean) |
| Build a connected flow and decode it | [Lift](TSP/Parity/Lift.lean), [Projection](TSP/Parity/Projection.lean) |
| Compute distances and compare orders | [Reduction](TSP/Parity/Reduction.lean), [Decision](TSP/Parity/Decision.lean), [Path](TSP/Parity/Path.lean) |
| Count even completions and prove decay | [Boundary](TSP/Parity/Boundary.lean), [Product](TSP/Parity/Product.lean) |
| Match trees, round labels and bound the ratio | [Mixture](TSP/Parity/Mixture.lean), [Bill](TSP/Parity/Bill.lean), [BarrierWeights](TSP/Parity/BarrierWeights.lean) |
| Transfer costs given a realization | [Decode](TSP/Decode.lean), [Mixed](TSP/Mixed.lean) |

## Prior work

Chlebík and Chlebíková give the regular XOR promise and develop weighted amplifiers for TSP. The parity construction measures the cost of disagreement by counting mixed vertices. [Literature and formal precedents](docs/prior-work.md)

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
