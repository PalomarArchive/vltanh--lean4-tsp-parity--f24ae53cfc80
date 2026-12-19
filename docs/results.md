# Proof guide and scope

The [manuscript](paper/main.pdf) uses the same minority inequality in different cost models. [The metric specification](../TSP/Parity/Spec.lean) describes the star construction. The [signed network](../TSP/Parity/BoardMetric.lean) takes the mixed construction through the distance table and the comparison of tours and paths. [The transfer specification](../TSP/Defs.lean) asks for explicit maps into and out of target orders. The [order test](../TSP/Parity/Compare.lean) uses the resulting cost inequalities.

## Results and proof arguments

| Statement | Lean proof | Argument and dependencies |
| --- | --- | --- |
| Star pairing | [Star.rich](../TSP/Parity/Islands.lean) | Count boundary strings by split triples. The binomial mode and a summable tail bound the number of violations. Add weighted counts of short trails and short sets before choosing the pairing. |
| Metric reduction | [Star.reduction](../TSP/Parity/Decision.lean) | Sign the star pairing by matching socket pairs. Apply the network bounds to the balanced rows. Expand and shortcut walks, compute distances by bounded iteration and compare the promised costs. |
| Network lemma | [Star.upper](../TSP/Parity/Lift.lean), [Star.lower](../TSP/Parity/Projection.lean) | A maximum packing of closed sets prices the extra rails. The path parity argument loses at most eight per checker pair and ten per row. |
| Prescribed paths | [Star.path_reduction](../TSP/Parity/Path.lean) | Duplicate the hub at distance one. An interior order of a path corresponds to a tour of the same cost. |
| Joint real decay | [TSP.Mix.decay](../TSP/Parity/Product.lean) | The [homogeneous substitution](../TSP/Parity/Bridge.lean) bounds each maximum by a coefficient envelope. A weighted linear inequality and the logarithm bound control the product. |
| Integer mixtures | [TSP.Rates.mixture and weightedMixture](../Palomar/Solution.lean) | Compare integer homogeneous polynomials for the specified mixtures. The weighted arithmetic and geometric mean argument uses Euclidean descent. |
| Matching the blocks | [Dense.graph](../TSP/Parity/Mixture.lean) | [Boundary maxima](../TSP/Parity/Boundary.lean) and joint decay bound compatible bad pairs. The binomial tail after twice the mode is geometric. Counting disjoint sets uses the same random bijection. |
| Structural density bound | [PortGraph.finite_bound and graph_limit](../TSP/Parity/GraphLimit.lean) | [Partition the graph](../TSP/Parity/PortGraph.lean), [lift the labelings](../TSP/Parity/GraphLabels.lean) and [find cycles in collision supports](../TSP/Parity/GraphCycles.lean). Apply the [incidence bound](../TSP/Parity/Density.lean). |
| Common-weight ceiling | [TSP.Barrier.ceiling](../TSP/Parity/BarrierWeights.lean) | Evaluate the first listed option at the fixed cut. A lower bound in logarithmic coordinates rules out the offending slopes. |
| Mixed labeling gap | [Dense.Bill.reduction](../TSP/Parity/Bill.lean) | Use the mixed matching. Constant assignments preserve the balanced XOR cost, and majority rounding loses at most the mixed count. |
| Three-port metric reduction | [Single.reduction](../TSP/Parity/SingleMetric.lean) | [Count completions](../TSP/Parity/SingleCount.lean), [evaluate the polynomials](../TSP/Parity/SinglePoly.lean) and [choose a matching](../TSP/Parity/SingleMatching.lean). [Sign the trees](../TSP/Parity/SingleSigning.lean), [decode even labels](../TSP/Parity/SingleLabels.lean) and [bound closed sets](../TSP/Parity/SinglePacking.lean). |
| Mixed metric reduction | [Dense.Tree.reduction](../TSP/Parity/TreeMetric.lean) | [Sign the tree edges](../TSP/Parity/TreeSigning.lean), [identify even labelings](../TSP/Parity/TreeLabels.lean) and [pack disjoint regions](../TSP/Parity/TreePacking.lean). Apply the network bounds to get tours and duplicate the hub for paths. |
| Weighted degree three | [Weighted.preserve and Dense.Tree.weighted](../TSP/Parity/WeightedGap.lean) | The [weighted path construction](../TSP/Parity/Weighted.lean) realizes the explicit distance formula. [Projection and shortcutting](../TSP/Parity/WeightedOrder.lean) give the cost comparison in each direction. |
| Signed network | [Board.upper](../TSP/Parity/BoardUpper.lean), [Board.lower](../TSP/Parity/BoardLower.lean) | Join disconnected pieces by doubling exit rails. Recover a Boolean assignment using the parity of the expanded walk and the cost of isolated vertices. |
| Conditional transfer | [TSP.Mixed.transfer](../TSP/Mixed.lean) | Bound the trace on yes instances. Charge failed rows and minority changes to a ledger or to jump deficits on no instances. |
| Individual blocks | [TSP.Rates.uniformDecay and realUniformDecay](../Palomar/Solution.lean), [real interval proof](../TSP/Parity/RealIntervals.lean) | Reconstruct the tree and star recurrences, clear the interval substitution and check coefficient margins in the kernel. |
| Graphic metrics | [Fixture.graphic_four and Fixture.graphic_three](../TSP/Parity/GraphicGap.lean) | [Connect the variables](../TSP/Parity/Cyclic.lean), [join the pieces](../TSP/Parity/GraphicAssign.lean) and [charge the expanded tour](../TSP/Parity/GraphicBill.lean). The [order test](../TSP/Parity/Compare.lean) applies at adjacent endpoints. |
| Two distances | [Fixture.jump_four and Fixture.jump_three](../TSP/Parity/JumpGap.lean) | Place signed occurrences, assemble the graph, cover components by paths and round using degree deficits. [Fixture.scaled_test](../TSP/Parity/TwoScale.lean) handles the strengthened triangle inequality. |

## Reading the statements

A regular XOR input labels the occurrences of each variable bijectively. Lean permits repeated variables in a row. The hard instances in [Chlebík and Chlebíková, Theorem 1](https://eccc.weizmann.ac.il/report/2002/073/download/) have distinct variables and satisfy this broader input condition. Each signed row tests an odd count of true literals. The [balancing lemma](../TSP/Parity/Source.lean) multiplies the error count by exactly four times the repetition count.

For the star, a tour omits the base city from the list and pays the last return. Any Hamiltonian cycle has such a representation by rotation. The order test needs a nonempty formula. The metric gap uses all positive occurrence counts and every sufficiently large repetition count for each count. The [distance update proof](../TSP/Parity/Reduction.lean) bounds candidate values considered. Its parameter is the number of balanced rows.

In the mixed model a boundary string records a bit per matched socket. The leaf bits follow from parity. The even mask at the hubs fixes the remaining bits, including the central edge in the six-port block. The graph proof identifies these choices with even edge labels and counts the selected matching edges in each closed region. Each group has even degree, and some matching edge must occur because each block is a tree.

The interval parameterization uses a nonnegative first coordinate and positive second coordinate. The right endpoint is included and the shared endpoint belongs to the interval on its left. The tree and star estimates use the same coefficient comparison over the integers and the reals. The [matching argument](../TSP/Parity/DenseExistence.lean) uses the same probability estimates for both block sizes. For the three-port tree each socket string contributes a sum over its even completions. For the mixture each block contributes only its maximum.

### Tree witnesses and cost gaps

[`Single.singleTours`, `Dense.Tree.mixedTours` and `Dense.Tree.ratio68`](../Palomar/Challenge.lean) each assert [`Board.Reduction`](../TSP/Parity/BoardMetric.lean). For a given factor $p/q$, the theorem fixes the number $r=\ell+1>4$ of links in each subdivided path. For every positive occurrence count $D$ and arbitrarily large repetition counts $t$, there exists a finite shape with a signing and a polarity-preserving slot bijection. The same choice works for every regular XOR instance with $D$ occurrences per variable and $m>0$ rows.

`Board.Output` guarantees integer metrics, bounds on cities and roads, and a cost gap for both tours and paths with prescribed endpoints. Write $M=4tm$ and $U=(Ar+B)M$. In a yes instance some order has cost $C$ with $HC\le U$. In a no instance every order satisfies $qHC>pU$. Thus testing $qHC\le pU$ distinguishes the promises given a $p/q$-approximate order.

| Result | Factor $p/q$ | $(H,A,B)$ | Blocks used in the proof |
| --- | --- | --- | --- |
| `Single.singleTours` | $1\le p/q<69/68$ | $(1,68,4)$ | Three-port trees |
| `Dense.Tree.mixedTours` | $1\le p/q<96552/95131$ | $(1421,95131,2845)$ | Four-port and six-port trees |
| `Dense.Tree.ratio68` | $68/67$ | $(1421,95131,2845)$ | Specialization of `Dense.Tree.mixedTours` |

[`Board.Shape`](../TSP/Parity/Board.lean) supplies the load function separately from the edge endpoints and port attachments. `Board.Balanced` tests whether this function returns two at every vertex for each sign. Even a constant load of two passes that test for any signing. `Board.Reduction` requires neither an incidence formula for the load nor a decomposition into tree blocks.

For the proof witnesses, [`Single.tally`](../TSP/Parity/SingleShape.lean) and [`Dense.Tree.tally`](../TSP/Parity/TreeIncidence.lean) establish `Board.Tally`. Taking the weight function to be the indicator of a vertex identifies its load with the sum over incident edge ends and attached ports. The [three-port signing](../TSP/Parity/SingleSigning.lean) and [mixed signing](../TSP/Parity/TreeSigning.lean) therefore give two incidences of each sign at every vertex of their respective graphs.

## Limits of the metric factor

The [density theorem](paper/sections/barrier.tex) concerns the metric cost $9a+4$ and a source gap of half a failure per row. Take a loopless multigraph with four incidences per vertex satisfying the minority inequality on even labelings. Let $b$ bound the number of vertex-disjoint cycles, counting a parallel pair as a cycle. For $P\ge 8$ ports and $V$ vertices, Lean proves

$$
3P \le 2V+48+20b, \qquad
R(V/P) \le \frac{36}{35} + \frac{48+20b}{100P}.
$$

Delete the port vertices and partition the rest into sets of size $s$ spanning at least $s-1$ edges with no edges between sets. Every collision support contains at least as many edges as vertices, so it contains a cycle. For any sequence with $P$ tending to infinity and $b=o(P)$, Lean proves the eventual density estimate and the upper limit of $36/35$ on the factor. The bound leaves open whether a graph family can approach $V/P=3/2$. It does not extend directly to weighted cut amplifiers.

For the particular trees with common weights, the cut at $79/80$ gives a stricter ceiling. The difference between $16443/16201\approx1.01493735$ and $96552/95131\approx1.01493730$ is exactly $81/1541217331$.

## Comparing metrics

The checker density $A/H=3a$ counts checker pairs per row. [TSP.Mixed.limits](../TSP/Mixed.lean) evaluates the cost formula for the star, the three-port tree and the mixed construction. For stars $A/H=12$, so the half-unit baselines for metric, graphic of maximum degree four and graphic of maximum degree three are $80$, $180$ and $208$. The factors are $81/80=1.0125$, $181/180\approx1.005556$ and $209/208\approx1.004808$.

The [metric hardness theorem](paper/sections/applications.tex) covers tours and paths with prescribed endpoints even for positive integer edge lengths in graphs of maximum degree three. [The application appendix](paper/appendices/applications.tex) gives the restricted variants. The two-distance proof uses the unrestricted minority inequality for stars because deleting length-two steps can leave odd degrees.

## From mixed labels to orders

The labeling cost omits connectivity. For the metric construction, all equations meet a common hub. The [joining argument](../TSP/Parity/BoardService.lean) charges each doubling to a disjoint closed region. Conversely, the [walk projection](../TSP/Parity/BoardDecode.lean) assigns a different extra pair of traversals to each vertex without incident single rails. This pays for rounding even in the isolated case.

With $M$ balanced rows, $J=18614kn$ checker pairs and $5684kn=3M$, multiply costs by $1421$. The baseline is $95131M$, joining costs at most $3M$, and projection loses at most $125894M$. With $r$ links per path, the promised costs are bounded above by $(95131r+2845)M$ and below by $(96552r-128736)M$ respectively. The distance table uses the same cap as for stars. The [metric theorem](../TSP/Parity/BoardMetric.lean) fixes the graph and signs before the instance, bounds the cities and roads, and gives the threshold test.

For the [restricted metrics](paper/appendices/applications.tex), the [routing lemma](../TSP/Parity/PartCount.lean) places occurrences of the same polarity so that a single bound controls disjoint pieces for every assignment. The [graphic construction](../TSP/Parity/GraphicGap.lean) connects the variables by cyclic XOR rows and joins components by doubling unit edges. The [reverse bound](../TSP/Parity/GraphicBill.lean) pays for isolated vertices with repeated rail traversals. This gives $30560/30357$ at degree four and $247525/246104$ at degree three. The [two-distance construction](../TSP/Parity/JumpGap.lean) counts missing incidences after deleting jumps, giving $403/402$ and $411/410$. [Affine rescaling](../TSP/Parity/TwoScale.lean) transports the test to a strengthened triangle inequality. The NP-hardness of regular XOR and polynomial running time in a machine model are external.

## Checks and comparison with the paper

[Audit.lean](../scripts/Audit.lean) imports the library and the Solution with proof bodies visible. It checks every declaration for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the proof dependencies of the named results to `.lake/route_deps.tsv`. [check_sync.py](../scripts/check_sync.py) reads the TeX inputs, pairs labeled statements with proofs and compares their citations with this table. It checks the factors against the Lean cost limits and computes the rounded decimals and percentage gaps by rational arithmetic. Comparing individual proof steps requires reading both proofs.

[Local verification](verification.md) covers the integer calculations and proof replay in Lean and NanoDa.
