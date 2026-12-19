# Prior work

## Regular XOR

Theorem 1 of [Chlebík and Chlebíková](https://eccc.weizmann.ac.il/report/2002/073/) supplies the hardness promise. For arbitrarily small fixed $\epsilon>0$, distinguishing at most $\epsilon m$ failures from at least $(1/2-\epsilon)m$ failures remains NP-hard with a fixed occurrence count per variable. [Lean's source definition](../TSP/Parity/Spec.lean) records the occurrence bijection. The reduction takes the promise as input.

## Metric TSP

[Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/2007.01409) give a randomized approximation algorithm with ratio strictly below $3/2$. In hardness reductions, the cost of keeping different occurrences of a variable consistent affects how much each failed equation changes the approximation ratio.

| Source | Metric threshold | Construction |
| --- | --- | --- |
| [Karpinski, Lampis and Schmied](https://arxiv.org/abs/1303.6437) | $123/122$ | A bi-wheel amplifier enforces consistency using bounded-degree constraints. |
| [Chlebík and Chlebíková](https://doi.org/10.1007/s10878-020-00659-0) | $117/116$ | Weights allow different costs for the constraints in the amplifier. |
| [Nagda, Raghavan and Thakurta, Section 4](https://arxiv.org/pdf/2509.18057v7#page=12) | $111/110$ | An equation gadget reduces the cost of representing a row of the sparse system. |
| [Lavergne](https://github.com/latentspacetime/tsp-inapproximability/blob/main/paper/proof_body.tex) | $105/104$ | Varying the spacing of contacts periodically lowers the average cost of the amplifier. |

The [parity construction](paper/sections/introduction.tex) assigns bits to edges. A mixed vertex pays for changing one minority occurrence. The [star bound](paper/sections/stars.tex) uses this charge for every labeling. The [mixed construction](paper/sections/compressed.tex) counts only the even labelings that can arise from a tour.

[`Star.pathTSP`](../Palomar/Solution.lean) and [`Board.paths`](../TSP/Parity/BoardMetric.lean) adapt the duplicate-hub construction from [Lavergne's path corollary](https://github.com/latentspacetime/tsp-inapproximability/blob/main/paper/proof_body.tex#L198-L204). In an integer metric on at least two cities, place a copy at distance one from the hub and copy its distances to all other cities. [Ending at the copy](../TSP/Parity/Path.lean) costs exactly as much as returning to the hub.

## Restricted metrics

[Papadimitriou and Yannakakis](https://doi.org/10.1287/moor.18.1.1) proved MAX SNP-hardness for distances one and two. [Karpinski and Schmied](https://doi.org/10.1051/ro/2014062) give thresholds of $673/672$ for subcubic unit edges and $685/684$ for subcubic graphic TSP.

[Liu, Spalding-Jamieson and Zheng](https://arxiv.org/abs/2611.09421) prove $2639/2634$ for unrestricted $(1,2)$-TSP. [`Fixture.scaledTours`](../Palomar/Solution.lean) adapts the affine transfer in their Corollary 1.2 to the [integer cost test](paper/appendices/transfer.tex). For integers $c>0$ and $d\ge 0$, replacing each off-diagonal length $\ell$ by $c\ell+d$ gives $\beta=(2c+d)/(2(c+d))$ for the strengthened triangle inequality. The [proof](../TSP/Parity/TwoScale.lean) uses the fixed number of steps in a tour or a prescribed path to compare costs in the original metric.

## Formal precedents

[Lavergne's certificate repository](https://github.com/latentspacetime/tsp-inapproximability) includes Lean proofs and independent verifiers for metric and graphic TSP. The [Lean library](../TSP.lean) here constructs its own pairings and derives the costs from regular XOR. The [proof map](results.md) links the metric constructions and cost tests to their Lean statements.
