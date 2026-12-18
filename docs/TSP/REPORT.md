# Proof guide and scope

The [manuscript](../../paper/parity_tsp.pdf) uses the same minority inequality in different cost models. [The metric specification](../../Parity/Spec.lean) describes the star construction through a complete distance table. [The transfer specification](../../TSP/Defs.lean) asks for explicit maps into and out of target orders. The latter is a conditional result.

## Results and proof arguments

| Statement | Lean proof | Argument and dependencies |
| --- | --- | --- |
| Star pairing | [Star.rich](../../Parity/Islands.lean) | Count boundary strings by split triples. The binomial mode and a summable tail bound the number of violations. Add weighted counts of short trails and short sets before choosing the pairing. |
| Metric reduction | [Star.reduction](../../Parity/Decision.lean) | Sign the star pairing by matching socket pairs. Apply the network bounds to the balanced rows. Expand and shortcut walks, compute distances by bounded iteration and compare the promised costs. |
| Network lemma | [Star.upper](../../Parity/Lift.lean), [Star.lower](../../Parity/Projection.lean) | A maximum packing of closed sets prices the extra rails. The path parity argument loses at most eight per checker pair and ten per row. |
| Prescribed paths | [Star.path_reduction](../../Parity/Path.lean) | Duplicate the hub at distance one. An interior order of a path corresponds to a tour of the same cost. |
| Joint real decay | [TSP.Mix.decay](../../Parity/Product.lean) | The [homogeneous substitution](../../Parity/Bridge.lean) bounds each maximum by a coefficient envelope. A weighted linear inequality and the logarithm bound control the product. |
| Integer mixtures | [TSP.Rates.mixture and weightedMixture](../../palomar/TSPBounds/Solution.lean) | Compare integer homogeneous polynomials for the specified mixtures. The weighted arithmetic and geometric mean argument uses Euclidean descent. |
| Matching the blocks | [Dense.graph](../../Parity/Mixture.lean) | [Boundary maxima](../../Parity/Boundary.lean) and joint decay bound compatible bad pairs. The binomial tail after twice the mode is geometric. Counting disjoint sets uses the same random bijection. |
| Common-weight ceiling | [TSP.Barrier.ceiling](../../Parity/BarrierWeights.lean) | Evaluate the first listed option at the fixed cut. A lower bound in logarithmic coordinates rules out the offending slopes. |
| Mixed labeling gap | [Dense.Bill.reduction](../../Parity/Bill.lean) | Use the mixed matching. Constant assignments preserve the balanced XOR cost, and majority rounding loses at most the mixed count. |
| Conditional transfer | [TSP.Mixed.transfer](../../TSP/Mixed.lean) | Bound the trace on yes instances. Charge failed rows and minority changes to a ledger or to jump deficits on no instances. |
| Individual blocks | [TSP.Rates.uniformDecay](../../palomar/TSPBounds/Solution.lean) | Reconstruct the tree and star recurrences, clear the interval substitution and check coefficient margins in the kernel. |
| Hardness applications | [Mathematical proof](../../paper/applications.tex) | The pairing, network and transfer arguments require the realization and complexity steps below. |

## Reading the statements

A regular XOR input labels the occurrences of each variable bijectively. Lean permits repeated variables in a row. The hard instances in [Chlebík and Chlebíková, Theorem 1](https://eccc.weizmann.ac.il/report/2002/073/download/) have distinct variables and satisfy this broader input condition. Each signed row tests an odd count of true literals. The [balancing lemma](../../Parity/Source.lean) multiplies the error count by exactly four times the repetition count.

For the star, a tour omits the base city from the list and pays the last return. Any Hamiltonian cycle has such a representation by rotation. The order test needs a nonempty formula. The metric gap uses all positive occurrence counts and every sufficiently large repetition count for each count. The [distance update proof](../../Parity/Reduction.lean) bounds candidate values considered. Its parameter is the number of balanced rows.

In the mixed model a boundary string records a bit per matched socket. The leaf bits follow from parity. The even mask at the hubs fixes the remaining bits, including the central edge in the six-port block. The Lean pairing result uses this representation. The connectivity and cycle statements following the matching theorem in the paper interpret the encoded graph by contracting its blocks.

The integer parameterization uses a nonnegative first coordinate and positive second coordinate. The right endpoint is included and the shared endpoint belongs to the interval on its left. Real decay for the 499 and 141 mixture has a direct Lean proof. The appendix uses a real extension of the integer single-tree calculation and a separate specialization of the matching proof on paper.

## Where the stronger TSP argument remains open in Lean

* The labeling objective charges a baseline, mixed vertices and rows of even selected count. It contains no connectedness charge. A labeling optimum cannot itself be passed to a TSP solver.
* A [realization](../../TSP/Defs.lean) must produce a metric, an order for each assignment, a trace with joining and rounding bounds, and a readout for every order. The full application needs the sign paths, the choice of paired occurrence slots, the global component count and their connection to the costs of actual tours. The graphic and degree restrictions, path modifications and jump accounting must hold for these same target graphs.
* [Local covers](../../TSP/Gadgets.lean), [decoding](../../TSP/Decode.lean), [cost arithmetic](../../TSP/Budget.lean) and [affine rescaling](../../TSP/Rescale.lean) supply parts of this proof. [TSP.Mixed.limits](../../TSP/Mixed.lean) is a statement about the ratios of baselines. A baseline identity does not prove that its realization exists.
* [TSP.transfer](../../TSP/Transfer.lean) makes exclusion relative to a source hardness predicate and the efficiency of the composed decision procedure. Lean does not establish NP-hardness of regular XOR or polynomial running time in a machine model. These complexity steps apply to the star case as well.

At the common-weight ceiling the remaining numerical distance from the mixed labeling ratio is exactly 81/1541217331. The obstruction applies to the stated rate test at 79/80. It places no bound on unrelated approximation reductions.

## Checks and comparison with the paper

[Audit.lean](../../scripts/Audit.lean) imports each library and solution module with proof bodies visible. It checks every declaration for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the proof dependencies of the named results to `.lake/route_deps.tsv`. [check_sync.py](../../scripts/check_sync.py) reads the TeX inputs, pairs labeled statements with proofs and compares their citations with this table. The application theorem is the explicitly tracked gap. The checks compare dependencies. Verifying that individual proof steps express the same argument requires reading the constructions.

The [local verification commands](../../README.md#reproduce) include independent integer enumeration and sandboxed comparisons by Lean and NanoDa. Only the independent challenges contain proof placeholders. The proof dependencies in the table agree with the citations in the paper for the formalized statements.

## Related work

The literature check on 18 December 2026 covered [weighted amplifiers](https://doi.org/10.1007/s10878-020-00659-0), [bounded-degree constructions](https://arxiv.org/abs/1303.6437), the [111/110 metric bound](https://arxiv.org/abs/2509.18057v7), and [certificates for metric and graphic TSP](https://github.com/latentspacetime/tsp-inapproximability). The last repository includes independent formal and computational work. Its code is outside the proof dependencies. [Liu, Spalding-Jamieson and Zheng](https://arxiv.org/abs/2611.09421) discuss the strengthened triangle inequality. These comparisons supply context for the reductions. The only external hardness input used here is the regular XOR promise.

## Further formalization

The direct route to the stronger metric theorem is to express the star network lemma over a general signed incidence structure. It needs an equal split of signs, the minority bound for legal labels and a bound on disjoint closed sets. Instantiating these hypotheses from the mixed matching would connect the labeling gap to the common-hub tour construction. The degree-constrained versions use paired stems and need their own component argument.
