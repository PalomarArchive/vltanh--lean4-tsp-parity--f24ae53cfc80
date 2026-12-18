# Proof guide and scope

The [manuscript](paper/main.pdf) uses the same minority inequality in different cost models. [The metric specification](../TSP/Parity/Spec.lean) describes the star construction through a complete distance table. [The transfer specification](../TSP/Defs.lean) asks for explicit maps into and out of target orders. The latter is a conditional result.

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
| Structural density bound | [TSP.Parity.barrier and framework_limit](../TSP/Parity/Density.lean) | A local even labeling forces a repeated hit or a large component. A maximum packing of collisions bounds the number of exceptional ports. Count the marked components and their incidences. |
| Common-weight ceiling | [TSP.Barrier.ceiling](../TSP/Parity/BarrierWeights.lean) | Evaluate the first listed option at the fixed cut. A lower bound in logarithmic coordinates rules out the offending slopes. |
| Mixed labeling gap | [Dense.Bill.reduction](../TSP/Parity/Bill.lean) | Use the mixed matching. Constant assignments preserve the balanced XOR cost, and majority rounding loses at most the mixed count. |
| Conditional transfer | [TSP.Mixed.transfer](../TSP/Mixed.lean) | Bound the trace on yes instances. Charge failed rows and minority changes to a ledger or to jump deficits on no instances. |
| Individual blocks | [TSP.Rates.uniformDecay and realUniformDecay](../Palomar/Solution.lean), [real interval proof](../TSP/Parity/RealIntervals.lean) | Reconstruct the tree and star recurrences, clear the interval substitution and check coefficient margins in the kernel. |
| Hardness applications | [Mathematical proof](paper/appendices/applications.tex) | The pairing, network and transfer arguments require the realization and complexity steps below. |

## Reading the statements

A regular XOR input labels the occurrences of each variable bijectively. Lean permits repeated variables in a row. The hard instances in [Chlebík and Chlebíková, Theorem 1](https://eccc.weizmann.ac.il/report/2002/073/download/) have distinct variables and satisfy this broader input condition. Each signed row tests an odd count of true literals. The [balancing lemma](../TSP/Parity/Source.lean) multiplies the error count by exactly four times the repetition count.

For the star, a tour omits the base city from the list and pays the last return. Any Hamiltonian cycle has such a representation by rotation. The order test needs a nonempty formula. The metric gap uses all positive occurrence counts and every sufficiently large repetition count for each count. The [distance update proof](../TSP/Parity/Reduction.lean) bounds candidate values considered. Its parameter is the number of balanced rows.

In the mixed model a boundary string records a bit per matched socket. The leaf bits follow from parity. The even mask at the hubs fixes the remaining bits, including the central edge in the six-port block. The Lean pairing result uses this representation. The connectivity and cycle statements following the matching theorem in the paper interpret the encoded graph by contracting its blocks.

The interval parameterization uses a nonnegative first coordinate and positive second coordinate. The right endpoint is included and the shared endpoint belongs to the interval on its left. The tree and star estimates use the same coefficient comparison over the integers and the reals. The specialization of the matching argument to the three-port tree is on paper. For the 499 and 141 mixture, Lean proves the real decay estimate and constructs a matching.

## Limits of the metric factor

The [density theorem](paper/sections/barrier.tex) concerns the metric cost $9a+4$ and a source gap of half a failure per row. Lean takes the direct-edge multiplicities, the port-to-component multiplicities and the component sizes as inputs. It assumes the degree and capacity inequalities, the minority bound on even labelings constant on each portless component, and a bound $b$ on collisions with disjoint supports. For $P$ ports and $V$ vertices, it proves

$$
3P \le 2V+48+20b, \qquad
R(V/P) \le \frac{36}{35} + \frac{48+20b}{100P}.
$$

The paper derives the incidence data by deleting port vertices. Each collision support contains a cycle, so a sublinear bound on vertex-disjoint cycles gives $b=o(P)$. For any sequence of such tables with $P$ tending to infinity, Lean proves the eventual density estimate and the upper limit of $36/35$ on the factor. The bound leaves open whether a graph family can approach $V/P=3/2$. It does not extend directly to weighted cut amplifiers.

For the particular trees with common weights, the cut at $79/80$ gives a stricter ceiling. The difference between $16443/16201\approx1.01493735$ and $96552/95131\approx1.01493730$ is exactly $81/1541217331$.

## Comparing metrics

The checker density $A/H=3a$ counts checker pairs per row. [TSP.Mixed.limits](../TSP/Mixed.lean) evaluates the cost formula for the star, the three-port tree and the mixed construction. For stars $A/H=12$, so the half-unit baselines for metric, graphic of maximum degree four and graphic of maximum degree three are $80$, $180$ and $208$. The factors are $81/80=1.0125$, $181/180\approx1.005556$ and $209/208\approx1.004808$.

The [metric hardness theorem](paper/sections/applications.tex) concerns tours and paths with prescribed endpoints. [The application appendix](paper/appendices/applications.tex) gives the restricted variants. The two-distance proof uses the unrestricted minority inequality for stars because deleting length-two steps can leave odd degrees.

## Scope of the mixed reduction

* The labeling objective charges a baseline, mixed vertices and rows of even selected count. It contains no connectedness charge. A labeling optimum cannot itself be passed to a TSP solver.
* A [realization](../TSP/Defs.lean) must produce a metric, an order for each assignment, a trace with joining and rounding bounds, and a readout for every order. The full application needs the sign paths, the choice of paired occurrence slots, the global component count and their connection to the costs of actual tours. The graphic and degree restrictions, path modifications and jump accounting must hold for these same target graphs.
* [Local covers](../TSP/Gadgets.lean), [decoding](../TSP/Decode.lean), [cost arithmetic](../TSP/Budget.lean) and [affine rescaling](../TSP/Rescale.lean) supply parts of this proof.
* [TSP.transfer](../TSP/Transfer.lean) makes exclusion relative to a source hardness predicate and the efficiency of the composed decision procedure. Lean does not establish NP-hardness of regular XOR or polynomial running time in a machine model. These complexity steps apply to the star case as well.

## Checks and comparison with the paper

[Audit.lean](../scripts/Audit.lean) imports the library and the Solution with proof bodies visible. It checks every declaration for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. It writes the proof dependencies of the named results to `.lake/route_deps.tsv`. [check_sync.py](../scripts/check_sync.py) reads the TeX inputs, pairs labeled statements with proofs and compares their citations with this table. The application theorem has a paper proof. The audit compares dependencies. It cannot determine whether the individual proof steps express the same argument.

[Local verification](verification.md) covers the integer calculations and proof replay in Lean and NanoDa.

## Further formalization

The direct route to the stronger metric theorem is to express the star network lemma over a general signed incidence structure. It needs an equal split of signs, the minority bound for legal labels and a bound on disjoint closed sets. Instantiating these hypotheses from the mixed matching would connect the labeling gap to the common-hub tour construction. The degree-constrained versions use paired stems and need their own component argument.
