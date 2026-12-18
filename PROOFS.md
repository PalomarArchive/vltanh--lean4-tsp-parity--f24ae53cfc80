# What the Lean development establishes

## The independent metric reduction

[The proof guide for the Mathlib project](parity/README.md) follows the unconditional existence proof, graph construction, integer metric and Hamiltonian tour comparison. The bound is strict below 81/80. The checker model uses a common hub. All results below describe the separate root project for the manuscript templates.

## Root certificates

The three unconditional [Palomar statements](Challenge.lean) have matching proofs in [Solution.lean](Solution.lean). See [the submission record](PALOMAR.md) for the scope of each theorem. No external Lean packages are required.

## The stronger metric construction

- [Profiles](TSP/Profiles.lean) enumerates the ordered arm counts and every even mask of hub connections. It derives the profile lists with their multiplicities from these choices. The list equalities use kernel computation.
- [Compressed](TSP/Compressed.lean) defines the local coefficient envelopes and proves strict contraction for the product with exponents 7 and 2 on three intervals. The proof uses a mixed product comparison of degree 100.
- [Mean](TSP/Mean.lean) proves a two-point weighted arithmetic–geometric mean inequality on natural numbers by an addition chain. [Weighted](TSP/Weighted.lean) applies it with exponents 46 and 13 using the two separate upper intervals in Section 15. The solution substitutes the enumerated profiles and raises the inequalities to every positive power.
- [compressed.py](scripts/compressed.py) independently generates the Pareto lists, checks the integer comparisons and evaluates both sets of cost ratios as exact fractions. The [cross-check](scripts/check_profiles.py) compares both generated lists with the Lean tables and independently enumerates all 4,096 and 524,288 internal edge strings. All certificate comparisons are exact.

These results concern the exact envelopes specified by the definitions. The interpretation of the local bit enumeration as a bound on the event of a bad matching, and the transfer to the new graph sizes in Sections 14–15, are mathematical arguments in the paper. The older conditional reduction theorems still use the single-template constants. They are separate from the submission.

Section 16 bounds the performance of the specific two-block calculation from above. The rational inequalities are checked in [barrier.py](scripts/barrier.py). The supporting-plane argument and this ceiling are outside the Lean statements.

## Dependency map

| Paper | Lean files | Proved in Lean |
| --- | --- | --- |
| §2 | [Balance](TSP/Balance.lean) | The four signed copies preserve truth value, and the total violated count scales by four. Duplication scales any score by two. |
| §§3–4, Appendix A | [Homogeneous](TSP/Homogeneous.lean), [Intervals](TSP/Intervals.lean), [Block](TSP/Block.lean) | Polynomial operations preserve homogeneous evaluation. The four coefficient comparisons hold. The tree recurrence and star triple counts give the listed input polynomials, with their shifts and padding. The four RHS tables match the binomial recurrences. |
| §§4, 12 | [Quantitative](TSP/Quantitative.lean), [Amplifier](TSP/Amplifier.lean), [Tail](TSP/Tail.lean) | Explicit integer margin inequalities, local and total star bounds, necessary inequalities for violations, graph-to-port decoding, and finite first-moment selection given bounds for the individual counts. |
| §§6–9 | [Local](TSP/Local.lean), [Decode](TSP/Decode.lean), [Budget](TSP/Budget.lean) | Rail parity, isolated-component credits, weighted local bounds, global majority decoding for a permutation of labelled slots, and the score bound for each valid ledger. |
| §§7, 9 | [Completeness](TSP/Completeness.lean) | Costs for the four truth profiles, a long-cycle count from edge capacity, and a cost bound for supplied component traces. |
| §§11–13 | [Gadgets](TSP/Gadgets.lean) | The checker endpoint patterns under the path-cover constraints, explicit paths in both gadgets, the checker charge and the two stem deficits. |
| §§9–13 | [Problem](TSP/Problem.lean), [Transfer](TSP/Transfer.lean), [Assembly](TSP/Assembly.lean), [Rescale](TSP/Rescale.lean) | Integer metric targets, tour and path costs, the approximation-to-decision implication, all five conditional limits, the two original special cases and the affine cost change for the strengthened triangle inequality. |

## Reading the separate conditional transfer theorem

For a proposed ratio $p/q$ with $q>0$, set $k=2p+2q+1$. Here $k$ controls precision. It differs from the port count parameter in the paper. The source promise uses $ε=1/(42k)$. Write $D$ for the denominator of a limit $(D+1)/D$ and $M$ for the number of equations multiplied by the scaling rate.

1. `Construction.small` produces a tour whose scaled price is at most $(kD+2)M$ in the yes case.
2. `Construction.large` shows that every tour has scaled price at least $k(D+1)M-2M$ in the no case. This uses the decoded assignment extracted from its ledger or jump counts.
3. `separate` proves $p(kD+2)+2q<qk(D+1)$ using the strict ratio hypothesis. The two ranges are separated for any solver meeting its approximation guarantee.
4. `Construction.accept` is the actual comparison performed on the solver output. Its correctness contradicts the source hardness premise when the comparison after composition belongs to the supplied class of efficient decision procedures.

The graph-facing theorem `reduction` takes a `Realization` for each input. Its two directions are represented by a trace for every assignment and a readout for every tour. The five named bounds expose the slightly shorter `Construction` interface. `Realization.compile` discharges the latter from the former. The predicate `Excluded` is a conditional incompatibility with an efficient gap decision procedure. It does not define a Turing-machine model or prove P ≠ NP.

## Remaining obligations for the denser manuscript templates

- **Random matching.** Connect actual pairings to the local recurrences and show the class-by-class first-moment bounds. This includes the compatibility probability, estimates for short cycles and forbidden pairs, and simultaneous existence. The real-variable extension and the exponential inequality in the [quantitative note](paper/quantitative.md) are mathematical arguments outside Lean.
- **Graph construction.** Construct the signed paths, pair occurrence slots with the required girth bound and implement every target graph. Prove the graph produces the trace and wiring data for each source assignment and candidate tour. Account for connectivity, actual subdivision paths, path endpoints and degree restrictions. The statements about local degree counts and additive budgets take their listed hypotheses explicitly.
- **Complexity.** Instantiate the fixed-occurrence source gap, formalize polynomial time and verify polynomial-time construction and composition. The current class of efficient procedures and the source hardness premise are parameters.
- **Scope.** The certificate computations and theorems about a supplied witness are independently checkable. The existence of a uniform family of such witnesses for the proposed reduction is the central outstanding formalization task.

## Checks

[Audit.lean](Audit.lean) reports dependencies. Exact tables are compared to the Python computations by [check.sh](scripts/check.sh). The first script counts the ten-vertex block in two ways, with agreement on 142 monomials representing 2,097,152 assignments. The second checks all 8,192 labelled star assignments, enumerates path covers and tests 912 subcubic checker profiles. These independent calculations complement the proofs about the formal recurrences.
