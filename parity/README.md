# Parity graphs and a gap reduction to symmetric metric TSP

This Lean 4.36.0 project proves two unbounded results. The [independent challenge](Challenge.lean) gives all definitions used by the six selected statements. The [solution](Solution.lean) imports the proofs separately. The two main declarations are `Star.arbitrarilyLarge` and `Star.metricTSP`. The declaration `Star.ratio99` specializes the second to 99/98.

## 1. Existence at every sufficiently large size

For each positive integer B there is K such that for every k at least K there is a connected loopless multigraph on 8k vertices with 2k ports. Every vertex has four incidences, counting ports. For **every** bit labeling of edges and ports, at least min(d, 2k − d) vertices see both bits, where d counts one-ports. At most k/B edge-disjoint nonempty closed trails can be packed after contracting the stars. Choosing B greater than the reciprocal of any desired positive tolerance gives the usual small-cycle assertion.

A graph consists of two banks of k stars. Each center has one port and three spokes. Each leaf has three sockets. A permutation pairs the 9k left sockets with the 9k right sockets. Every matching edge has distinct endpoints, including when parallel edges occur. Connectivity uses the equivalent cut test that a labeling constant at each vertex is globally constant. The packing theorem counts alternating closed trails with distinct matching edges. Any original cycle crosses at least one matching edge because each star is a tree. Contracting the stars preserves those edges and projects the cycle to such a trail. The metric reduction uses a further directly proved packing bound for edge sets of minimum positive degree two after contraction.

## 2. The metric reduction

Fix integers q > 0 and q ≤ p with 80p < 81q. The proof chooses an integer r ≥ 3 satisfying

$$p(80r+8)+108q < 81rq.$$

For each fixed positive occurrence count D, every sufficiently large repetition parameter t works. The signed template depends on D, t and the ratio. It is fixed before the input system is supplied. Inputs are systems of m three-variable XOR equations, with each variable occurring exactly D times. The occurrences are individually numbered and the right-hand sides are arbitrary.

Put M = 4tm. The output is a symmetric integer metric on 1 + 28rM cities. Lean proves the triangle inequality, symmetry and separation of distinct cities. A tour is a list containing every city except a fixed starting hub once, with both the initial and return legs charged.

| Source | Metric conclusion |
| --- | --- |
| Some assignment violates at most m/r equations | Some tour costs at most (80r+8)M |
| Every assignment violates at least (1/2 − 1/r)m equations | Every tour costs at least (81r−108)M |

For m positive, a p/q approximation decides the two cases by comparing q times its cost with p(80r+8)M. The proof works for every fixed rational ratio from 1 up to **81/80**, excluding the endpoint. In particular it covers 99/98. The stronger 8901/8770 construction in the parent manuscript uses different templates and remains outside these statements.

### Construction and proof

1. In [Source](Parity/Source.lean), each row is repeated with four sign patterns preserving its truth value. Every variable has k = 2tD occurrences per polarity. The wire map is bijective and every score scales by 4t.
2. [Count](Parity/Count.lean), [Poly](Parity/Poly.lean), [Rate](Parity/Rate.lean), [Bank](Parity/Bank.lean), [Mode](Parity/Mode.lean) and [Moment](Parity/Moment.lean) bound the first moment of bad boundary strings. The sum over sizes is controlled by a convergent geometric moment times 8/k. [Graph](Parity/Graph.lean) converts this into the all-label inequality. [Routes](Parity/Routes.lean) and [Existence](Parity/Existence.lean) bound short trails by counting partial matches and long trails by edge capacity. [Islands](Parity/Islands.lean) proves simultaneous existence with the extra packing bound.
3. [Signing](Parity/Signing.lean) uses Hall's theorem after pairing sockets. Every vertex gets two incidences of each sign. [Formula](Parity/Formula.lean) assigns the occurrence slots and bounds the number changed by majority decoding.
4. The network has two checker nodes per vertex, two separate paths between them, a node per literal, a center per equation and a common hub. Each signed rail joins its designated endpoints. Each literal arm and each stem from a center to the hub is a path. All paths have r links. Link weights are 1 on arms and 2 elsewhere. Rails cost 2r. The common hub allows arbitrary occurrence order and eliminates the duplicate-pair girth argument in the parent manuscript.
5. [Components](Parity/Components.lean) bounds disjoint closed regions. [Connect](Parity/Connect.lean) proves both directions of the component charge. The upper proof adds a doubled rail crossing the set of unreachable vertices. Each iteration recovers a disjoint nonempty group of vertices. [Cost](Parity/Cost.lean), [Projection](Parity/Projection.lean) and [Lift](Parity/Lift.lean) prove the two cost bounds, allowing unbounded multiplicities. The maximum subdivision loss is 106M. The other two units of slack in the lower bound come from the source promise.
6. [Euler](Parity/Euler.lean) and [Shortcut](Parity/Shortcut.lean) prove the general weighted multigraph conversion. A maximal subwalk can be rotated at a visited vertex. Parity forces closure and the cut condition forces coverage. Taking shortest paths expands a metric tour, while shortcutting repeated visits gives a tour of no greater cost. [Subdivision](Parity/Subdivision.lean) and [Mesh](Parity/Mesh.lean) prove the interior parity and connectivity tests from the actual paths.
7. [Incidence](Parity/Incidence.lean), [Circuit](Parity/Circuit.lean), [Balance](Parity/Balance.lean), [Degree](Parity/Degree.lean) and [Readback](Parity/Readback.lean) identify the network with a finite edge-weighted graph, check each rail charge, derive hub parity, and prove equivalence at every cost threshold. [Distances](Parity/Distances.lean), [Reduction](Parity/Reduction.lean) and [Decision](Parity/Decision.lean) produce the metric, combine the bounds and prove the decision comparison. [Spec](Parity/Spec.lean) contains the definitions shared by the proofs. Its contents also appear verbatim in the self-contained challenge.

### Complexity and scope

The metric is defined by a bounded table recurrence. For each of (82r+6)M rounds, each ordered pair of cities considers its previous distance and both orientations of every road. Lean bounds the count of these candidates by

$$(82r+6)(1+28r)^2(52+56r)(M+1)^4.$$

For fixed D, t and r this is quartic in m. The bound counts table entries and candidates with the preceding table stored. Direct recursive evaluation without sharing would repeat work. The graph and distances have a polynomial-size representation. The wire inverse can be tabulated by scanning the occurrence bijection. The fixed template can be stored once per ratio and occurrence count. These are asymptotic statements, with no practical bound claimed on the constants.

The **reduction theorem is unconditional**. It has no supplied parity graph, source hardness axiom, unverified construction or solver premise. It proves a mathematical transformation and its gap. The complexity-theoretic consequence uses [Chlebík and Chlebíková, ECCC TR02-073, §2, Theorem 1](https://eccc.weizmann.ac.il/report/2002/073/download/), which supplies NP-hardness of the regular XOR promise. Take a sufficiently small positive epsilon at most 1/r. The source theorem and a Turing-machine proof of the running time are external to the Lean statements. No assertion of P ≠ NP or of priority is made.

## Reproduction and Palomar

From the parity directory with Elan installed, run the following.

```sh
lake exe cache get
lake build Solution Challenge
lake env lean Audit.lean
lake comparator --config comparator.json
```

The independent challenge contains one statement placeholder for each target. It is never imported by the solution. The permitted Lean axioms are propext, Classical.choice and Quot.sound. The Lean build uses Mathlib v4.36.0 pinned by the manifest. The repository's standalone root project has different targets.

Use project path `parity`, comparator path `parity/comparator.json` and metadata path `parity/formalization.yaml`. The workflow in `.github/workflows/parity.yml` uses Palomar's pinned prepare and report gate on the exact commit with read-only private access. A passing preflight is a readiness check. Full registry verification, review and publication are separate steps.
