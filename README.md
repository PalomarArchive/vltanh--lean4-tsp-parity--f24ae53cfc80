# A parity framework for approximation hardness in TSP

[Paper](paper/parity_tsp.pdf) · [TeX](paper/parity_tsp.tex) · [Proof guide](docs/TSP/REPORT.md) · [Palomar configurations](PALOMAR.md)

A variable graph pays for inconsistent literal occurrences. At each vertex, a checker charges extra if the incident bits disagree. Pairing stars gives a baseline of 40 per row. Majority rounding adds at least half a unit per row in the limit of the hard XOR promise, giving **81/80**.

Lean constructs the integer metric and proves the promise test for Hamiltonian tours and prescribed paths for every rational factor from one up to, but excluding, **81/80**. The NP-hardness interpretation uses an [external regular XOR theorem](https://eccc.weizmann.ac.il/report/2002/073/download/) and polynomial-time reasoning on paper.

Even labels allow denser graphs. A group of 499 four-port blocks and 141 six-port blocks gives **96552/95131** for a labeling objective that charges mixed vertices and failed rows. Lean proves this gap from XOR. The step from that objective to tours at this ratio is conditional in Lean. The paper gives the construction and joining argument in “Realizing the bounds”.

| Paper result | Lean statement | Scope |
| --- | --- | --- |
| Star pairing and metric reduction | [Star.reduction](Parity/Decision.lean), [Star.path_reduction](Parity/Path.lean) | Explicit metrics, tours, paths and cost tests |
| Boundary maxima and paired trees | [Dense.Block.value_eq](Parity/Boundary.lean), [Dense.graph](Parity/Mixture.lean) | Even completions, minority counts and disjoint packings |
| Labeling and common weights | [Dense.Bill.reduction](Parity/Bill.lean), [TSP.Barrier.ceiling](Parity/BarrierWeights.lean) | Labeling limit 96552/95131 and common-weight ceiling 16443/16201 |
| Metric, graphic and two-distance applications | [TSP.Mixed.transfer](TSP/Mixed.lean) | Requires an explicit [realization](TSP/Defs.lean) |

The [audit report](docs/TSP/REPORT.md) matches arguments to declarations and lists the gaps. The Lean audit and citation check compare dependencies for the formalized results. The local comparator configurations cover the [metric and labeling constructions](palomar/TSPMetric/Challenge.lean) and the [integer certificates and conditional transfer](palomar/TSPBounds/Challenge.lean).

## Reproduce

Run from the repository root with Elan, Python 3 and bubblewrap on Linux.

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=palomar/TSPMetric/comparator.json
lake env lake comparator --config=palomar/TSPBounds/comparator.json
```

The Lean version is pinned in [lean-toolchain](lean-toolchain) and the Mathlib revision in [lake-manifest.json](lake-manifest.json). The Python checks recompute the integer comparisons independently. To build the PDF with Tectonic, run the following from the root.

```sh
mkdir -p .lake/paper
(cd paper && tectonic --outdir ../.lake/paper parity_tsp.tex)
```

See [Credits](docs/TSP/CREDITS.md) for the development and review process.
