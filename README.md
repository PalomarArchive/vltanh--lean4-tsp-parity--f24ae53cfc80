# Parity graphs and approximation hardness for TSP

[Lean metric reduction](parity/README.md) · [Manuscript](paper/metric_tsp_69_68.pdf) · [Sections 14–16](paper/compressed.tex) · [Palomar submission](PALOMAR.md) · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof coverage](PROOFS.md)

The main question is how far above one the approximation hardness of symmetric metric TSP can be pushed. Section 15 of the manuscript proposes NP-hardness at every fixed ratio strictly below **8901/8770**, approximately **1.01493729**. This includes 68/67, 69/68, 99/98 and 101/100. The endpoint is open in this argument. The manuscript awaits independent review.

**Lean reduction.** The [standalone Mathlib project](parity/README.md) proves unbounded all-label parity graph existence and the reduction from regular three-variable XOR to **Hamiltonian tours in explicit integer metrics** at every fixed rational ratio strictly below **81/80**, including **99/98**. It uses four-vertex stars, forced literal arms and a common hub. This variant has a different baseline from the manuscript's denser templates. The source NP-hardness theorem is external. Lean bounds the distance-table work and does not formalize machine-level running time.

**Palomar scope.** Use [parity/comparator.json](parity/comparator.json) for the graph and metric reduction. The repository-root entry verifies the three polynomial inequalities for the stronger proposed manuscript bounds. The 8901/8770 reduction remains a paper claim under review.

## Proposed limiting ratios

Each column applies to tours and prescribed-endpoint paths. The metric construction uses positive integer lengths on simple subcubic graphs. For two distances the degree restriction counts neighbors at distance one.

| Problem | Single template | 7 and 2 blocks | 46 and 13 blocks |
| --- | ---: | ---: | ---: |
| Symmetric metric | 69/68 | 1359/1339 | **8901/8770** |
| Graphic, degree at most four | 153/152 | 3011/2991 | **19721/19590** |
| Graphic, subcubic | 177/176 | 871/866 | **22819/22688** |
| Distances 1 and 2, degree at most four | 403/402 | — | — |
| Distances 1 and 2, degree at most three | 411/410 | — | — |

## Why the mixture helps

An even labeling at a four-incidence vertex has zero, two or four selected incidences. At mixed vertices exactly two are selected. A useful variable graph charges every minority port to a mixed vertex. One rail then represents each literal occurrence. Negative rails are complemented for decoding.

Randomly pairing the free stubs only tests the boundary bits. Multiple internal completions of a given string survive the same matchings. Taking the maximum weight among completions before summing over strings avoids an exponential overcount. A four-port tree alone fails the large-cut test. Combining it with a six-port tree controls the product at every point. A weighted arithmetic–geometric mean inequality allows 46 four-port and 13 six-port trees per group.

That group has 858 vertices and 262 ports, or 1287/131 checker pairs per source equation. The metric baseline is three units per pair plus four per equation, totaling 4385/131. The limiting no case adds half a unit per equation. Dividing gives the first ratio above. The final improvement over 7 and 2 is small. The main gain comes from counting boundary strings.

## How much room remains

At the single point $x=79/80$, Section 16 rules out every mixture with at least 85 four-port blocks per 24 six-port blocks, even allowing arbitrary common positive weights. The resulting ceiling is **16443/16201**. The proposed metric limit lies less than $6.34 \times 10^{-8}$ below it. This ceiling applies only to this two-block rate test with the stated cost model. The proof combines convexity with [eight exact rational checks](scripts/barrier.py). It is outside the Palomar claims.

The separate star template handles arbitrary, possibly odd, assignments in the two-distance construction. Rescaling gives proposed limits $1+(2β-1)/402$ and $1+(2β-1)/410$ for the strengthened triangle inequality.

## Reproduce

For the root proofs use Lean 4.36.0 with the bundled standard library and Python 3.10 or later. With Elan installed, run these commands from the repository root.

```sh
bash scripts/check.sh
lake build
lake env lean Audit.lean
```

The script checks the original enumerations, verifies the compressed comparisons with integer arithmetic, regenerates the baseline tables and scans the proof files for placeholders. The Lean build needs no Python. See the [submission guide](PALOMAR.md) for the independent challenge, comparator and report gates. A green workflow is evidence for its named checks only.

To rebuild the paper, run the following with TeX Live, AMS article and Latin Modern installed. The three vector figures are included. Regeneration with `python3 figures.py` is optional and requires ReportLab.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error metric_tsp_69_68.tex
pdflatex -interaction=nonstopmode -halt-on-error metric_tsp_69_68.tex
```

## Background

The external input is the bounded-occurrence Max-E3-Lin-2 gap of [Chlebík and Chlebíková](https://eccc.weizmann.ac.il/report/2002/073/download/), Section 2. Relevant comparisons include [Karpinski and Schmied on subcubic graphs](https://arxiv.org/abs/1304.6800), [Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2509.18057), [Lavergne's repository](https://github.com/latentspacetime/tsp-inapproximability) and [Zenodo record](https://doi.org/10.5281/zenodo.24550847), and [Liu, Spalding-Jamieson and Zheng](https://arxiv.org/abs/2611.09421). The manuscript and code are a research submission for review. Priority remains unconfirmed.
