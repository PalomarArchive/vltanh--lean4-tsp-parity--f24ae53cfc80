# Parity graphs and approximation hardness for TSP

[Research manuscript](paper/metric_tsp_69_68.pdf) · [LaTeX source](paper/metric_tsp_69_68.tex) · [Explicit decay constant](paper/quantitative.md) · [Formalization guide](PROOFS.md) · [Lean imports](TSP.lean)

**Research status.** The paper proposes reductions for five families of traveling salesman problems. The Lean development verifies parts of the construction and proves a conditional transfer theorem for each ratio. Full graph realization, the probability estimates and the complexity-theoretic reduction still need independent verification. A successful build checks the stated Lean theorems with their hypotheses.

## Question and proposed bounds

How close to optimal can a polynomial-time algorithm always get? For each problem below the manuscript argues NP-hardness at every fixed ratio strictly below the indicated limit, for both tours and prescribed-endpoint Hamiltonian paths.

| Problem | Limit | Lean theorem in namespace TSP |
| --- | ---: | --- |
| Symmetric metric TSP | 69/68 | `metricTSP` |
| Graphic TSP, maximum degree four | 153/152 | `graphicTSP` |
| Graphic TSP, maximum degree three | 177/176 | `subcubicTSP` |
| Distances 1 and 2, at most four unit neighbors | 403/402 | `oneTwoTSP` |
| Distances 1 and 2, at most three unit neighbors | 411/410 | `subcubicOneTwoTSP` |

The metric threshold is about 1.014706. It includes the original targets 99/98 and 101/100. The paper also explains a weighted degree-three realization. Lean models the general metric result and the stated unweighted degree restrictions. The two-distance rescaling gives the proposed bounds $1+(2β-1)/402$ and $1+(2β-1)/410$ for the strengthened triangle inequality.

## Idea

One edge represents each literal occurrence. Complementing the selected-edge bits on negative rails exposes an even parity condition at each checker. The first template is designed so that the number of mixed vertices covers the number of occurrences changed by majority decoding. It uses ten checker pairs per equation. With a star for each equation, the limiting cost is 34 in the yes case and at least 34.5 in the no case.

A second template permits arbitrary bits. This matters for two-distance instances because removing a distance-two edge can leave an odd degree at either endpoint. The small subcubic checker has only two possible endpoint patterns for an internal spanning path cover. These force consistent signs wherever the tour leaves no degree deficit.

The proof uses fixed finite graphs chosen independently of input size. Its target is hardness on unbounded families. The ordinary weighted cut question for the earlier bi-wheel is separate.

## Reproduce

The Lean project uses Lean 4.19.0 and its bundled standard library. With Elan installed, run these commands from the repository root.

```sh
lake build
lake env lean Audit.lean
bash scripts/check.sh
```

The last command requires Python 3.10 or later and standard Unix tools. It reproduces both exact logs, regenerates the Lean interval inputs and checks for proof placeholders. The Lean build can run independently of Python. The audit prints the dependencies of selected theorems. The finite reflection proofs use kernel reduction.

To rebuild the paper, run the following with TeX Live, AMS article and Latin Modern installed. The three vector figures are included. Regeneration with `python3 figures.py` is optional and requires ReportLab.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error metric_tsp_69_68.tex
pdflatex -interaction=nonstopmode -halt-on-error metric_tsp_69_68.tex
```

## Background

The external input is the bounded-occurrence Max-E3-Lin-2 gap of [Chlebík and Chlebíková](https://eccc.weizmann.ac.il/report/2002/073/download/), Section 2. Relevant comparisons include [Karpinski and Schmied on subcubic graphs](https://arxiv.org/abs/1304.6800), [Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2509.18057), [Lavergne's repository](https://github.com/latentspacetime/tsp-inapproximability) and [Zenodo record](https://doi.org/10.5281/zenodo.24550847), and [Liu, Spalding-Jamieson and Zheng](https://arxiv.org/abs/2611.09421). The manuscript and code are a research submission for review. Priority remains unconfirmed.
