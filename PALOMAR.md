# Palomar verification

The Lake project is at the repository root. Use the exact public commit of [vltanh/lean4-tsp-approximation-hardness](https://github.com/vltanh/lean4-tsp-approximation-hardness) and the paths on the same row.

| Entry | Comparator | Metadata |
| --- | --- | --- |
| Main construction | [palomar/TSPMetric/comparator.json](palomar/TSPMetric/comparator.json) | [palomar/TSPMetric/formalization.yaml](palomar/TSPMetric/formalization.yaml) |
| Integer certificates and transfer | [palomar/TSPBounds/comparator.json](palomar/TSPBounds/comparator.json) | [palomar/TSPBounds/formalization.yaml](palomar/TSPBounds/formalization.yaml) |

The main entry covers the star reduction below 81/80, prescribed endpoints, mixed-block matching, the common-weight obstruction and the XOR labeling gap below 96552/95131. The companion entry supplies integer polynomial comparisons, exact baseline ratios and a decision theorem given assignment traces and order readouts. [Proof scope](docs/TSP/REPORT.md) explains what remains outside Lean.

The Challenge modules state the comparisons independently of the proof libraries. Only their target proofs use `sorry`. Each Solution imports the proof modules, and Comparator checks matching declarations, axioms and kernel acceptance. The [local commands](README.md#reproduce) run Lean and NanoDa.

The manual [mechanical preflight](.github/workflows/palomar.yml) uses the [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/caa497978142027688f3644be6a876fc0a797180) in full mode. It requires a publicly accessible commit. Select the desired entry and the applicable authorization relationship for that commit. Its verification report is separate from the local kernel checks.
