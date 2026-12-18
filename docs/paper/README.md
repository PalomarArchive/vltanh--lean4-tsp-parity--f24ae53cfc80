# A parity framework for approximation hardness in TSP

The [manuscript](main.pdf) relates the cost of a metric TSP reduction to the number of vertices needed per occurrence of a variable. Stars give $81/80$, a three-port tree gives $69/68$, and a mixture gives $96552/95131$. Under the minority inequality and a sublinear bound on disjoint cycles, the asymptotic ceiling is $36/35$.

[Main source](main.tex) · [Statements and proof sketches](sections/) · [Full proofs](appendices/) · [Figures](figures/) · [References](references.tex) · [Lean result map](../results.md)

In the PDF, the page number beside a proof sketch leads to the full argument. The theorem number in the proof heading leads back to the statement.

| Topic | Main text | Detailed argument |
| --- | --- | --- |
| Background and source promise | [Introduction](sections/introduction.tex) | [Prior work](../prior-work.md) |
| The star bound | [Pairing](sections/stars.tex) and [metric costs](sections/network.tex) | [Random pairing](appendices/stars.tex) and [network construction](appendices/network.tex) |
| Three-port tree | [Single tree](sections/tree.tex) | [Labeling count](appendices/tree.tex) |
| Mixed trees | [Counting](sections/compressed.tex), [matching](sections/dense.tex) and [labeling](sections/bill.tex) | [Profiles](appendices/profiles.tex) and [labeling gap](appendices/matching.tex) |
| Block choices | [Comparisons](sections/comparisons.tex) | [Integer certificates](appendices/certificate.tex) |
| Transfer to tours and paths | [Cost test](sections/transfer.tex) and [applications](sections/applications.tex) | [Realizations](appendices/transfer.tex) and [target graphs](appendices/applications.tex) |
| Common-weight test | [Ceiling](sections/ceiling.tex) | [Fixed cut](appendices/ceiling.tex) |
| Framework limit | [Density bound](sections/barrier.tex) | [Counting ports](appendices/barrier.tex) |

To build the AMS article from this directory, run `latexmk -pdf main.tex` or `tectonic main.tex`. The figure PDFs are included in the source tree. [Figure sources](../figures/)
