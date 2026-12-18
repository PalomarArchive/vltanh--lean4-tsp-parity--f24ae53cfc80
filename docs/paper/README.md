# A parity framework for approximation hardness in TSP

The [manuscript](main.pdf) begins with an $81/80$ gap for the star construction. The mixed construction counts even completions of boundary strings and gives a metric threshold of $96552/95131$. The applications cover paths with prescribed endpoints, graphic metrics and two-distance metrics.

[Main source](main.tex) · [Statements and proof sketches](sections/) · [Full proofs](appendices/) · [Figures](figures/) · [References](references.tex) · [Lean result map](../results.md)

In the PDF, the page number beside a proof sketch leads to the full argument. The theorem number in the proof heading leads back to the statement.

| Topic | Main text | Detailed argument |
| --- | --- | --- |
| Background and source promise | [Introduction](sections/introduction.tex) | [Prior work](../prior-work.md) |
| The star bound | [Pairing](sections/stars.tex) and [metric costs](sections/network.tex) | [Random pairing](appendices/stars.tex) and [network construction](appendices/network.tex) |
| Mixed trees | [Counting](sections/compressed.tex), [matching](sections/dense.tex) and [labeling](sections/bill.tex) | [Profiles](appendices/profiles.tex) and [labeling gap](appendices/matching.tex) |
| Limits of common weights | [Ceiling](sections/ceiling.tex) | [Fixed cut](appendices/ceiling.tex) |
| Block choices | [Comparisons](sections/comparisons.tex) | [Integer certificates](appendices/certificate.tex) |
| Transfer to tours and paths | [Cost test](sections/transfer.tex) and [applications](sections/applications.tex) | [Realizations](appendices/transfer.tex) and [target graphs](appendices/applications.tex) |

To build the AMS article from this directory, run `latexmk -pdf main.tex` or `tectonic main.tex`. The figure PDFs are included in the source tree. [Figure sources](../figures/)
