# Prior work

## Regular XOR

Theorem 1 of [Chlebík and Chlebíková](https://eccc.weizmann.ac.il/report/2002/073/) supplies the hardness promise. For arbitrarily small fixed $\epsilon>0$, distinguishing at most $\epsilon m$ failures from at least $(1/2-\epsilon)m$ failures remains NP-hard with a fixed occurrence count per variable. [Lean's source definition](../TSP/Parity/Spec.lean) records the occurrence bijection. The reduction takes the promise as input.

## Traveling salesman reductions

[Chlebík and Chlebíková](https://doi.org/10.1007/s10878-020-00659-0) use weighted amplifiers to charge inconsistent occurrences. [Karpinski, Lampis and Schmied](https://arxiv.org/abs/1303.6437) give bounded-degree constructions. In the [parity construction](paper/main.pdf), the minority inequality charges inconsistent occurrences to vertices that see both labels.

[Nagda, Raghavan and Thakurta](https://arxiv.org/abs/2509.18057v7) give a metric threshold of $111/110$. [Liu, Spalding-Jamieson and Zheng](https://arxiv.org/abs/2611.09421) study the strengthened triangle inequality. The [transfer argument](paper/sections/transfer.tex) treats that variant by rescaling a two-distance metric.

## Formal precedents

[Lavergne's TSP inapproximability repository](https://github.com/latentspacetime/tsp-inapproximability) contains proofs and certificates for metric and graphic TSP using stratified amplifiers. The [Lean library](../TSP.lean) here constructs its own pairings and derives the costs from regular XOR.
