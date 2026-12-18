# An explicit decay constant for both templates

The coefficient tests can give a stronger estimate than strict positivity. In the notation of Lemma 3 and Theorem 7 of the [manuscript](metric_tsp_69_68.pdf), the same constant works in all four cases.

$$
R(x),\ R_*(x) \ \le\ 1-\frac{x^2}{32}\ \le\ \exp(-x^2/32),\qquad 0<x\le 1.
$$

Each ratio uses its own choice of weights from the paper, with the low row used at a shared endpoint. This estimate changes no limiting approximation factor.

## Proof

Write the ratio in each row as $P(x)^2/H(x)$, where $P$ is the cleared polynomial in the paper. The denominator $H$ and the interval parametrization $x=(aU+bV)/(cU+cV)$ are as follows.

| Template | Interval | $(c,a,b)$ | $H(x)$ |
| --- | --- | --- | --- |
| Tree | $(0,1/2]$ | $(2,0,1)$ | $10^{20}(1+x^2)^{19}$ |
| Tree | $(1/2,1]$ | $(2,1,2)$ | $17^{17}x^{10}(1+x^2)^{19}$ |
| Star | $(0,3/5]$ | $(5,0,3)$ | $256(1+x^2)^9$ |
| Star | $(3/5,1]$ | $(5,3,5)$ | $32^5(1+x^2)^9$ |

Take $U\ge 0$ and $V>0$. The substitution covers each stated interval. Put $X=c(U+V)$ and $Y=aU+bV$. Homogenize $P$ to degree $n$ and $H$ to degree $2n$, where $n$ in table order is $28,29,14,9$. For example, $\widehat P(X,Y)=X^nP(Y/X)$. The last row includes two trailing zero coefficients in $P$.

The comparison checked in [Quantitative.lean](../TSP/Quantitative.lean) is

$$
32X^2\widehat P(X,Y)^2 + Y^2\widehat H(X,Y)
\ <\ 32X^2\widehat H(X,Y).
$$

After substitution, every coefficient on the left is at most its counterpart on the right, with strict inequality for the pure power of $V$. The proof uses only nonnegative integers. The expansion recurrences, input tables, and four Boolean comparisons are checked by the kernel. The evaluation theorem in Lean is stated for natural $U,V$. The same coefficient comparison works for real $U,V$ by nonnegativity of each monomial and strict positivity of the last one. Dividing by $32X^2\widehat H$ gives the estimate. The extension to real evaluation and the exponential comparison here are pen-and-paper steps.

## Effect on the first moment

For the tree, $x^2=j/(N-j)\ge j/N$ and $N=38k/3$. Thus

$$
R(x)^{k/3}\le \exp(-j/1216)\le (1216/1217)^j.
$$

For the star, $N=18k$ and $R_*(x)^k\le \exp(-j/576)\le (576/577)^j$. The second inequality in each display follows from $\exp(t)\ge1+t$.

The following finite estimate is proved in [Tail.lean](../TSP/Tail.lean). For counts $f_j$ with $N f_j (a+1)^j\le Cj a^j$ at $1\le j\le t$, one has

$$
N\sum_{j=1}^t f_j \le Ca(a+1).
$$

The lemma applies once the bounds per stub count have been established and denominators cleared. One can take $a=1216$ or $a=576$ after the estimates above. The star's additional factor $j/N$ may be discarded here since it is at most one. Retaining it gives the sharper rate in the manuscript. The counting of compatible matchings, the uniform binomial estimate, and the probability estimates for short cycles and loops are separate proof obligations.
