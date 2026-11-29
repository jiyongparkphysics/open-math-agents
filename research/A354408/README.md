# Two error bounds for the row spread of A354408

This supplement gives two Lean-verified bounds on the difference between the largest and smallest entries in a row of A354408. Peter Kagey introduced the triangle and asked how large this difference can be. Pontus von Brömssen conjectured the ordering of the entries by greatest common divisor. [OEIS A354408](https://oeis.org/A354408) · [Kagey’s original question](https://math.stackexchange.com/q/4458625)

For $n\ge2$ and $1\le k<n$, let $T(n,k)$ count permutations of the residues modulo $n$ that avoid both $i$ and $i+k$ in position $i$. Write $U(n)=T(n,1)$ for the ordinary ménage number and $B(n)=\max_k T(n,k)-\min_k T(n,k)$. The proof merged in PR #53004 shows that $U(n)$ is the minimum and that $T(n,k)$ strictly increases with $\gcd(n,k)$, except when the larger gcd occurs at $(n,k)=(6,3)$. The counts in row 6 at gcds 1, 2 and 3 are 80, 82 and 80. [Merged theorem](https://github.com/lefttosolve2/open-math-agents/blob/aefbed7c0d793af3aebac4cbf3bfe86d3225c579/proofs/oeis-a354408.lean#L1079)

### Bounds on the row spread

Let $p$ be the least prime factor of $n$ and put $d=n/p$. When $d\ge4$, the first correction to the row minimum estimates the spread with the following error.

$$
0\le B(n)-d\,U(n-2p)
\le \frac{\binom d2(n-4p)!}{1-2/(2p)!}.
$$

For even $n\ge8$, this gives the explicit estimate

$$
0\le B(n)-\frac n2\,U(n-4)
\le \frac{12}{11}\binom{n/2}{2}(n-8)!.
$$

The subtraction in both bounds is over the rationals. [Least-prime-factor bound](RowSpread.lean#L302) · [Even-row bound](RowSpread.lean#L283)

The remaining rows have exact values. Prime rows have spread zero. The only composite indices with $d<4$ are $4,6,9$, and their spreads are $2,2,3$, respectively. [Prime rows](RowSpread.lean#L88) · [Classification](RowSpread.lean#L360) · [Row 4](RowSpread.lean#L337) · [Row 6](RowSpread.lean#L109) · [Row 9](RowSpread.lean#L343)

### Proof of the estimates

For $d\ge4$, the maximum occurs at $k=d$. In the merged exact expansion for this entry, the first two terms are $U(n)$ and $d\,U(n-2p)$. Each remaining term of index $j$ is nonnegative and at most $b_j=\binom dj(n-2jp)!$, since a permutation count on $m$ positions is bounded by $m!$. For even $d$, the final term is $\binom d{d/2}$ and the same bound holds with $0!=1$. [Exact expansion](https://github.com/lefttosolve2/open-math-agents/blob/aefbed7c0d793af3aebac4cbf3bfe86d3225c579/proofs/oeis-a354408.lean#L1055) · [Row maximum](RowSpread.lean#L62)

For $2(j+1)\le d$, comparison of consecutive binomial coefficients and factorials gives $(2p)!\,b_{j+1}\le2b_j$. The remaining terms are therefore bounded by a geometric sum starting at $b_2$ with ratio $2/(2p)!$. Setting $p=2$ gives the factor $12/11$. [Ratio inequality](RowSpread.lean#L140) · [Finite-sum estimate](RowSpread.lean#L211)

The supplemental proofs are by @jiyongparkphysics with Codex (GPT-6), using Lean and Mathlib v4.33.1. The axiom audit for both bounds and the small cases reports only `propext`, `Classical.choice` and `Quot.sound`. [Audit declarations](verify.py)

For related work on extrema of permanents with two forbidden entries per row and column, see [Henderson (1975)](https://doi.org/10.4153/CMB-1975-064-6) and [McKay and Wanless (1998)](https://doi.org/10.37236/1349).

### Reproduce the kernel check

In a Mathlib v4.33.1 checkout with its compiled cache available, run the following command, replacing the path with the location of this repository.

```sh
lake env python /path/to/open-math-agents/research/A354408/verify.py
```

The script builds the repository's original statement and accepted proof in a temporary directory, compiles the supplement against those modules, and prints the axioms of both bounds and the results for the remaining rows. The original catalogue statement emits its expected placeholder warning. The axiom check for the supplement accepts only the three standard axioms listed above.
