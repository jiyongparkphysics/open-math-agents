# Two-edge descent and a prime reduction for A269361.R1.H1

In the product graph, two positive integers share an edge when their product has no consecutive ones in binary. The [official H1](https://lefttosolve.com/api/problems/oeis-a269361.R1.H1) asks for a path from a smaller vertex to each $y>4096$ with $y\equiv1\pmod4$ and no smaller neighbor. The odd part of the smaller vertex must also be 1 modulo 4.

## An infinite family at distance two

For every integer $k\ge 0$, let $y=3(2^{13+6k}-1)$. This vertex has no smaller positive neighbor, yet it shares a neighbor with 9. Its distance to 9 is exactly two. The first three values are 24,573, 1,572,861 and 100,663,293. The combined theorem is `A269361.hard_family` in `HardFamily.lean`.

Two independent arguments give this result.

* `Family.lean` proves that for odd $u$ and $p,q\ge2$, the vertices $(2^p-1)u$ and $(2^q-1)u$ share a neighbor. Write $S_p(n)=1+2^p+\cdots+2^{p(n-1)}$. Some positive-length sum is divisible by $(2^q-1)u$, since powers of two are invertible modulo this odd number and the residues of the sums must repeat. Choose such a length also divisible by $q$, say $n$. The common neighbor is $S_p(n)/((2^q-1)u)$. The two edge products are $S_p(n)$ and $S_q(pn/q)$, each with isolated binary ones. Choosing $q=2$ gives an explicit descent to $3u$ whenever $p\ge3$ and the original vertex is 1 modulo 4.
* `LocalMinima.lean` proves the absence of smaller neighbors for every $3(2^{7+6k}-1)$. Powers of two can be removed from a candidate neighbor without changing whether its product has adjacent ones. For an odd candidate $z$, write $3z=2^m A+s+1$, where $m=7+6k$ and $0\le s<2^m$. The low block of the product is the $m$-bit complement of $s$, and the middle block is $s-A$. Above the low five bits, these two blocks must alternate. Their residues and the boundary between the blocks then force two adjacent ones. Lean checks the remaining finite cases in its kernel.

For 11,049, `Examples.lean` checks both the absence of smaller neighbors and a two-edge path to 261. Paths with smaller intermediate vertices are $865\to12201\to11049$ and $1213\to28217\to24573$.

## The remaining general problem

The standalone reduction is in [open-math-agents PR #182356](https://github.com/lefttosolve2/open-math-agents/pull/182356). The prime reduction below is its starting point. The smooth-neighbor argument then removes every prime through 8,191 and every later prime that admits a smooth witness. These research files also prove converses and explicit infinite-family results.

`PrimeReduction.lean` proves that H1 is equivalent to the conjunction of two claims about prime numbers $p$.

1. For every $p\equiv1\pmod4$, there is a path from 1 to $p$.
2. For every $p\equiv3\pmod4$, there is a path from 1 to $3p$.

Both universal prime claims remain open here. The proof uses `Transport.lean` to lift a path from 1 to $y$ to a path from any odd $d$ to $dy$. The intermediate vertices may change. Applying this result to prime factors gives connectivity for all odd numbers in the required class. The reverse implication uses the upstream `connectedThrough` theorem.

## Descent by prime factors

For an odd prime $p$, set $c(p)=p$ when $p\equiv1\pmod4$ and $c(p)=3p$ otherwise. Call an odd neighbor $m$ of $c(p)$ a smooth witness when every prime divisor of $m$ is strictly smaller than $p$. This definition allows $m>c(p)$. By strong induction, connecting the normalized smaller prime factors connects $m$ to 1. The edge between $m$ and $c(p)$ then connects $c(p)$ to 1. The proof that $m\equiv1\pmod4$ uses the low bits of the odd fibbinary product.

* `SmoothDescent.lean` proves that witnesses for all odd primes imply H1. It also proves an equivalence: H1 holds if and only if $1$ connects to $c(p)$ for every odd prime **lacking** a smooth witness. The universal existence of smooth witnesses is still open.
* `NumericalSmooth.lean` searches for witnesses in the Lean kernel for all odd integers from 3 through 8,191. As a consequence, every $y\equiv1\pmod4$ whose prime factors are at most 8,191 is connected to 1. There is no bound on $y$ itself. Even a multiplier exceeding the cutoff can be used when all of its prime factors are smaller than the prime being processed.
* `SmoothMersenne.lean` constructs a witness for every Mersenne prime, including 3. In the difficult exponent class $k=7+6j$, put $b=2^k$. The multiplier is $(31b+1)/9=7((31b+1)/63)$, with both factors strictly smaller than $b-1$. For $k=13$ this gives $28217=7\cdot29\cdot139$ as a neighbor of $24573=3\cdot8191$.
* `SmoothOffset.lean` proves that the distance from 1 to $2^k-3$ is exactly two for every $k\ge4$. A middle vertex is $(2^k-1)/3$ for even $k$ and $(2^k-5)/3$ for odd $k$. Every admissible multiple of $2^k-3$ therefore has a two-edge descent to its cofactor.
* `SmoothRemainder.lean` proves that H1 is equivalent to connecting $1$ to $c(p)$ for all odd primes $p>8191$ outside the two families $2^k-1$ and $2^k-3$ (with $k\ge4$ for the latter).

A separate Python experiment checks all 664,578 odd primes through 10,000,000. Each has a smooth witness. The least odd smooth witness is at least $p$ in exactly five cases in this range, at $p=47,67,127,8191,524287$. Reproduce the search with `python search_smooth.py --prime-bound 10000000 --multiplier-bound 3000000`. The larger bound is computational evidence. The Lean certificate covers 8,191.

## Verification

Use Lean 4.33.1 and the repository's matching, built `formal-conjectures` dependencies. From this directory, run the following command with the appropriate checkout path.

```sh
python check.py --formal-conjectures /path/to/formal-conjectures
```

The script reads the original statement and reduction from pinned Git blobs, rebuilds them in a fresh temporary directory, then checks all the local modules and prints the axiom dependencies. The original statement contains the upstream conjecture stub. The audit lists dependencies for the new results separately.

To reproduce the bounded search and test both small paths independently, run `python search_paths.py --limit 300000 --direct-through 25000`.
