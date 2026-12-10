# Distinct products for up to eight digits modulo a prime

Let $p\ge23$ be prime, let $0\le k\le8$, and let $D$ be any $k$-element subset of $\{1,\ldots,10\}$. For any list $a_1,\ldots,a_k\in\mathbf F_p^\times$, including repeated entries, some ordering $d_1,\ldots,d_k$ of $D$ makes the products $a_i d_i$ pairwise distinct. The prime bound is sharp for this uniform statement. At $p=19$, the two coefficients $1,-1$ and the digits $9,10$ collide in either order.

This computer-assisted argument implies the large-prime leaf of the Left to Solve reduction. That leaf assumes $k=8$, $1\in D$ and an extra divisibility restriction on $p<10^8$. The argument below also applies without those restrictions. The small-prime sibling for $k=8$ has a separate Lean submission. The full finite search in this note was checked by executable integer arithmetic. Kernel-checked Lean lemmas are identified separately. [Large-prime problem](https://lefttosolve.com/p/arxiv-1811.10503.R2.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2) · [Reduction by ethduke](https://github.com/lefttosolve2/open-math-agents/pull/244728)

## Reduction to connected supports

Suppose the theorem fails and choose a failure with the smallest number $k$ of rows for its prime. Then $k\ge2$. If a cell $(i,e)$ has a product that occurs nowhere after deleting row $i$ and digit $e$, match this row with $e$. Minimality supplies a matching on the remainder, and the deleted product extends it. Thus every cell collides outside its row and column.

Let $R$ be the set of distinct row coefficients. Another copy of the same coefficient cannot produce a collision in a different column because it is a unit and the digits are distinct modulo $p$. Consequently every product in $RD$ occurs at least twice in the table of **distinct** rows $R$ and columns $D$. We call such a support fully blocked. Join two distinct elements $r,s\in R$ when $rD\cap sD\ne\varnothing$. If the resulting graph were disconnected, partition the digits among its components so that each component receives one digit per row copy. Each component has fewer than $k$ rows and has a matching by minimality. Their product sets are disjoint even before restricting their digits, so the matchings combine. Thus $R$ is connected. Scaling all rows by a common unit preserves the assertion, so we may take $1\in R$.

## Reducing all primes to 31,051 cases

Fix $e\in D$. For each $r\in R$, full blocking supplies $s\ne r$ and $f\in D\setminus\{e\}$ with $re=sf$. Choose one outgoing edge per vertex. Following these edges eventually gives a simple directed cycle of length $2\le l\le |R|\le k$. Multiplying around the cycle and cancelling the row coefficients gives $e^l=\prod_{i=1}^l f_i\pmod p$.

Take $e=\max D$ first. Every integer difference $e^l-\prod f_i$ is positive and less than $10^8$. Its possible prime divisors can be determined by trial division up to its square root. Intersect these candidate primes with the corresponding tests for every other $e\in D$, allowing products with repeated digits. For a nonmaximal pivot a zero difference permits every prime. Two independent integer implementations give exactly 31,051 surviving $(p,D)$ pairs, involving 292 primes. The largest is 6,841. This argument accounts for all larger primes as well.

## Checking all connected fully blocked supports

Start with the partial support $T=\{1\}$. If $z\in TD$ currently has only one representation, every fully blocked extension contains a new coefficient $z/f$ for some $f\in D$. Branch over all these coefficients outside $T$ for one such $z$. If every product already occurs twice, check every positive multiplicity vector on $T$ with total $k$. Check each vector by assigning the digits one at a time, accepting it when a permutation produces $k$ distinct products. If $|T|<k$, also branch on each new coefficient $r e/f\notin T$ for $r\in T$ and $e,f\in D$. A connected proper extension contains such a neighbor. At every stage a connected fully blocked target containing the initial row therefore has a branch reaching it, up to the common scaling used by one of the checkers.

The search omits a branch if $2|TD|>k^2$. A final table has at most $k^2$ cells and must represent every existing product twice. If $u$ products are currently unique and $b=k-|T|$ rows remain, each new row can cover at most $k$ of them. Count how many of these products each possible new row covers to obtain a possibly tighter capacity bound. Also, any collection of unique products with disjoint sets of possible new rows needs at least one row per member. All three bounds are necessary for an extension. Memoization compares entire row sets, including equality checks after hashing.

Two backends checked the identical list of 31,051 inputs. The multiplicative backend uses nonzero residues and never rescales a partial support. It visited 17,710,441 partial supports, found 629,479 fully blocked supports and checked 990,830 multiplicity vectors. The other backend uses discrete logs and identifies partial supports under common translation. It visited 8,789,609 partial supports, found 81,441 fully blocked supports and checked 137,470 multiplicity vectors. **Every multiplicity vector checked by both backends has a matching.** This contradicts the assumed minimal failure.

## Reproduction

Use Python 3 and a C++20 compiler. Run these commands from the directory containing this note.

```sh
python universal_candidates.py
c++ -O2 -std=c++20 combinatorial/multiply.cpp -o multiply
c++ -O2 -std=c++20 combinatorial/blocked.cpp -o blocked
./multiply universal-hard.tsv > combinatorial/universal-mul.tsv
./blocked universal-hard.tsv > combinatorial/universal-log.tsv
python verify_universal.py
```

The Python audit independently reconstructs the prime screen and checks that each result has every candidate exactly once. The canonical candidate TSV has SHA-256 `c14e72e8595058da7fb78baf6af4479c995a307ffba7daae5afa9eaf4625ee0e`. The multiplicative checker also validates the primality, bit mask, cardinality and uniqueness of each input. The argument uses the pivot-cycle observation and the blocked-row approach in the parent reduction. Its extension to arbitrary row multiplicities requires the distinct-support, minimality and connectedness arguments above. [Original matching problem](https://arxiv.org/abs/1811.10503)
