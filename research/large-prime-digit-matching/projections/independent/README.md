# Matching distinct field coefficients with decimal digits

Let `p ≥ 23` be prime, `0 ≤ k ≤ 8`, and let `D` be any set of `k` digits chosen from `{1,…,10}`. For any `k` **distinct** nonzero coefficients in the field with `p` elements, the digits admit an ordering in which the `k` coordinatewise products are distinct.

To verify the arithmetic, put `verify.py` and `certificate.json` in the same directory and run `python -I verify.py` with Python 3.10 or later. The verifier uses the standard library and needs no network, factorization software or other project files. It reconstructs all digit sets directly and checks each permanent by two separate formulas. The JSON has 192,070 bytes and SHA-256 `fcc6bbe43a628a18034661704534d2789f54bf7b7a39eb74ec26d755e9359972`.

## Why the certificate proves the matching

Fix a positive exponent `h` coprime to `p−1`. Raising to this power permutes the nonzero field elements. Let `P_h(D)` be the permanent of the matrix with entries `d^(j h)`, with one row per digit and columns indexed by `j = 0,…,k−1`. If this permanent is nonzero modulo `p`, apply the Vandermonde permanent criterion to the powered digits and the set of powered coefficients. It yields a permutation whose products after raising to `h` are distinct. The same assignment works for the original entries. This is Lemma 4 of Dasgupta, Károlyi, Serra and Szegedy. Their Lemma 5 gives an equivalent proof by summing product Vandermonde determinants over all digit assignments. [Transversals of Additive Latin Squares](https://sites.math.duke.edu/~dasgupta/papers/finallatin.pdf)

For zero or one digit the assignment is immediate. For two distinct digits the untwisted permanent is their sum, a positive integer at most 19. For each of the 957 remaining sets, the verifier computes the integer `P₁(D)` as a literal sum of permutation products. The exponent-zero column contributes one, so enumerating ordered `(k−1)`-tuples of different digits includes each full permutation exactly once. The verifier also computes the same value by Ryser inclusion–exclusion over subsets of columns. It checks the complete factorization of this positive integer. Every prime `p ≥ 23` outside these factorizations therefore admits `h = 1`.

| Number of digits | Digit sets | Pairs `(D,p)` with `p ≥ 23` dividing `P₁(D)` |
|---:|---:|---:|
| 3 | 120 | 78 |
| 4 | 210 | 250 |
| 5 | 252 | 406 |
| 6 | 210 | 422 |
| 7 | 120 | 267 |
| 8 | 45 | 116 |
| **Total** | **957** | **1,539** |

The factorizations have 918 distinct prime divisors at least 23. The largest is 20,734,029,627,969,201,437. The JSON includes a recursive Pratt certificate for every factor used. In increasing order it records 1,560 nodes above the initial prime 2. At each node `n` the verifier checks the entire already certified factorization of `n−1`, a witness `a` with `a^(n−1) = 1 mod n`, and `gcd(a^((n−1)/q)−1,n) = 1` for each prime divisor `q` of `n−1`. For any prime divisor `r` of `n`, the order of `a` modulo `r` must be `n−1`, forcing `r ≥ n`. This proves primality recursively.

For each exceptional pair with a twist, the checker recomputes the modular Ryser sum and compares it with an independently calculated integral permutation sum reduced modulo the prime. It tests coprimality and nonvanishing for 817 witnesses with `h = 3`, 535 with `h = 5`, 164 with `h = 7`, 20 with `h = 11`, and one with `h = 13`.

## The two triple exceptions

| Digits | Prime | `P₁(D)` | Coprime powers tested | All normalized row triples | Distinct normalized row triples |
|---|---:|---:|---:|---:|---:|
| `{3,7,8}` | 73 | 1,314 | 24 | 5,184 | 4,970 |
| `{5,7,8}` | 89 | 1,780 | 40 | 7,744 | 7,482 |

In these two cases every coprime power modulo `p−1` gives a zero permanent. The verifier checks this with both formulas for each such power. Scaling all coefficients by the inverse of their first entry reduces every ordered triple to `(1,b,c)`. For every nonzero `b` and `c`, the verifier tests digit permutations until it finds three distinct products. This direct argument also covers repeated coefficients in these two cases. The general statement above assumes distinct coefficients.

`generate.py` optionally rebuilds the JSON using candidate twists from the parent directory's `distinct-twists.tsv`. Its primality guesses and factorization routine produce proposed data only. Verification rechecks every factor and derives the full list of required exceptional pairs from the certified products. Decimal strings preserve large integers in JSON readers that lack arbitrary-precision numeric types.
