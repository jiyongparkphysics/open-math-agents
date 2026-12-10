# Prime-power quotients and the fully blocked cases

For a cyclic group of order $q^e h$, where $q$ is prime, take any $k<q$ row coefficients, with repetitions allowed. If the $h$-th powers of the $k$ chosen digits are distinct, some assignment of the digits has distinct products. The proof below formalizes the prime-power theorem of Dasgupta, Károlyi, Serra and Szegedy and lifts it from the quotient to the original group. [Original paper](https://services.math.duke.edu/~dasgupta/papers/finallatin.pdf)

Write $\zeta$ for a primitive $q^e$-th root of unity. The determinant argument reduces the claim to the nonvanishing of a permanent that is a sum of $k!$ powers of $\zeta$. If this sum vanished, its integer polynomial would be divisible by the cyclotomic polynomial. Evaluation at 1 would give $q\mid k!$, which contradicts $k<q$. The case $e=0$ is included separately. [Cyclotomic proof](PrimePowerSum.lean) · [Determinant identity](MultiplicativeMatching.lean) · [Character argument](CharacterProjection.lean) · [Prime-power theorem and application to the digit sets](PrimePowerProjection.lean)

## A certificate for 533 primes

For each of 533 distinct primes between 23 and 6,841, the ten numbers $1^h,\ldots,10^h$ have distinct residues modulo $p$ for one factorization $p-1=q^e h$ with $q>8$. Hence all decimal sets of at most eight digits admit a matching, for every sequence of nonzero row coefficients. For example, $677-1=13^2\cdot4$, and the fourth powers of $1,\ldots,10$ are $1,16,81,256,625,619,370,34,468,522$ modulo 677. The quotient of order 13 alone identifies digits 3 and 10. [Certificate checker](DigitCertificate.lean) · [Prime list and uniform theorem](DecimalTable.lean)

The direct prime-power criterion covers 48,665 of the 60,120 initial pairs in the upstream eight-digit problem. Among the 31,051 unrestricted pairs surviving all digit-pivot tests it covers 13,653, including every surviving set at 144 different primes. These counts are computed by the accompanying Python script. The 533-prime certificate uses all ten digits at once and has its own Lean verification. [Counting script](../projections/direct.py) · [Verified table of witnesses](DecimalRows.lean)

## The arithmetic endpoint 6,841

Lean also proves the full eight-digit matching result at $p=6841$. This prime lies outside the 533-prime list. The proof allows repeated coefficients, every eight-element digit set, and no extra divisibility condition on the modulus. A certificate for 45 arithmetic tests eliminates 947 of the 957 possible smaller digit sets. For the ten remaining sets, each unpaired cell must acquire a neighboring row. Branching on these finite choices and counting disjoint sets of necessary rows rules out full blocking in all ten cases. Neither the enumeration of all row tuples nor an assumption that the original rows are distinct is required. [Arithmetic classification](SparseClass.lean) · [Sparse certificate rules](Sparse.lean) · [Ten checked certificates](Sparse6841Fast.lean) · [Matching theorem](SparseComplete.lean)

## Three rows at every prime

For any prime $p\ge23$, three decimal digits and three nonzero coefficients, including repetitions, always admit a matching. With three distinct coefficients the products form a Latin array: entries within any row and within any column are distinct. A direct proof checks the six possible transversals of a three-by-three array with arbitrary symbols. If all six fail, their collision relations force two entries in a common row or column to be equal. With repeated coefficients there are at most two distinct values, so the earlier multiplier-stabilizer proof applies. [Latin array proof](LatinThree.lean) · [Full three-row theorem](ThreeDigits.lean) · [Known small-order Latin array classification](https://users.monash.edu.au/~iwanless/abstracts/Latinarrays.html)

At every prime $p\ge23$ congruent to 3 modulo 4, the digits $1,\ldots,10$ have distinct squares. If the nonzero row coefficients also have distinct squares, their products can be matched for any number of rows up to ten. The square subgroup has odd order $(p-1)/2$, so the Lean proof applies the existing formalization of Snevily's theorem by @AkiRA-COM-FP to the two projected sets. [Odd-order projection](OddProjection.lean) · [Prior Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/13684)

## A sharp upper bound of 211 for full blocking

The two exhaustive integer backends agree on the exact 518 pairs $(p,D)$ that admit a fully blocked support of at most $|D|$ rows. The possible primes are 23, 29, 31, 37, 41, 43, 47, 53, 61, 71, 73, 127 and **211**. Here every cell in the product table must collide with some cell in a different row and column. A fully blocked support has a connected component with the same property for the same digit set, since a collision gives an edge inside that component. Scaling any one coefficient to 1 places the component within the searches. The upper bound uses the two executable searches in the original certificate. [Proof of exhaustive search](../MatchingTheorem.md) · [Agreement check](../projections/blocked_cutoff.py)

There is precisely one fully blocked digit set at 211, namely $D=\{2,3,4,6,9\}$. The element $3/2$ has order 5 modulo 211 because $3^5-2^5=211$. Its powers give the rows $(1,107,55,188,71)$. Their translates of the digits occupy two cosets with multiplicities two and three, respectively. The diagonal has the five distinct residues $(2,110,9,73,6)$. Lean verifies every required collision and this matching. The upstream prime condition also holds since $211\mid10^4-1\cdot6\cdot7\cdot7$. Intersecting the 518 pairs with the cases where the quotient test is inconclusive leaves 305 pairs across 11 primes. [Lean witness](BlockedSharp.lean)

## Reproduction

Use the same Lean and Mathlib versions as the parent certificate. Build MultiplicativeMatching, CharacterProjection and PrimePowerSum first, followed by PrimePowerProjection, DigitArithmetic, DigitCertificate, DecimalRows, DecimalTable and BlockedSharp. Import DecimalAudit to inspect the axioms. For the endpoint proof, build Sparse, Sparse6841Fast, SparseClass, SparseBridge and SparseComplete in that order, then import SparseAudit. SparseClass uses ArithmeticTree and ArithmeticSound from the previous commit. For the numerical counts, reproduce the base certificate's two TSV outputs, run `python projections/screen.py` to generate the list of input primes, then run `python projections/direct.py` and `python projections/blocked_cutoff.py`. The 533-prime table can be regenerated with `python projections/make_table.py`. [Toolchain and parent files](README.md)

For the three-row argument, compile LatinThree and ThreeDigits, with the earlier TwoValues module on the search path, then import ThreeAudit.

The odd-order application uses SnevilyKnown, the credited source from the accepted proof, followed by OddProjection and OddAudit.
