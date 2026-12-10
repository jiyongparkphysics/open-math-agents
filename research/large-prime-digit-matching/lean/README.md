# Lean results for decimal product matching

The arithmetic hypothesis of the large-prime reduction has a Lean proof. If every digit in a set of three through eight digits from 1 to 10 has a short product congruence using the other digits, the prime modulus is at most **6,841**. Prime 6,841 attains this cutoff. The proof checks 95 arithmetic certificates and their coverage of all 957 possible digit sets. [Arithmetic argument and witnesses](SharpCutoff.md) · [Standalone H1 proof](ArithmeticCutoff.lean) · [Sharpness proof](ArithmeticSharp.lean)

The reduction from the official eight-row matching problem to this arithmetic cutoff and a bounded matching hypothesis is in the existing upstream batch. The bounded matching hypothesis has a reproducible exhaustive integer proof. Its full Lean formalization remains open. [Upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/248957) · [Full mathematical argument and computation](../MatchingTheorem.md)

| Lean source | Verified statement |
| --- | --- |
| [Peeling.lean](Peeling.lean) | A failed square contains a smaller or equal failed square in which every entry collides outside its row and column. |
| [Two.lean](Two.lean) | A fully blocked two-by-two square is impossible for these digits at primes at least 23. |
| [Pivot.lean](Pivot.lean) | Each remaining digit forces a short cycle and a product congruence. Moduli at least 100 million admit a matching directly. |
| [Components.lean](Components.lean) | A failed square has a fully blocked failed sub-square in which every nontrivial row cut has a common product across the cut. |
| [Stabilizer.lean](Stabilizer.lean) | A unit whose multiplication preserves a nonempty subset of the ten digits is 1 at every prime at least 23. |
| [TwoValues.lean](TwoValues.lean) | If there are at most two distinct nonzero row coefficients, each may have arbitrary multiplicity. Every digit subset of the required size admits a matching. |
| [AdditiveMatching.lean](AdditiveMatching.lean) | Alon's additive transversal theorem, proved by alternating translated Vandermonde determinants. The first list may contain repeated entries. |
| [PrimeProjection.lean](PrimeProjection.lean) | In a cyclic group of order $qh$ with $q$ prime, injectivity of the $h$-th powers of the digits suffices for matching $k<q$ coefficients. This proves the decimal result for every safe prime $p=2q+1\ge23$, including $p=23$ in full. |

The files use Lean 4.33.1 and the Left to Solve formal-conjectures snapshot at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Put this directory on the Lean module search path together with that project's Mathlib cache. Build Peeling before its dependents, Stabilizer before TwoValues, AdditiveMatching before PrimeProjection, and ArithmeticTree and ArithmeticSound before ArithmeticSharp. The standalone H1 proof imports the included reduction under OMAReductions. That reduction imports the previously merged parent. [Upstream parent](https://github.com/lefttosolve2/open-math-agents/pull/244728) · [Alon's additive theorem](https://www.cs.tau.ac.il/~nogaa/PDFS/alt2.pdf)

The cyclic prime-power theorem now covers every digit subset at 533 specific primes. Lean also proves the eight-digit matching theorem for the separate endpoint 6,841. The two integer backends give a sharp upper bound of 211 for a fully blocked support. [Formalization, witnesses and reproducible counts](PrimePowerNotes.md)
