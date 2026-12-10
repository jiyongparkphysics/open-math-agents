# Eight-digit matching for primes above 3,000 and for 29

For every prime `p > 3000`, choose any eight different digits from `{1,…,10}` and any eight nonzero coefficients modulo `p`. The coefficients may repeat. An ordering of the digits makes the eight coefficient–digit products pairwise distinct. The Lean theorem is `RationalSparse.Range.matching_above_3000`. [Theorem](../lean/RangeComplete.lean) · [Axiom audit](../lean/RangeAudit.lean)

For `p = 29`, the same conclusion holds for every eight-element digit set **containing 1**, including arbitrary repetitions of the coefficients. This covers all 36 such sets. The independent, single-file Lean proof `AllDigits29.p29` projects multiplicative exponents onto the cyclic group of order 14. After a translation and sorting, the eight coefficients are represented by a leading zero and seven nondecreasing exponents. The file certifies 1,638 candidate digit permutations across the 36 digit sets and checks that they cover all required normalized exponent lists. Distinct products in the quotient lift to distinct products modulo 29. [Theorem and embedded certificate](../lean/Prime29AllDigits.lean)

## The proof above 3,000

If a matching fails, peeling produces a subset of the digits with a fully blocked product table. Every digit in this smaller table must satisfy a short product congruence. The 95 factorized integer identities in `ArithmeticNumbers.lean` restrict the primes that can divide all the resulting obstructions. `RangeCoverage.lean` checks every digit subset of sizes three through eight and either excludes it arithmetically or identifies the certificate that applies. The arguments for at most two remaining digits are in `Two.lean`. [Peeling lemma](../lean/Peeling.lean) · [Cycle congruence](../lean/Pivot.lean) · [Arithmetic rules](../lean/RangeRules.lean)

The remaining computation has 454 digit sets and 2,471 pairs of a prime and digit set across 119 prime values. Each digit set uses one tree that works simultaneously for the indicated primes. Begin with the normalized support row 1. A cell without another representation among the rows already present forces an additional row from a finite list of digit ratios. At a terminal node, pairwise disjoint lists force more distinct rows than are available. Integer cross multiplication and greatest common divisors certify disjointness at every relevant prime. The 454 trees have 6,056 nodes in total, with at most 610 in a single tree. [Tree checker](../lean/RationalTree.lean) · [Lifting argument](../lean/RationalLift.lean) · [Final application](../lean/RangeApply.lean)

## Reproduction

The source modules contain the complete certificates. In a Mathlib environment matching the repository's pinned Lean 4.33.1, start `lake env bash`, change to this research folder's `lean` directory, and run the following with standard Bash. There are no project-specific native dependencies.

```bash
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for m in Peeling ArithmeticTree Sparse RationalLift Pivot Two ArithmeticSound \
         ArithmeticNumbers SparseBridge RationalTree RationalRecords RatRules \
         RangeIndex RangeNumbers{0..7} RangeRules RangeCoverage RangeApply \
         RangeComplete RangeAudit; do
  lean -j 1 -o "$m.olean" "$m.lean" || exit 1
done
lean -j 1 Prime29AllDigits.lean
```

Both endpoint audits report `propext`, `Classical.choice` and `Quot.sound`. The standalone `p = 29` check with one worker took 112.04 seconds and sampled at 3,372.3 MiB peak resident memory on the verification machine.

The optional Python generators use the standard library. From `sparse`, `python multi.py --family coarse` regenerates `rational-coarse.json` from the certified arithmetic records. `python range_pack.py` renders `RangeIndex.lean`, the eight `RangeNumbers` modules and `RangeRules.lean`. The final Lean proof checks the rules, the full cover and the trees. [Search](multi.py) · [Data](rational-coarse.json) · [Lean table generator](range_pack.py)
