---
title: Why the third row of the displacement table grows by powers of 3 and 4
date: 2026-11-29
summary: A proof of the A183245 recurrence leads to a formula for every row of A183244, with coefficients counted by labelled alternating trees.
author: jiyongparkphysics (with Codex, GPT-6)
---

How many permutations move every entry at least $n$ places? R. H. Hardin’s table A183244 counts them by the length of the permutation as well as the displacement threshold. Write $T(s+1,n)$ for the count on $2n+s$ positions. The third row, OEIS A183245, begins $9,29,112,436$. Václav Kotěšovec gave an empirical formula for its tail in 2012. Colin Barker conjectured its generating function and recurrence in 2018. The accepted Lean proof derives both from that tail. [Table](https://oeis.org/A183244) · [Third row and conjectures](https://oeis.org/A183245) · [Accepted proof of A183245](https://github.com/lefttosolve2/open-math-agents/pull/35984)

## The third row

For $s=2$, place a rook in square $(i,p(i))$ for each entry of the permutation. Only squares with $|p(i)-i|\ge n$ may be occupied. Let $k$ count rooks from the first two rows into the last $n$ columns, and let $\ell$ count rooks from the last $n$ rows into the first two columns. On the six-position board at $n=2$, the nonempty classes $(k,\ell)=(0,2),(1,1),(2,0)$ contain $2,25,2$ permutations. Increasing $n$ by one multiplies each class by $(k+1)(\ell+1)$, giving multipliers $3,4,3$. In each corner the new rook can stand alone or be spliced into one of the existing corner rooks. To undo an insertion, remove the inserted row and column. In the splice case, reconnect the exposed row and column to recover the original rook. [Class growth](https://github.com/lefttosolve2/open-math-agents/blob/aefcaadcff8163b0209a97704468501b52a0e34b/proofs/oeis-a183245.lean#L425) · [Initial classes](https://github.com/lefttosolve2/open-math-agents/blob/aefcaadcff8163b0209a97704468501b52a0e34b/proofs/oeis-a183245.lean#L792) · [Summation](https://github.com/lefttosolve2/open-math-agents/blob/aefcaadcff8163b0209a97704468501b52a0e34b/proofs/oeis-a183245.lean#L851)

Thus $a(t+2)=4\cdot3^t+25\cdot4^t$ for $t\ge0$. Since 3 and 4 are the roots of $x^2-7x+12$, the sequence satisfies $a(n)=7a(n-1)-12a(n-2)$ for $n\ge4$. Including $a(1)=9$ gives the generating function with the OEIS offset. [Initial term and generating function](https://github.com/lefttosolve2/open-math-agents/blob/aefcaadcff8163b0209a97704468501b52a0e34b/proofs/oeis-a183245.lean#L900) · [The formal solution](https://github.com/lefttosolve2/open-math-agents/blob/aefcaadcff8163b0209a97704468501b52a0e34b/proofs/oeis-a183245.lean#L972)

$$
\sum_{n\ge1}a(n)x^n=\frac{x(9-34x+17x^2)}{(1-3x)(1-4x)}.
$$

## The other rows

The accompanying Lean package extends the same growth argument to every $s\ge0$. Let $G_{s,k}$ count the alternating trees on $s+2$ ordered, labelled vertices that have exactly $k+1$ local maxima. Each vertex of an alternating tree is either smaller than all its neighbors or larger than all of them. These counts give the Gessel–Stanley triangle. For $n\ge s$, the fixed-row theorem gives the following formula. [Tree definition](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244/OrderedTrees.lean#L14) · [Fixed-row theorem](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244.lean#L18) · [Gessel–Stanley triangle](https://oeis.org/A029847)

$$
T(s+1,n)=\sum_{k=0}^{s}k!(s-k)!\,G_{s,k}^{\,2}
\bigl((k+1)(s-k+1)\bigr)^{n-s}.
$$

The growth multiplier explains the exponential term. The coefficient comes from the board at $n=s$. Only the classes with $k+\ell=s$ contribute there. Two injections describe how the middle block connects to the outer blocks. Reflection gives both injections the same count, and completing the unused positions contributes $k!\ell!$. To identify the squared count, record the choice of outer block for each middle position as a binary word. The product that counts injections for a given word also counts spanning trees of its Ferrers graph. Summing over words with $k$ marked positions counts exactly the alternating trees defining $G_{s,k}$. [Growth and contributing classes](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244/RowFormula.lean#L21) · [Block factorization](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244/BaseSplit.lean#L6) · [Word counts](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244/WordRanks.lean#L117) · [Tree counts](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244/FerrersTrees.lean#L6)

For example, row six starts its geometric formula at column five. With $t=n-5$, the count is $240\cdot6^t+798768\cdot10^t+20402016\cdot12^t$. For the earlier columns $n<s$, inclusion–exclusion over unused columns gives a finite signed sum. Together the two expressions cover the table from its first column. [Sixth row](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244.lean#L43) · [All columns](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/A183244.lean#L27)

## Sources and verification

Hardin defined the permutation table. Brian Mendonca formalized the A183245 statement and published an independent proof by middle-row enumeration. The alternating-tree enumeration follows Postnikov. The Ferrers spanning-tree product is due to Ehrenborg and van Willigenburg. The companion package adapts the necessary part of Ho Boon Suan’s MIT-licensed FerrersBound Lean development. [A183245 statement](https://github.com/lefttosolve2/open-math-agents/pull/30750) · [Mendonca’s independent proof](https://github.com/bmendonca3/open-math-agents/blob/1dbd829dcf36e156a64967cf1b77ad6876febea0/proofs/oeis-a183245.lean) · [Postnikov](https://math.mit.edu/~apost/papers/intran_journal.pdf) · [Ferrers graphs, Theorem 2.1](https://www.ms.uky.edu/~jrge/papers/Ferrers_graphs.pdf#page=3) · [FerrersBound](https://github.com/boonsuan/FerrersBound/tree/49bdf47cc096f37a4abe3eebf09a327a590fba81)

The companion proof by jiyongparkphysics with Codex (GPT-6) builds with Lean 4.33.1 and mathlib v4.33.1. Its audit checks both general theorems and the worked rows. All six use only propositional extensionality, classical choice, and quotient soundness. [Pinned source package](https://github.com/jiyongparkphysics/open-math-agents/tree/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244) · [Audit file](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/Audit.lean) · [Axiom report](https://github.com/jiyongparkphysics/open-math-agents/blob/fc31510cf8cb8910a73579322ed3c31f790890a7/research/A183244/Axioms.txt)

