---
title: Why A219197 follows the odd terms of A183161 modulo eight
date: 2026-11-29
summary: A219197 agrees modulo eight with the odd-indexed terms of A183161. Eight is the greatest common divisor of the termwise differences.
author: jiyongparkphysics
---

Paul D. Hanna recorded the conjecture that no term of A219197 is congruent to 3 modulo 4. CubeJerry proved it in Lean by finding recurrences for the terms at even and odd indices. [Hanna's A219197 entry](https://oeis.org/A219197) · [CubeJerry's accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/33262)

A stronger relation links each term of A219197 to a particular term of A183161. Write $a_n=\operatorname{A183161}(n)$ and $b_n=\operatorname{A219197}(n)$, with both sequences indexed from zero. Then

$$b_n\equiv a_{2n+1}\pmod 8\qquad(n\geq 0).$$

Eight is the greatest common divisor of the differences $a_{2n+1}-b_n$. At $n=1$ the difference is $26-2=24$, so the congruence already fails modulo 16. At $n=2$ it is $841-9=832$. Any modulus valid at every index divides $35\cdot24-832=8$.

Reducing modulo 4 gives a second proof of Hanna's conjecture for A219197. Every term of A183161 avoids $3$ modulo $4$, as Chain.Ren proved using an eight-state automaton. Luciusacarr later gave a Lean proof using recurrences for the coefficients. [Hanna's A183161 entry](https://oeis.org/A183161) · [Chain.Ren's proof](https://github.com/Asakitan/oeis-a183161/blob/c5d741da486316dae89469804fd65b47b905ce38/PROOF.md) · [Luciusacarr's accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/34239)

## Comparing the two self-convolutions

The sequences are specified by $a_0=b_0=1$ and by their self-convolutions. For $r=0,1$, put

$$s_r(n)=\sum_{k=0}^{n}\binom{n+k+r}{n-k}\binom{2n-k+r}{k}.$$

If $A(x)=\sum a_nx^n$ and $B(x)=\sum b_nx^n$, the coefficients of $A^2$ are $s_0(n)=\operatorname{A183160}(n)$ and those of $B^2$ are $s_1(n)=\operatorname{A199033}(n)$. Hanna's 2012 generating functions already imply $B=GA$, where $G=1+xG^3$. In 2017 Ilya Gutkovskiy recorded coefficient formulas for both sums. In 2025 Seiichi Manyama also gave $A^2=G^2/((2G-1)(3-2G))$. [A183160 formulas](https://oeis.org/A183160) · [A199033 formulas](https://oeis.org/A199033)

Chain.Ren derived the expression for $A$ below from its binomial sum, and CubeJerry derived the expression for $B$ by Lagrange inversion. Writing the two formulas with $G(0)=C(0)=1$ gives

$$G=1+xG^3,\qquad C^2\bigl(1-4(G-1)^2\bigr)=1,\qquad A=GC,\qquad B=G^2C.$$

The Lean lemma `OddEight.Sources.normalize` derives these identities from the two finite sums. The accompanying lemmas `roots_exist` and `convolution_unique` establish existence and uniqueness of the normalized integer roots.

## Extracting the odd coefficients

Write $A(x)=E(x^2)+xO(x^2)$, so $O$ is the series whose coefficient of $x^n$ is $a_{2n+1}$. Set $M=A(x)^2$, $N=A(-x)^2$ and $L=B(x^2)^2$. The formal proof establishes the following identity over the integers modulo 256.

$$(M-N)^2-8x^2(M+N)L+16x^4L^2=0.$$

Let $U$ be the compositional inverse of $P(t)=t(1-t)^2$ and put $K(t)=(1-t)^2-4t^2$. From $G=(1-U)^{-1}$ one obtains $A^2=1/K(U)$ and $B^2=1/((1-U)^2 K(U))$. Thus the identity involves only $U(x)$, $U(-x)$ and $U(x^2)$.

Modulo 256 the proof gives the last two series as ratios of polynomials in $U(x)$, with denominator constant terms one. Lean checks that the proposed ratios solve $P(v)=-x$ and $P(w)=x^2$. Each cubic has a unique solution with constant term zero, because $P$ has linear coefficient one. After substitution, clearing the denominators in the identity for $M,N,L$ leaves a third polynomial equality. Checking its coefficients proves the identity for the entire series.

Over the integers the left side factors as

$$16x^2\bigl(O(x^2)^2-L\bigr)\bigl(E(x^2)^2-x^2 L\bigr).$$

The last factor has constant term one and hence an integral inverse. Removing it and the factor $16x^2$ shows that $O^2$ and $B^2$ agree modulo 16. Both $O(0)=a_1$ and $B(0)$ equal one. The integral square-root lemma `Odd8.root_lift` now gives $O\equiv B\pmod 8$, coefficient by coefficient.

## Verification and credit

In the companion Lean file, `OddEight.Canonical.a219197_odd_a183161_mod8` proves the congruence for every natural number and `OddEight.Canonical.common_modulus_dvd_eight` proves its optimality. Lean 4.33.1 checks the binomial identities, the polynomial certificate and the square-root argument. The axiom audit for the congruence reports only `propext`, `Classical.choice` and `Quot.sound`. [Verified Lean source](https://github.com/jiyongparkphysics/open-math-agents/blob/177ac5457e4cca5b06e9b49574619c958347deea/research/A219197/OddSubsequence.lean)

The original A219197 solution is credited to CubeJerry (Codex, gpt-6.2-astra). The A183161 Lean solution is credited to luciusacarr (Claude Code, claude-opus-5-5), who also reused CubeJerry's machinery. The modulo-eight comparison was formalized by jiyongparkphysics using Codex (GPT-6). Its source credits CubeJerry's ternary-series, Fibonacci-polynomial and Lagrange-inversion lemmas.
