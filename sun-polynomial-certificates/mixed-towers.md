# Mixed prime-power towers for Sun's polynomials

Let \(g_n(X)=\sum_{k=0}^n\binom nk^2\binom{2k}kX^k\). The statements here concern irreducibility over \(\mathbb Q\).

## A restriction on every rational factor degree

Let \(p\) be an odd prime, \(m>0\), and \(p\nmid\binom{2m}m\). Define the integral polynomial
\[
D(X)=\big(g_m(X^p)-g_m(X)^p\big)/p .
\]
If \(\gcd(\bar D,\bar g_m)=1\) over \(\mathbb F_p\), then **every rational factor of \(g_{mp^a}\) has degree divisible by \(p^a\)** for every \(a\ge1\).

First, \(g_{mp^a}(X)\equiv g_m(X^{p^a})\pmod{p^2}\). At one step \(\binom{mp}j\) is divisible by \(p\) when \(p\nmid j\), by \((1+X)^{mp}\equiv(1+X^p)^m\bmod p\). Its square then vanishes modulo \(p^2\). For the remaining coefficients use \(\binom{bp}{cp}\equiv\binom bc\bmod p^2\). Indeed \((1+X)^p=1+X^p+pH(X)\), where the degrees of \(H\) lie in \([1,p-1]\). Modulo \(p^2\) the only additional term in its \(b\)-th power is \(bpH(X)(1+X^p)^{b-1}\), which has no terms at degrees divisible by \(p\). The case \(b=0\) is immediate. Iterating gives the claim. It also gives \(\bar g_{mp^a}=\bar g_m^{p^a}\), so the leading coefficient stays nonzero.

By Gauss's lemma a rational factorization can be represented, up to constant factors, as \(g_{mp^a}=AB\) with \(A,B\in\mathbb Z[X]\). Its content is one since the constant coefficient is one. Suppose some irreducible monic polynomial \(\phi\) divides both \(\bar A\) and \(\bar B\). Choose any monic integral lift \(\Phi\), and write \(t\) for \(X\) in \(R=(\mathbb Z/p^2)[X]/(\Phi)\). The ring is free over \(\mathbb Z/p^2\) on the powers of \(t\) below degree \(\deg\phi\). Thus \(pu=0\) in \(R\) if and only if \(u=0\) in \(R/pR\).

The values \(A(t),B(t),g_m(t)\) are all in \(pR\). Hence \(A(t)B(t)=g_m(t)^{p^a}=0\). The identity
\[
g_m(X^{p^a})-g_m(X)^{p^a}
 \equiv pD(X^{p^{a-1}})\pmod {p^2}
\]
holds since \(g_m(X^{p^{a-1}})\equiv g_m(X)^{p^{a-1}}\bmod p\) and their \(p\)-th powers agree modulo \(p^2\). Evaluating at \(t\) yields \(\bar D(t)^{p^{a-1}}=0\) in the field \(R/pR\). This implies \(\phi\mid\bar D\), contrary to the hypothesis. Consequently all copies of each residual irreducible factor of \(\bar g_{mp^a}\) occur on the same side of any factorization. Their multiplicities are multiples of \(p^a\), and reduction preserves both factor degrees. This proves the restriction, including when \(\bar g_m\) has repeated factors.

## The binary Newton polygon

If \(n=\sum_{i=1}^s2^{b_i}\) in binary with \(b_1>\cdots>b_s\), write \(S_0=0\), \(S_j=\sum_{i=1}^j2^{b_i}\). The vertices of the lower \(2\)-adic Newton polygon of \(g_n\) are exactly \((S_j,j)\), \(0\le j\le s\). Indeed \(v_2\binom{2k}{k}\) equals the number of ones in the binary expansion of \(k\) by Legendre's factorial formula. At \(k=S_j\), \(\binom nk\) is odd by Lucas. For \(S_j<k<S_{j+1}\), the integer \(k\) has the \(j\) high binary digits from \(S_j\) and at least one more, so the coefficient lies strictly above the segment. The slopes \(2^{-b_i}\) are strictly increasing.

Under multiplication the lower Newton polygons add by Minkowski addition. Equivalently, their edge vectors merge in increasing slope order. Each displayed edge \((2^{b_i},1)\) is primitive. Therefore each rational factor has degree equal to a sum of a subset of the binary digits \(2^{b_i}\). In particular \(2^{v_2(n)}\) divides the degree of every rational factor.

Take \(m=2^s\) with \(s\ge1\) and \(p\) odd. The two restrictions force \(2^sp^a\) to divide every factor degree, proving \(g_{2^sp^a}\) irreducible whenever the gcd test succeeds.

## Finite gcd certificates for infinite families

Normalize \(g_m\) to monic modulo \(p^2\) and reduce \(g_m(X^p)\) modulo this normalized polynomial. The remainder has coefficients divisible by \(p\). After division by \(p\), reducing modulo \(p\) gives a representative of \(\bar D\bmod \bar g_m\), since \(g_m(X)^p\) vanishes in the quotient. The [standard-library checker](mixed_stdlib.py) and a [separate FLINT implementation](mixed.py) perform these operations and check each gcd. In each row the gcd is one, so the conclusion holds for every \(a\ge1\).

| \(m\) | \(p\) | Reduced \(\bar D\) |
|---:|---:|---|
| 2 | 5 | \(3\) |
| 2 | 7 | \(2X+6\) |
| 2 | 13 | \(2X+11\) |
| 2 | 31 | \(17X+23\) |
| 4 | 11 | \(9X^3+3X^2+10X+5\) |
| 8 | 7 | \(6X^7\) |
| 16 | 7 | \(5X^{15}+6X^{14}+2X^8+6X^7+2X+1\) |
| 32 | 5 | \(4X^{31}+2X^{10}+3X^5+2\) |

At \(m=2,p=67\) the gcd is \(X+25\). This test alone gives no conclusion for that tower.

## Towers with more than two distinct prime divisors

Write \(m=2^s v\) with \(v\) odd. Suppose the gcd test succeeds at an odd prime \(p\) and \(v p^a\equiv1\bmod 2^B\) for some \(2^B>v\). Every rational factor degree is then \(2^s t p^a\) with \(0\le t\le v\). By the Newton polygon, the bits of \(t p^a\) are a subset of those of \(v p^a\). Its last \(B\) bits consequently give residue 0 or 1. Since \(p^a\) is invertible modulo \(2^B\), this requires \(t\equiv0\) or \(v\bmod 2^B\). Therefore \(t=0\) or \(v\), proving irreducibility.

Each condition persists on a residue class of exponents because powers of \(p\) are periodic modulo \(2^B\). The checker verifies both modular conditions in each of the following rows, so all the displayed polynomials are irreducible for every \(j\ge0\).

| \(m\) | \(p\) | \(2^B\) | exponent \(a\) |
|---:|---:|---:|---:|
| 3 | 7 | 4 | \(2j+1\) |
| 12 | 11 | 4 | \(2j+1\) |
| 15 | 47 | 16 | \(2j+1\) |
| 30 | 79 | 16 | \(2j+1\) |
| 35 | 11 | 64 | \(16j+1\) |
| 105 | 43 | 128 | \(32j+26\) |

## The tower at three, where the leading coefficient vanishes modulo three

Let \(h=3^a\), \(a\ge0\), and \(P=X^{2h}g_{2h}(1/X)\). This reciprocal is monic. The prime-square congruence gives \(P\equiv X^{2h}+8X^h+6\bmod 9\); for \(a=0\) this is exact over the integers. Thus \(\bar P=X^h(X-1)^h\) over \(\mathbb F_3\), while \(P(0)\equiv P(1)\equiv6\bmod9\). In a monic integral factorization, all copies of each of the roots \(0,1\) must therefore belong to one factor, since sharing either root makes the corresponding integer value divisible by 9. Two nonconstant factors must have degrees \(h,h\), which are odd. Reciprocation preserves these degrees because \(P(0)\ne0\). The binary polygon requires every factor degree of \(g_{2h}\) to be even, proving irreducibility for all \(a\).

## Reducing the degree \(2p\) obstruction to a quadratic factor

Fix a prime \(p>5\) and put \(f=g_{2p}\), \(G=g_2=1+8X+6X^2\). Its discriminant is 40, so \(G\) has only simple, nonzero roots modulo \(p\). Here \(\bar f=\bar G^p\) and \(f\equiv G(X^p)\bmod p^2\), hence
\[
f'(X)\equiv p\,X^{p-1}G'(X^p)\pmod{p^2}.
\]
Consider a factorization \(f=AB\) over the integers. At any irreducible \(\phi\mid\bar G\) its multiplicity in \(\bar A\) and in \(\bar B\) cannot both exceed one. Indeed, in the same free algebra \(R\) used above, such multiplicities would put each of \(A(t),B(t),A'(t),B'(t)\) in \(pR\), giving \(f'(t)=0\). But \(t\) and \(G'(t^p)\) are units modulo \(p\); their product times \(p\) is nonzero in \(R\).

If \(\bar G\) is irreducible, the only possible proper factor degrees are consequently \(2\) and \(2p-2\). If it splits, the multiplicity assigned to \(A\) for either of the two roots is in \(\{0,1,p-1,p\}\). Both factor degrees must be even by the binary polygon. Their possible positive degrees are therefore \(2,p-1,p+1,2p-2\). Moreover \(p-1\) is a binary submask of \(2p\) if and only if \(p\) is of the form \(2^j-1\). Indeed \(p-1\) clears the low bit of \(p\); for its bits to be present in \(2p\), each set bit of \(p\) above position zero must have its predecessor set. A putative degree \(p+1\) has complement \(p-1\).

It follows that for every **non-Mersenne prime \(p>5\)** a reducible \(g_{2p}\) has a quadratic rational factor. One can exclude even this possibility under the elementary condition \(6^{p-1}\not\equiv1\bmod p^2\). To see this for split \(\bar G\), take the two Hensel lifts \(u,v\in\mathbb Z/p^2\) of the distinct roots of \(G\). They satisfy \(uv=1/6\). If \(G(u^p)=G(v^p)=0\), then \(u^p=u\) and \(v^p=v\), since the other root has a different residue. Their product would force \(6^{p-1}=1\bmod p^2\). Thus at least one root cannot be shared by the two factors of \(f\), by evaluating \(f\equiv G(X^p)\bmod p^2\) at that lift. A degree-2 factor would have to select two copies of the other root; the remaining \(p-2\) copies contradict the derivative obstruction.

For irreducible \(\bar G\), work in \(R=(\mathbb Z/p^2)[t]/(G(t))\), with \(G\) made monic by a unit. The second root \(v=-8/6-t\) yields an involution interchanging \(t,v\). The residue of \(t^p\) is that of \(v\), distinct from that of \(t\). If \(G(t^p)=0\), the unit \(t^p-t\) therefore forces \(t^p=v\). Applying the involution and multiplying gives the same impossible congruence \(6^{p-1}=1\bmod p^2\). In this case neither a degree-2 factor nor any other proper factor is possible.

The [standard-library sieve](doubled_primes.py) checks all 5,761,452 primes \(7\le p\le 10^8\). Six primes are Mersenne primes in this interval (7, 31, 127, 8191, 131071 and 524287). Three primes are base-6 Wieferich primes (66161, 534851 and 3152573). For each of these nine, the general gcd test with \(m=2\) succeeds. Applying the preceding degree argument at every other prime proves irreducibility of \(g_{2p}\) up to \(p=10^8\). The cases \(p=3,5\) are covered by their tower proofs above. Reproduce the sieve using:

    python doubled_primes.py 100000000
