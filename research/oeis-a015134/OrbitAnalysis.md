# Fibonacci orbit counts and the remaining question in A015134

Let \(a(m)\) count the cycles of \(T(x,y)=(y,x+y)\) on residue pairs modulo \(m\). Each cycle represents one periodic Fibonacci-type sequence up to a shift. Write \(\pi(m)\) for the Pisano period. It is the order of \(T\) because \((0,1)\) and its image form a basis. [Official problem](https://lefttosolve.com/p/oeis-a015134) · [OEIS A015134](https://oeis.org/A015134)

**The full stated conjecture holds if and only if \(\pi(p^2)\ne\pi(p)\) for every odd prime \(p\ne5\).** The outstanding question is the existence of a Wall–Sun–Sun prime. A single exceptional prime would violate Bartell's formula already at exponent two. PrimeGrid reported that its search found none below \(2^{64}\). [Saha and Karthik, prime-period equivalence](https://arxiv.org/abs/1102.1636) · [PrimeGrid search](https://www.primegrid.com/forum_thread.php?id=10037&nowrap=true)

| Part of the official statement | Result checked in Lean |
|---|---|
| Bartell 2023 | All twelve identities hold for their stated exponent ranges. [Proof](lean/Bartell23.lean) |
| Bartell 2024, six specified primes | The formulas hold at every exponent for \(p=11,13,17,19,23,29\). [Uniform periods](lean/ExtraPrimes.lean) · [Two period lengths](lean/SplitCount.lean) |
| Bartell 2024, two general formulas | At each prime \(p\ne5\) whose period grows at the first lift, the count is proved at every exponent. The universal formulas together are equivalent to the prime condition above. [Equivalence](lean/H2Conditional.lean) |
| Nutt | For every \(m\ge1\), \(2a(m)\ge m+1\). [Proof](lean/NuttVerified.lean) |

## Where the exceptional prime enters

Let \(p\ne 5\) be an odd prime, \(d=\pi(p)\), and let \(\epsilon_p=1\) if exactly one of \(F_0,\dots,F_{d-1}\) is divisible by \(p\), with \(\epsilon_p=0\) otherwise. When \(\pi(p^2)\ne d\), the two general formulas can be written together as

\[
a(p^n)=1+\frac{(p+1)(p^n-1)+\epsilon_p n(p-1)}{d}\qquad(n\ge0).
\]

To see the contribution from each exponent, multiply pairs modulo \(p^{j-1}\) by \(p\). This embeds them equivariantly into the pairs modulo \(p^j\) with both coordinates divisible by \(p\). The remaining \((p^2-1)p^{2j-2}\) pairs are primitive. Write \(L=dp^{j-1}\). When \(\epsilon_p=0\), all primitive pairs have period \(L\). When \(\epsilon_p=1\), precisely \((p-1)p^{j-1}\) primitive pairs on one line have period \(L/2\), and all the others have period \(L\). Each point contributes the reciprocal of its period to the cycle count. Hence the increment is \(((p^2-1)p^{j-1}+\epsilon_p(p-1))/d\). Summing from the single cycle at modulus one gives the formula. [Prime-power periods](lean/UnramifiedField.lean) · [Zero-count criterion](lean/UnramifiedMembership.lean) · [Count and increment](lean/H2Conditional.lean)

For the converse, suppose \(\pi(p^2)=d\). The \(p^4\) pairs modulo \(p^2\) all lie on cycles of length at most \(d\), so \(d\,a(p^2)\ge p^4\). Either proposed formula would instead give

\[
d\,a(p^2)\le d+(p+1)(p^2-1)+2(p-1)<p^4 .
\]

The last inequality uses \(d\le p^2\), since the state space modulo \(p\) has only \(p^2\) elements, and \(p\ge3\). This contradiction at \(n=2\) proves the necessity of the first-lift condition. [Lean obstruction](lean/Wss.lean)

## Two and five

At 2 every nonzero vector mod 2 has period 3. We have \(T^3=I+2T\) and \(T^6=I+4(T+T^2)\), with \(T+T^2=I+2T\) invertible modulo 2. Squaring \(I+2^hU\), \(h\ge2\), raises the exponent by one and preserves invertibility of its leading matrix mod 2. This gives period \(3\cdot2^{j-1}\) for every primitive vector at level \(j\), hence \(2^{j-1}\) new cycles. Summing them gives \(a(2^n)=2^n\).

At 5 let \(B=T^4-I\). Then \(B^2=5T^4\). Modulo 5 its kernel is \(x+3y=0\). In the algebra \(\mathbb Z_5[T]\), the quotient by \(B\) is the field with five elements, since the determinant of multiplication by \(B\) is \(-5\). Here \(B^2\) generates the ideal \((5)\). The binomial expansion yields \(T^{4\cdot5^i}-I=5^i B U_i\), with \(U_i\) a unit. For the first lift, divide \((I+B)^5-I\) by \(5B\). The result is 1 modulo \(B\), using \(B^4/5=5T^8\). Further lifts preserve the unit property. Identify states with the cyclic algebra module using the basis \((1,0),T(1,0)\). A primitive state has \(B\)-adic valuation zero or one, because \(B^2\) generates \((5)\). On its first nonzero quotient \(T\) acts by \(3\bmod5\), of order 4. Thus periods on and off the kernel line modulo 5 are \(4\cdot5^{j-1}\) and \(20\cdot5^{j-1}\), respectively. Their primitive point counts are \(4\cdot5^{2j-2}\) and \(20\cdot5^{2j-2}\), giving \(5^{j-1}\) cycles of each type. Summing proves \(a(5^n)=(5^n+1)/2\).

## Fixed primes and the nine mixed moduli

The last column is \((F_d,F_{d+1})\bmod p^2\). Iterate \((0,1)\) to its first return modulo \(p\) to reproduce the table. The last column differs from \((0,1)\) in each row, so the period grows modulo \(p^2\) for all eight primes.

| \(p\) | \(d\) | zeros in one period | pair mod \(p^2\) |
|---:|---:|---:|---:|
|3|8|2|(3,7)|
|7|16|2|(7,29)|
|11|10|1|(55,89)|
|13|28|4|(91,131)|
|17|36|4|(34,18)|
|19|18|1|(57,210)|
|23|48|2|(368,185)|
|29|14|1|(377,610)|

Substitution gives the six fixed-prime Bartell2024 identities. For coprime moduli, CRT pairs a cycle of length \(L\) with a cycle of length \(h\) to give \(\gcd(L,h)\) cycles. The small-modulus cycle lengths, with multiplicities, are \(2:[1,3]\), \(3:[1,8]\), \(4:[1,3,6,6]\), \(5:[1,4,20]\), \(6:[1,3,8,24]\), and \(10:[1,3,4,12,20,60]\). The weights below are \(\sum_h\gcd(L,h)\) for a new cycle at level \(j\). Both period types at 5 have the same weight.

| prime | coprime multiplier \(m\) | weights at \(j=1,2,\ldots\) |
|---:|---:|---|
|2|3|2, 3, 5, then 9|
|3|2|2, then 4|
|3|5|9 throughout|
|3|10|18, then 36|
|5|2|2 throughout|
|5|3|5 throughout|
|5|4|6 throughout|
|5|6|10 throughout|
|7|2|2 throughout|

Start with \(a(m)\) and add the weights times the new prime-power cycle counts at each level. The geometric sums give the nine mixed-modulus identities and thus complete Bartell2023. For example \(a(3\cdot2^3)=2+2+6+20=30\). Each subsequent level adds \(9\cdot2^{j-1}\). For \(5^n\) and \(m=2,3,4,6\), this rule is simply \(a(m5^n)=a(m)+w(5^n-1)/2\).

## Nutt's inequality

Let \(b(m)\) count the cycles of \(T^2\). Each even-length \(T\)-cycle splits into two under \(T^2\). Each odd-length cycle stays one, including the fixed zero state. Thus \(2a(m)\ge b(m)+1\). CRT gives \(b(uv)\ge b(u)b(v)\) for coprime \(u,v\).

For \(p\ne5\), the order of \(T^2\bmod p\) is at most \(p+1\). In the split case the eigenvalues have orders dividing \(p-1\). In the nonsplit case Frobenius exchanges the two eigenvalues, giving \(\alpha^{p+1}=\alpha\beta=-1\). At 2 the order is 3. By binomial expansion, raising a matrix congruent to \(I\bmod p\) to the \(p^{j-1}\)-th power gives \(I\bmod p^j\). Primitive pairs therefore have \(T^2\)-period at most \((p+1)p^{j-1}\), giving at least \((p-1)p^{j-1}\) cycles. At 5 the two primitive \(T\)-periods are even, giving exactly \(4\cdot5^{j-1}\) primitive \(T^2\)-cycles. Summing gives \(b(p^n)\ge p^n\). CRT gives \(b(m)\ge m\), proving Nutt's inequality.

## Valuation formula for an arbitrary odd prime other than five

The following argument also gives the orbit count in the hypothetical exceptional case. The Lean equivalence above uses only ordinary first lifts and the counting contradiction.

Fix an odd prime \(p\ne5\). Put \(d=\pi(p)\), and let \(s\) be the greatest integer with \(T^d\equiv I\bmod p^s\). It exists because \(T^d\ne I\) over the integers. Set \(D_j=d\,p^{\max(0,j-s)}\). Let \(\epsilon_p=1\) when there is exactly one Fibonacci zero in a complete period modulo \(p\), and \(0\) otherwise. The number of new cycles at level \(p^j\) is

\[
\frac{(p^2-1)p^{2j-2}+\epsilon_p(p-1)p^{j-1}}{D_j},\qquad j\ge1.
\]

Multiplication by \(p\) embeds the old states equivariantly. The remaining primitive pairs have at least one coordinate prime to \(p\). There are \((p^2-1)p^{2j-2}\) of them.

Diagonalize \(T\) over the integers of the unramified splitting field of \(X^2-X-1\) over \(\mathbb Q_p\). The two roots \(\alpha,\beta\) are units because \(\alpha\beta=-1\), and their difference is a unit because its square is five, so the change of basis preserves primitivity. In the nonsplit case Frobenius interchanges the eigen-coordinates (use the conjugate eigenvectors \((1,\alpha),(1,\beta)\)), so both eigen-coordinates of a primitive pair are units.

Modulo \(p\), the two eigenvalues satisfy \(\alpha\beta=-1\). If one has odd order \(t\), the other has order \(2t\). If \(4\mid t\), the other has order \(t\), being its \(t/2-1\) power. If \(t\equiv2\bmod4\), the other has order \(t/2\). Thus one root has order \(d\), and unequal orders occur only in the split case, with short order \(d/2\) odd. Binet's formula says that the zero indices are the multiples of the order of \(\alpha/\beta\). Taking \(\alpha\) to have order \(d\), the order of \(-\alpha^2\) is \(d\) in the unequal case and less than \(d\) in the equal case. Consequently the unequal case is exactly \(\epsilon_p=1\).

As \(d\) is even, \(\beta^d=\alpha^{-d}\), and both valuations \(v_p(\alpha^d-1),v_p(\beta^d-1)\) equal \(s\). If \(\beta\) has short order, \(\beta^{d/2}+1\) is a unit, so \(v_p(\beta^{d/2}-1)=s\) too. For a unit \(u\) and \(h\ge1\), the binomial expansion gives \(v_p((1+p^h u)^p-1)=h+1\). An exponent prime to \(p\) preserves \(h\). Thus the long and short orders at level \(j\) are respectively \(D_j\) and \(D_j/2\). A primitive vector with unit long coordinate has full period. If the short coordinate is a unit and the long coordinate is nonzero but divisible by \(p\), the latter still supplies the missing factor two and the unit short coordinate supplies \(D_j/2\). This number is odd, so the combined period is \(D_j\). The only shorter primitive periods are the \(\varphi(p^j)\) points exactly on the short eigenline when it exists. Counting gives the displayed formula.

At an exceptional prime, the increment at \(j=2\) in this formula is \(p\) times Bartell's prediction. The Lean proof checks this failure directly using the orbit-size inequality above.
