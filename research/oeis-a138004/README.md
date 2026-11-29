# Partial results on the binary Ducci prime-only conjecture

For an odd integer $k$, iterate the map sending a binary circular word $x$ of length $k$ to the word with entries $x_i+x_{i+1}$ modulo two. OEIS A138004 asks whether the existence of exactly one cycle length among nonzero periodic words forces $k$ to be prime. Breuer, Lötter and van der Merwe posed this as Question 6.1. The unrestricted implication remains open. [OEIS](https://oeis.org/A138004) · [Original paper](https://www.sciencedirect.com/science/article/pii/S107157970500105X)

## Reduction to products of two primes

Repeating a word of width $m$ around a ring of width $k$, for $m\mid k$, gives an injection commuting with the update. Every least cycle length at width $m$ therefore occurs at width $k$. Each odd width $m>1$ has a nonzero periodic word. In fact, the update restricts to a permutation on the even-parity words. Its kernel on all words consists of constants, and the all-ones word has odd parity.

If an odd composite width has a single nonzero cycle length, so does each of its divisors greater than one. It therefore suffices to exclude $p^2$ and $pq$ for distinct odd primes $p,q$. The Lean file in `reductions/oeis-a138004.R1.lean` proves this reduction from the cyclic-word definitions. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The two prime-product cases are the remaining hypotheses.

The additional Lean file `WidthDivides.lean` proves that the width divides the common cycle length. For any divisor $d>1$ of a qualifying width $k$, it proves that $d\mid 2^a-1$ implies $k\mid 2^a-1$, and that $d\mid 2^a+1$ forces $k=d$. Both files use the same Ducci map. The embedding by repetition also appears in the Ducci literature. [Flurries of Ducci waves](https://bulletin.ssmr.ro/pdf/66-2/articol_4.pdf)

## Restrictions on the prime divisors

Let $L$ denote the common length. For odd $k$, the roots of $X^k-1$ are distinct in characteristic two. On the field factor of a root $z\ne1$, the update multiplies by $1+z$, up to the choice of orientation of the ring. Each such multiplicative order occurs as a cycle length by taking a word supported in a single field factor. Consequently all these orders equal $L$. At a primitive $k$-th root, the ratio of $1+z$ and $1+z^{-1}$ equals $z$, so $k\mid L$.

For any prime divisor $p$ of $k$, put $d=\operatorname{ord}_p(2)$. The nontrivial $p$-th roots belong to the field with $2^d$ elements. It follows that $k\mid L\mid 2^d-1$. In particular every prime dividing $k$ has the same order $d$ for the base two. If $d=2a$, a primitive $p$-th root $u$ satisfies $u^{2^a}=u^{-1}$, and hence $(1+u)^{2^a-1}=u^{-1}$. This gives $L\mid p(2^a-1)$. Every prime divisor of $k$ is coprime to $2^a-1$, so $k=p$.

There is a second sufficient condition for primality. Suppose two $k$-th roots sum to 1. Then one is $1+z$ for a nonidentity $k$-th root $z$, so $L\mid k$ and $L=k$. Now $1+z$ is a $k$-th root for every nonidentity $k$-th root $z$. The $k$-th roots together with zero form a field since addition of two nonzero elements $a,b$ reduces to $a(1+b/a)$. Translation by 1 permutes its nonzero elements other than 1, so their orders must all be equal. In a cyclic group of composite order, a generator and an element of prime order have different orders. This proves primality under the stated condition, including every width $k=2^r-1>1$.

Moreover, in a composite candidate the common order $d$ is odd and divides $(p-1)/2$ for each $p\mid k$. Thus $k+1\le 2^{(p-1)/2}$. In particular, any sequence of increasingly large counterexamples would have least prime factor tending to infinity. The potential counterexamples have natural density zero. For fixed $B$, only finitely many candidates have a prime factor at most $B$, and the integers avoiding all primes up to $B$ have density $\prod_{p\le B}(1-1/p)$, which tends to zero.

In particular, the Lean lemmas `prime_square_requires_wieferich` and `equal_width_of_even_prime_order` show respectively that a qualifying odd prime square $p^2$ must divide $2^{p-1}-1$, and that a prime divisor $p$ of positive even base-two order must equal the entire width.

## What remains in the odd-order case

For $k=pq$ with $p\ne q$ and common odd order $d$, the two smaller widths can have identical nonzero cycle lengths. The width $916327=479\cdot1913$ is an example. Both prime widths have common length $2^{239}-1$. The certificate for this composite detects an additional order among mixed $pq$-th roots. [A138004 table](https://oeis.org/A138004/b138004.txt) · [Corresponding lengths](https://oeis.org/A138006/b138006.txt)

There is a limitation to using only squaring and inversion. Suppose all nontrivial divisors of $k$ have the same odd base-two order $d$. Frobenius orbits of $z$ and $z^{-1}$ are distinct for nonidentity $k$-th roots. In the field of order $2^d$, write $z=g^b$ for a generator $g$. Choose $a$ such that $a$ and $a-b$ are both coprime to $2^d-1$. This is possible by the Chinese remainder theorem because at each odd prime there are at most two forbidden residues. Assign $Y(z)=g^a$ and $Y(z^{-1})=g^{a-b}$, then extend to the two orbits by squaring. Doing this for each orbit pair gives values all of the same order that satisfy $Y(z^2)=Y(z)^2$ and $Y(z^{-1})=Y(z)/z$. A general argument must use further properties of the actual values $Y(z)=1+z$.

## Reproducing the computations

The scripts below use Python 3 and its standard library. Run each command from this directory with assertions enabled.

| Command | Verified scope |
| --- | --- |
| `python verify_100m.py` | All odd composite widths up to and including 100,000,000. Enumerates the candidate prime products and verifies certificates for each of the 55 survivors of the arithmetic filters. |
| `python verify_degree.py` | All candidate semiprime divisors for odd $d=\operatorname{ord}_k(2)\le127$, regardless of width. All 92 are excluded. In particular, a composite counterexample could have no prime factor at most 257. |
| `python verify_small_prime_divisors.py` | All odd composite widths with a prime divisor at most 101, without any upper bound on the width. |
| `python verify_wieferich.py` | Every odd multiple of $3511^2=12,327,121$. An independent polynomial calculation gives witness gcd degrees 0 and 1755. |

The width verifier `verify_100m.py` independently checks $437866087=10463\cdot41849$ beyond the interval. The base two has order 5231 modulo both primes. Put $M=2^{5231}-1$, $p=10463$, $k=437866087$, $V=(1+X)^{M/k}$ and $E=M/p$. Against $1+X+\cdots+X^{p-1}$, the two gcds for $(1+X)^E+1$ and $(1+V^{k-1841})^E+1$ have degrees 0 and 5231. Thus two orders differ at that width.

For the finite checks, a gcd with $1+X+\cdots+X^{p-1}$ counts precisely the nonidentity $p$-th roots on which the other polynomial vanishes. At test exponent $E$, finding one nonzero eigenvalue whose $E$-th power is 1 and one whose $E$-th power differs from 1 proves the existence of different cycle lengths. This avoids enumerating $2^k$ words. The scripts provide arithmetic certificates outside Lean.
