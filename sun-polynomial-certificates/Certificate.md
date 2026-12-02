# Verifying Sun's polynomial at individual degrees

For every integer $2\le n\le1000$ that is not a prime power, the primes in [the certificate](through1000.json) provide an exact finite test of irreducibility over $\mathbb Q$. There are 806 target degrees and 2,128 good-prime witnesses. The largest prime used is 2,063.

Fix $n$ and its integer polynomial $g_n$. Its constant coefficient is 1. Gauss's lemma implies that a rational factorization has primitive integer factors up to constant scalars. At every listed prime $p$ the leading coefficient of $g_n$ remains nonzero, so reduction preserves the degree of every factor. A factor of degree $d$ must therefore occur as a subset sum of the finite-field irreducible factor degrees, with multiplicities. The verifier computes these subset sums and checks that their intersection at degrees $1,\ldots,\lfloor n/2\rfloor$ is empty.

The discovery pass generates integer coefficients by the consecutive ratio $a_{k+1}/a_k=2(n-k)^2(2k+1)/(k+1)^3$ and factors the reduced polynomial. The verification pass reconstructs each coefficient from the original binomial formula. It computes the irreducible factor degrees through Frobenius gcds using a separate algorithm. All witnesses are squarefree. At step $j$, the gcd of the remaining polynomial with $X^{p^j}-X$ collects exactly its degree-$j$ factors, since every smaller degree has already been processed. Once the remaining polynomial has degree less than $2j$, it can have at most one remaining irreducible factor.

With Python 3 and python-flint 0.9.0, use:

    python check.py verify 1000 through1000.json

To regenerate witnesses, use:

    python check.py discover 1000 regenerated.json
    python check.py verify 1000 regenerated.json

For $n=14$, the single prime 41 suffices. The leading coefficient reduces to 27. Since $14=2\cdot7$, Rabin's test requires $X^{41^{14}}\equiv X\bmod g_{14}$ and unit gcds of $g_{14}$ with $X^{41^7}-X$ and $X^{41^2}-X$. The [standalone checker](degree14.py) verifies all three statements using standard Python and polynomial long division.
