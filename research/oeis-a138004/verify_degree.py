"""Check A138004 for odd widths k with ord_k(2) <= 127, regardless of k.

See verify_small_prime_divisors.py for the necessary condition that every
prime divisor of a composite counterexample must have the same odd order d
and k divides 2^d-1. Uniformity descends to every divisor. For each odd d
the factorization of M=2^d-1 therefore leaves only finitely many semiprimes
pq. If pq=M then translation permutes the nonzero nonidentity field elements,
which have different multiplicative orders since M is composite.

Otherwise, the program finds z1,z2 in GF(2^d) with zi^k=1, zi!=1 for which
one but not both of (1+zi)^(M/r) equals 1. Splitting x^k-1 into fields,
these two orders occur as nonzero cycle lengths. All arithmetic is exact.
All integer factors used in the sieve are individually certified by Lucas's
primality criterion. Irreducible binary polynomials are certified by Rabin's
test. Run without -O. Pass --discover to search for both witnesses; the
default uses cached powers of a primitive k-th root where available.
"""

from functools import cache
from itertools import combinations, count
from math import gcd
import argparse


def probable_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    u = n - 1
    s = (u & -u).bit_length() - 1
    u >>= s
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if base % n == 0:
            continue
        x = pow(base, u, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


@cache
def factor(n):
    if n == 1:
        return ()
    if probable_prime(n):
        return (n,)  # Independently proved prime before use.
    if n % 2 == 0:
        return (2,) + factor(n // 2)
    for c in count(1):
        x = y = 2
        g = 1
        while g == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = gcd(x - y, n)
        if g != n:
            return tuple(sorted(factor(g) + factor(n // g)))


@cache
def prove_prime(n):
    if n == 2:
        return
    assert n > 2 and n % 2
    factors = factor(n - 1)
    product = 1
    for q in factors:
        product *= q
        prove_prime(q)
    assert product == n - 1
    for q in set(factors):
        assert any(pow(a, n - 1, n) == 1 and
                   gcd(pow(a, (n - 1) // q, n) - 1, n) == 1
                   for a in range(2, min(n, 10000))), (n, q)


def poly_mod(a, modulus):
    degree = modulus.bit_length() - 1
    while a.bit_length() > degree:
        a ^= modulus << (a.bit_length() - degree - 1)
    return a


def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a


SQUARE_BYTE = tuple(sum(((b >> i) & 1) << (2 * i) for i in range(8))
                    for b in range(256))


class Field:
    def __init__(self, degree):
        self.degree = degree
        self.mask = (1 << degree) - 1
        for tail in range(3, 1 << degree, 2):
            self.modulus = (1 << degree) | tail
            self.tail = tail
            x = 2
            checkpoints = {degree // q for q in factor(degree)}
            for i in range(1, degree + 1):
                x = self.square(x)
                if i in checkpoints and poly_gcd(self.modulus, x ^ 2) != 1:
                    break
            else:
                if x == 2:
                    return
        raise ValueError("No irreducible polynomial found")

    def reduce(self, x):
        # For the small, sparse tails selected here, high part times tail
        # takes only a few bit shifts regardless of the field degree.
        while x >> self.degree:
            high, x = x >> self.degree, x & self.mask
            tail = self.tail
            while tail:
                low = tail & -tail
                x ^= high << (low.bit_length() - 1)
                tail ^= low
        return x

    def square(self, a):
        output = 0
        for b in a.to_bytes((a.bit_length() + 7) // 8, "big"):
            output = (output << 16) | SQUARE_BYTE[b]
        return self.reduce(output)

    def multiply(self, a, b):
        output = 0
        while b:
            low = b & -b
            output ^= a << (low.bit_length() - 1)
            b ^= low
        return self.reduce(output)

    def power(self, a, exponent):
        value = 1
        for bit in bin(exponent)[2:]:
            value = self.square(value)
            if bit == "1":
                value = self.multiply(value, a)
        return value


# Each value is (a,b) giving opposite outcomes for powers of the
# deterministically chosen primitive root of order k.
WITNESSES = {
    486737: (1083, 1),
    2304167: (1685, 1),
    4188889: (2863, 1),
    31184907679: (2315, 1),
    59862819377: (4885, 1),
    441650591: (13021, 1),
    129728784761: (4723, 1),
    1416003655831: (21779, 1),
    11091312221959: (488505, 1),
    48639942238007: (437439, 1),
    10334355636337793: (326259, 1),
    21514198099633918969: (1375, 1),
    542853811961: (7995, 1),
    224958284260258499201: (5951, 1),
    78939089: (8385, 1),
    223782263: (8537, 1),
    1536251047: (31231, 1),
    6336317479: (985, 1),
    43498417751: (5417, 1),
    3617580288556089937: (4275, 1),
    24834459315038990753: (1753, 1),
    1993423291715412685783: (1861, 1),
}


def check(limit, discover):
    if not __debug__:
        raise RuntimeError("Run without -O so that the certificate assertions are checked.")
    pairs = 0
    for d in range(3, limit + 1, 2):
        for q in factor(d):
            prove_prime(q)
        m = (1 << d) - 1
        factors = factor(m)
        product = 1
        for p in factors:
            prove_prime(p)
            product *= p
        assert product == m
        primes = [p for p in factors if all(pow(2, d // q, p) != 1 for q in set(factor(d)))]
        semiprimes = sorted({p * q for p, q in combinations(primes, 2)})
        pairs += len(semiprimes)
        if not semiprimes:
            continue
        field = Field(d)
        generator = next(a for a in range(2, m + 1)
                         if all(field.power(a, m // p) != 1 for p in set(factors)))
        for k in semiprimes:
            if k == m:
                print(f"{d=} {k=}: composite Mersenne", flush=True)
                continue
            root = field.power(generator, m // k)
            r = min(factors)
            exponent = m // r
            results = {}
            exponents = WITNESSES[k] if k in WITNESSES and not discover else range(1, k, 2)
            for j in exponents:
                z = field.power(root, j)
                assert z != 1
                passes = field.power(z ^ 1, exponent) == 1
                results.setdefault(passes, j)
                if len(results) == 2:
                    break
            assert len(results) == 2, (d, k, r)
            print(f"{d=} {k=} {r=} witnesses=({results[True]}, {results[False]})", flush=True)
    print(f"Excluded all {pairs} candidate semiprimes at odd degrees <= {limit}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--limit", type=int, default=127)
    parser.add_argument("--discover", action="store_true")
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("limit must be at least 3")
    check(args.limit, args.discover)
