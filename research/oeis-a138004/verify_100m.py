"""Finite certificate for the prime-only implication in OEIS A138004 through 10^8.

For odd k the map is multiplication by 1+X in F2[X]/(X^k+1). This
squarefree quotient splits into fields, one per irreducible factor. On
each factor other than X+1, multiplication by 1+z is invertible; a vector
supported there has exactly its multiplicative order as period. Distinct
such orders exhibit two nonzero cycle lengths. If they all equal L, then
k divides L: for a primitive k-th root z, both 1+z and 1+z^(-1) are
L-th roots, so their quotient z is also an L-th root.

For any prime p|k put d=ord_p(2). At a nontrivial p-th root the order
divides 2^d-1. Thus k | L | 2^d-1, and ord_k(2)=ord_p(2) for every p|k.
If d=2a, take a primitive p-th root u. One has u^(2^a)=u^(-1), hence
(1+u)^(2^a-1)=1/u. So L | p*(2^a-1). No prime divisor of k divides
2^a-1: the order of 2 modulo each is 2a. Therefore k=p.

Repeating a tuple of length m|k injects its cycles, preserving lengths.
Every odd composite k has a semiprime divisor; it suffices to rule these
out. For pq (including p=q) keep only those passing the odd-order tests.
All other conditions and primality tests in the enumeration below are exact.

To exclude a surviving semiprime let Q=2^d-1, test exponent E=Q/r.
Find nonzero eigenvalues with and without E-th power 1. For width p,
their roots z range over the zeros of C_p=1+X+...+X^(p-1), i.e. every
nontrivial p-th root. With a polynomial expression Y for an eigenvalue,
deg gcd(C_p, Y^E+1) counts passing roots; deg gcd(C_p,Y) counts zeros,
the rest correspond to failing nonzero eigenvalues. The two comparisons
use Y=1+z (possibly at both p and q), or Y=1+((1+z)^(Q/(pq)))^j.
The last expression is a width-pq eigenvalue, because (1+z)^Q=1.
Calculations take place modulo X^p+1 or X^q+1 before taking the gcd.

Python 3 standard library only. Run directly without -O.
"""

from functools import cache
from math import isqrt


def prime_factors(n):
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            yield divisor
            while n % divisor == 0:
                n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        yield n


def is_prime(n):
    return n >= 2 and next(prime_factors(n)) == n


@cache
def order_of_two(prime):
    order = prime - 1
    for q in prime_factors(order):
        while order % q == 0 and pow(2, order // q, prime) == 1:
            order //= q
    return order


def candidates(bound):
    for p in range(3, isqrt(bound) + 1, 2):
        if not is_prime(p):
            continue
        d = order_of_two(p)
        if d % 2 == 0:
            continue
        if pow(2, d, p * p) == 1:
            yield p, p, d
        # Odd primes q of odd order d satisfy q = 1 mod 2d, as does p.
        for q in range(p + 2 * d, bound // p + 1, 2 * d):
            if pow(2, d, q) == 1 and is_prime(q) and order_of_two(q) == d:
                yield p, q, d


def gcd_degree(a, b):
    while b:
        if a.bit_length() < b.bit_length():
            a, b = b, a
        else:
            a ^= b << (a.bit_length() - b.bit_length())
    return a.bit_length() - 1


def binomial_power(exponent, width):
    # Frobenius gives (1+X)^(2^i)=1+X^(2^i).
    mask = (1 << width) - 1
    value, shift = 1, 1
    while exponent:
        if exponent & 1:
            value ^= ((value << shift) & mask) | (value >> (width - shift))
        shift = (2 * shift) % width
        exponent >>= 1
    return value


def square_byte(x):
    return sum(((x >> i) & 1) << (2 * i) for i in range(8))


SQUARED = tuple(square_byte(b).to_bytes(2, "big") for b in range(256))


def cyclic_power(base, exponent, width):
    mask = (1 << width) - 1
    nbytes = (width + 7) // 8
    products = [0] * 256
    for b in range(1, 256):
        products[b] = (products[b >> 1] << 1) ^ (base if b & 1 else 0)
    acc = 1
    for bit in bin(exponent)[2:]:
        squared = int.from_bytes(b"".join(SQUARED[b] for b in acc.to_bytes(nbytes, "big")), "big")
        acc = (squared & mask) ^ (squared >> width)
        if bit == "1":
            product = 0
            for b in acc.to_bytes(nbytes, "big"):
                product = (product << 8) ^ products[b]
            acc = (product & mask) ^ (product >> width)
    return acc


# Width k, divisor r of Q, and lift exponent j. Zero means compare base
# eigenvalues from the p-th and q-th roots.
WITNESSES = """
2047 23 5
220729 7 0
256999 233 0
486737 233 35
514447 359 287
916327 479 137
1082401 31 0
1145257 7 0
2205967 127 175
2304167 233 0
2748023 479 847
2811271 23 0
2976487 863 381
3567481 31 0
4188889 431 53
4469471 31 0
4835209 127 0
5016191 647 783
6140161 7 0
7820201 31 0
8388607 47 33
8727391 31 35
9588151 7 1
10425511 31 0
10610063 2351 33
10974881 479 169
12327121 7 7
14709241 7 0
15139199 2383 127
20417311 7 0
21303343 7 0
22849481 31 0
23828017 7 0
27271151 503 723
27808463 4567 989
30576151 7 1
30881551 7 0
34856167 7 1
35576599 7 0
41662297 7 0
45100177 7 0
54449431 7 0
58449847 127 39
60566431 7 0
63167743 233 55
63318169 7 1
69176647 7 0
69228967 7 0
70149631 7 0
77812153 2447 6417
78939089 3391 9
80687881 7 5
84487457 479 1
94316401 7 1
99115297 127 0
"""


def verify(p, q, d, r, j):
    k = p * q
    group = (1 << d) - 1
    assert group % k == 0 and group % r == 0
    exponent = group // r
    phi = (1 << p) - 1
    passing = gcd_degree(phi, binomial_power(exponent, p) ^ 1)
    failing = p - 1 - passing  # No zero eigenvalue in this family.
    if j:
        v = binomial_power(group // k, p)
        y = 1 ^ cyclic_power(v, j, p)
        zeros = gcd_degree(phi, y)
        more_passing = gcd_degree(phi, cyclic_power(y, exponent, p) ^ 1)
        more_failing = p - 1 - zeros - more_passing
    else:
        more_passing = gcd_degree((1 << q) - 1, binomial_power(exponent, q) ^ 1)
        more_failing = q - 1 - more_passing
    assert passing + more_passing > 0 and failing + more_failing > 0, k


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so certificate assertions are checked.")
    witnesses = {k: (r, j) for k, r, j in
                 (map(int, line.split()) for line in WITNESSES.strip().splitlines())}
    checked = set()
    for p, q, d in candidates(100_000_000):
        k = p * q
        verify(p, q, d, *witnesses[k])
        checked.add(k)
    assert checked == set(witnesses) and len(checked) == 55
    print("Verified 55 semiprime certificates; all odd composite widths through 100000000 excluded.")
    p, q, d = 10463, 41849, 5231
    assert is_prime(p) and is_prime(q) and order_of_two(p) == order_of_two(q) == d
    assert p * q == 437866087
    verify(p, q, d, p, p * q - 1841)
    print("Verified additional mixed-root witness at width 437866087.")


if __name__ == "__main__":
    main()
