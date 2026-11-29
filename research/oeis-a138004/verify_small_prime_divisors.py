"""Exclude every odd composite Ducci width with a prime factor at most 101.

Let k be odd and suppose every nonzero periodic cycle has the same length L.
Multiplication by 1+x on F2[x]/(x^k-1) splits into fields. On each nontrivial
factor, every nonzero vector has period equal to the order of 1+z for its
corresponding root z. Thus every nonidentity k-th root gives order L. This
property passes to divisors greater than one. The ratio of 1+z to 1+1/z is z,
so k divides L upon taking z primitive. If p divides k and d=ord_p(2), the
p-th roots belong to F_(2^d), so L divides 2^d-1. Consequently ord_k(2)=d
and every prime divisor q of k also satisfies ord_q(2)=d.

If d=2a is even, a primitive p-th root u satisfies u^(2^a)=1/u. Hence
(1+u)^(2^a-1)=1/u, so k divides L divides p*(2^a-1). All primes dividing
k have order 2a and are coprime to 2^a-1. This forces k=p.

It remains to check odd d. The integer factorizations below prove that p^2
never divides 2^d-1 for the primes p<=101 in question. The only possible
distinct prime pairs with this p and the same order are listed by the script.
When pq=2^d-1 is composite, the nonidentity pq-th roots are every nonzero
field element except 1. Translation by 1 permutes that set. Among them a
generator and an element of order p have different orders.

For the other pairs, q itself already has different orders: the degree of
gcd(1+x+...+x^(q-1), (1+x)^((2^d-1)/p)-1) over F2 lies strictly between 0
and q-1. Some 1+z have order dividing the exponent and others do not. Each
non-uniform divisor excludes the entire width, of arbitrary size.
"""

from math import isqrt


def factor(n):
    factors = {}
    divisor = 2
    while divisor <= isqrt(n):
        while n % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            n //= divisor
        divisor += 1 if divisor == 2 else 2
    if n > 1:
        factors[n] = 1
    return factors


def order_two_mod_prime(p):
    order = p - 1
    for q in factor(order):
        while order % q == 0 and pow(2, order // q, p) == 1:
            order //= q
    return order


def gcd_degree(width, exponent):
    mask = (1 << width) - 1
    value, shift = 1, 1
    while exponent:
        if exponent & 1:
            value ^= ((value << shift) & mask) | (value >> (width - shift))
        shift = 2 * shift % width
        exponent >>= 1
    a, b = mask, value ^ 1
    while b:
        while a and a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a.bit_length() - 1


def check():
    if not __debug__:
        raise RuntimeError("Run without -O so that the certificate assertions are checked.")
    checked_pairs = set()
    for p in range(3, 102, 2):
        if factor(p) != {p: 1}:
            continue
        d = order_two_mod_prime(p)
        if d % 2 == 0:
            continue
        field_order = (1 << d) - 1
        factors = factor(field_order)
        assert factors[p] == 1, (p, "square not excluded")
        partners = [q for q in factors if q != p and order_two_mod_prime(q) == d]
        print(f"p={p}, d={d}, factorization={factors}, partners={partners}")
        for q in partners:
            pair = tuple(sorted((p, q)))
            if pair in checked_pairs:
                continue
            if p * q == field_order:
                print(f"  {pair}: composite Mersenne width")
            else:
                degree = gcd_degree(q, field_order // p)
                assert 0 < degree < q - 1, (p, q, degree)
                print(f"  {pair}: width {q}, gcd degree {degree}")
            checked_pairs.add(pair)
    print("All odd composite widths having a prime factor <=101 excluded.")


if __name__ == "__main__":
    check()
