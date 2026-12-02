"""Find odd, strictly p-smooth neighbors in the product graph of A269361."""

import argparse
from math import isqrt

from search_paths import neighbors


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(3, limit + 1, 2) if sieve[p]]


def prime_factors(n):
    """Factor an odd positive integer, retaining repeated factors."""
    factors = []
    divisor = 3
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors.append(divisor)
            n //= divisor
        divisor += 2
    if n > 1:
        factors.append(n)
    return factors


def witness(p, limit):
    y = p if p % 4 == 1 else 3*p
    for m in neighbors(y, 1, limit):
        if m < p or all(q < p for q in prime_factors(m)):
            return m
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-bound", type=int, default=1_000_000)
    parser.add_argument("--multiplier-bound", type=int, default=3_000_000)
    options = parser.parse_args()
    if options.prime_bound < 3 or options.multiplier_bound < 1:
        parser.error("bounds must include at least p=3 and multiplier 1")
    primes = primes_through(options.prime_bound)
    exceptions = []
    missing = []
    largest = (0, 0)
    for p in primes:
        m = witness(p, options.multiplier_bound)
        if m is None:
            missing.append(p)
            continue
        y = p if p % 4 == 1 else 3*p
        assert m % 4 == 1 and "11" not in format(y*m, "b")
        if m >= p:
            factors = prime_factors(m)
            assert max(factors) < p
            exceptions.append((p, m, factors))
        largest = max(largest, (m, p))
    print(f"Odd primes tested: {len(primes)} through {options.prime_bound}")
    print(f"Missing witnesses through multiplier {options.multiplier_bound}: {missing}")
    print(f"Largest least witness: {largest[0]} for p={largest[1]}")
    print("All least witnesses at least as large as p:")
    for p, m, factors in exceptions:
        print(f"  p={p}, m={m}, factors={factors}")


if __name__ == "__main__":
    main()
