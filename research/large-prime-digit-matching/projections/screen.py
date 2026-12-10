"""Exact pivot and prime-power quotient screens for the eight-digit matching leaf."""

import csv
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import prod
from pathlib import Path


OUT = Path(__file__).resolve().parent
DIGITS = tuple(range(1, 11))
SIZE = 1 << len(DIGITS)


def prime_sieve(limit):
    is_prime = bytearray(b'\1') * (limit + 1)
    is_prime[:2] = b'\0\0'
    for number in range(2, limit + 1):
        if is_prime[number]:
            yield number
            start = number * number
            if start <= limit:
                is_prime[start::number] = bytes((limit - start) // number + 1)


SMALL_PRIMES = tuple(prime_sieve(10000))


@cache
def factor_powers(n):
    """Return (prime, maximal prime power) for each prime factor of n<=10^8."""
    assert 0 < n <= 10 ** 8
    factors = []
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        if n % p:
            continue
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        factors.append((p, power))
    if n > 1:
        factors.append((n, n))
    return tuple(factors)


def digit_mask(digits):
    mask = 0
    for e in digits:
        mask |= 1 << (e - 1)
    return mask


def label(mask):
    return ','.join(str(e) for e in DIGITS if mask & digit_mask([e]))


def candidates():
    primes = set()
    for length in range(2, 9):
        products = {prod(word) for word in combinations_with_replacement(range(1, 10), length)}
        for value in products:
            primes.update(p for p, _ in factor_powers(10 ** length - value) if p >= 23)
    return tuple(sorted(primes))


def pivot_obstructions(primes):
    """obstructions[e][s][mask]: prime bits admitting a possible pivot cycle."""
    positions = {p: k for k, p in enumerate(primes)}
    all_primes = (1 << len(primes)) - 1

    @cache
    def divisors(delta):
        if delta == 0:
            return all_primes
        return sum(1 << positions[p] for p, _ in factor_powers(delta) if p in positions)

    obstructions = {}
    for e in DIGITS:
        others = [f for f in DIGITS if f != e]
        levels = [[0] * SIZE for _ in range(9)]
        for length in range(2, 9):
            levels[length] = levels[length - 1].copy()
            for word in combinations_with_replacement(others, length):
                levels[length][digit_mask(word)] |= divisors(abs(e ** length - prod(word)))
        for length in range(2, 9):
            row = levels[length]
            for index in range(10):
                bit = 1 << index
                for mask in range(SIZE):
                    if mask & bit:
                        row[mask] |= row[mask ^ bit]
        obstructions[e] = levels
    return obstructions


def quotient_profiles(primes):
    # Group identical pairs (prime q, forbidden digit-pair masks) across all p.
    profiles = defaultdict(int)
    for index, p in enumerate(primes):
        for q, power in factor_powers(p - 1):
            fibers = defaultdict(list)
            for e in DIGITS:
                fibers[pow(e, (p - 1) // power, p)].append(e)
            collisions = tuple(sorted(digit_mask(pair) for fiber in fibers.values()
                                      for pair in combinations(fiber, 2)))
            profiles[q, collisions] |= 1 << index
    return profiles


def screens(primes):
    block = pivot_obstructions(primes)
    profiles = quotient_profiles(primes)
    all_primes = (1 << len(primes)) - 1
    pivot = [0] * SIZE
    quotient = [0] * SIZE
    combined = [0] * SIZE
    pivot[0] = combined[0] = all_primes
    for mask in range(1, SIZE):
        size = mask.bit_count()
        if size > 8:
            continue
        for (q, collisions), supporters in profiles.items():
            if q > size and all(mask & pair != pair for pair in collisions):
                quotient[mask] |= supporters
        combined[mask] = quotient[mask]
        for e in DIGITS:
            bit = 1 << (e - 1)
            if mask & bit:
                allowed = all_primes ^ block[e][size][mask]
                pivot[mask] |= pivot[mask ^ bit] & allowed
                combined[mask] |= combined[mask ^ bit] & allowed
    return pivot, quotient, combined


def write_table(path, header, rows):
    with path.open('w', encoding='ascii', newline='') as output:
        writer = csv.writer(output, delimiter='\t', lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)


def main():
    primes = candidates()
    roots = sorted(digit_mask((1,) + tail) for tail in combinations(DIGITS[1:], 7))
    pivot, quotient, combined = screens(primes)
    for result, prefix in ((pivot, 'pivot_only'), (combined, 'residual')):
        remaining_roots = []
        remaining_children = []
        for index, p in enumerate(primes):
            root_masks = [m for m in roots if not (result[m] >> index & 1)]
            for mask in root_masks:
                a, b = [e for e in DIGITS if not mask & (1 << (e - 1))]
                remaining_roots.append((p, a, b, mask, label(mask)))
            for mask in range(1, SIZE):
                if not (result[mask] >> index & 1) and any(mask & root == mask for root in root_masks):
                    remaining_children.append((p, mask.bit_count(), mask, label(mask)))
        write_table(OUT / (prefix + '_roots.tsv'), ('p', 'omit_1', 'omit_2', 'mask', 'digits'), remaining_roots)
        write_table(OUT / (prefix + '_children.tsv'), ('p', 'size', 'mask', 'digits'), remaining_children)
        print(prefix, 'roots', len(remaining_roots), 'primes', len({r[0] for r in remaining_roots}),
              'largest', max(r[0] for r in remaining_roots), 'subsets including roots', len(remaining_children))
    write_table(OUT / 'candidate_primes.tsv', ('p',), ((p,) for p in primes))
    # Prime i is represented by bit i of each hexadecimal entry, in candidate_primes.tsv order.
    write_table(OUT / 'screens.tsv', ('mask', 'digits', 'pivot_bits', 'quotient_bits', 'combined_bits'),
                ((m, label(m), hex(pivot[m]), hex(quotient[m]), hex(combined[m]))
                 for m in range(SIZE) if m.bit_count() <= 8))
    print('Candidate primes:', len(primes))
    print('Possible roots:', len(primes) * len(roots))
    print('Pivot successes:', sum(pivot[m].bit_count() for m in roots))
    print('Quotient successes:', sum(quotient[m].bit_count() for m in roots))


if __name__ == '__main__':
    main()
