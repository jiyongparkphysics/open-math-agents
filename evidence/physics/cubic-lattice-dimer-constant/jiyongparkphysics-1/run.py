"""Directed integer transfer certificate for the simple cubic dimer entropy."""

import json
import sys
from fractions import Fraction
from math import gcd

import numpy as np


DEN = 128
BITS = 53
UINT_MAX = 2**64 - 1
CLAIM_LO = "0.44971313"
CLAIM_HI = "0.4576"


def section(height, width, periodic):
    """List site weights in (y,z) order and each transverse edge once."""
    sites = []
    for y in range(width):
        side = not periodic and y in (0, width - 1)
        for z in range(height):
            top = z in (0, height - 1)
            monomer = 31 * top + (41 if top else 23) * side
            longitudinal = DEN + 17 * top + 21 * side
            outgoing = []
            if z + 1 < height:
                outgoing.append((1, DEN + 21 * side))
            if y + 1 < width:
                outgoing.append((height, DEN + 17 * top))
            if periodic and y == 0:
                outgoing.append((height * (width - 1), DEN + 17 * top))
            sites.append((monomer, longitudinal, outgoing))
    return sites


def multiply(sites, vector, scratch, temp, upward):
    """Bound one full transfer image by 2**exponent times the returned vector."""
    half = vector.size // 2
    exponent = 0
    for monomer, longitudinal, edges in reversed(sites):
        weight_sum = max(DEN, monomer + longitudinal + sum(w for _, w in edges))
        # All components entering this local step are at most 2**BITS.
        # Also allow addition of the ceiling bias, which never exceeds the raw maximum.
        if 2 * weight_sum * (1 << BITS) > UINT_MAX:
            raise ArithmeticError("local uint64 overflow guard")
        low = vector[:half]
        vacant = scratch[::2]
        np.multiply(low, monomer, out=vacant)
        np.multiply(vector[half:], longitudinal, out=temp)
        np.add(vacant, temp, out=vacant)
        for distance, weight in edges:
            stride = 1 << (distance - 1)
            dst = vacant.reshape(-1, 2, stride)[:, 0, :]
            src = low.reshape(-1, 2, stride)[:, 1, :]
            work = temp[:half // 2].reshape(src.shape)
            np.multiply(src, weight, out=work)
            np.add(dst, work, out=dst)
        np.multiply(low, DEN, out=scratch[1::2])
        peak = int(scratch.max())
        if peak == 0:
            raise ArithmeticError("zero transfer image")
        shift = max(0, peak.bit_length() - BITS)
        if upward and shift:
            np.add(scratch, (1 << shift) - 1, out=scratch)
        np.right_shift(scratch, shift, out=scratch)
        exponent += shift - 7
        vector, scratch = scratch, vector
    return vector, scratch, exponent


def compare(image, exponent, initial, bound, upward):
    """Check 2**exponent * image <= bound * initial or the reverse, exactly."""
    left, right = bound.denominator, bound.numerator
    if exponent >= 0:
        left <<= exponent
    else:
        right <<= -exponent
    common = gcd(left, right)
    left, right = left // common, right // common
    if max(left, right) >= 1 << 30:
        raise ArithmeticError("comparison limb overflow guard")
    if int(initial.min()) == 0:
        raise ArithmeticError("Collatz-Wielandt witness has a zero component")
    # Chunking bounds the memory used by the two exact products.
    block = 1 << 17
    for start in range(0, image.size, block):
        stop = start + block
        def product_limbs(x, factor):
            # The low multiplication fits in 62 bits. The carried high part
            # fits in 53-32+30+1 bits, since all vector entries are <=2**53.
            mask = (1 << 32) - 1
            low = (x & mask) * factor
            high = (x >> 32) * factor + (low >> 32)
            return high, low & mask

        ah, al = product_limbs(image[start:stop], left)
        bh, bl = product_limbs(initial[start:stop], right)
        if upward:
            failed = (ah > bh) | ((ah == bh) & (al > bl))
        else:
            failed = (ah < bh) | ((ah == bh) & (al < bl))
        if np.any(failed):
            return False
    return True


def certify(sites, bound, upward, label):
    size = 1 << len(sites)
    vector = np.full(size, 1 << (BITS - 1), dtype=np.uint64)
    scratch = np.empty_like(vector)
    work = np.empty(size // 2, dtype=np.uint64)
    initial = np.empty_like(vector)
    for iteration in range(1, 36):
        test = iteration >= 11 and iteration % 2 == 1
        if test:
            np.copyto(initial, vector)
        vector, scratch, exponent = multiply(sites, vector, scratch, work, upward)
        if test and compare(vector, exponent, initial, bound, upward):
            print(f"{label}: {bound} certified at step {iteration}", file=sys.stderr, flush=True)
            return
    raise ArithmeticError("radius bound not certified")


def direct_transfer_check(sites):
    # Independently enumerate all tilings of each uncovered subset.
    size = 1 << len(sites)
    v0 = np.array([3 + k*k for k in range(size)], dtype=np.uint64)
    from functools import cache

    @cache
    def layer(mask):
        if not mask:
            return Fraction(1)
        first = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << first)
        monomer, _, edges = sites[first]
        total = Fraction(monomer, DEN) * layer(rest)
        for distance, weight in edges:
            bit = 1 << (first + distance)
            if rest & bit:
                total += Fraction(weight, DEN) * layer(rest ^ bit)
        return total

    exact = []
    for occupied in range(size):
        expected = Fraction()
        for out in range(size):
            if occupied & out:
                continue
            term = layer((size - 1) ^ (occupied | out)) * int(v0[out])
            for k, (_, weight, _) in enumerate(sites):
                if out & (1 << k):
                    term *= Fraction(weight, DEN)
            expected += term
        exact.append(expected)
    for upward in (False, True):
        v = v0.copy()
        v, _, e = multiply(sites, v, np.empty_like(v), np.empty(size // 2, dtype=v.dtype), upward)
        for i, expected in enumerate(exact):
            actual = int(v[i]) * Fraction(2)**e
            if (actual < expected if upward else actual > expected):
                raise ArithmeticError("explicit matching sum disagrees with transfer")


def main():
    direct_transfer_check(section(2, 2, False))
    direct_transfer_check(section(2, 3, True))
    lower, upper, cylinder = Fraction(2334835, 100), Fraction(343913, 100), Fraction(196925)
    certify(section(4, 5, False), lower, False, "open 4x5 lower")
    certify(section(4, 4, False), upper, True, "open 4x4 upper")
    certify(section(2, 12, True), cylinder, True, "cyclic 2x12 upper")
    x = 24 * Fraction(CLAIM_LO)
    term = total = Fraction(1)
    for k in range(1, 101):
        term *= x / k
        total += term
    # Bound the positive Taylor tail by its first term times a geometric sum.
    exp_upper = total + (term * x / 101) / (1 - x / 102)
    if not (0 < x < 102 and exp_upper < (lower / upper)**12 / cylinder):
        raise ArithmeticError("claimed logarithmic lower bound failed")
    print(json.dumps({"interval": [CLAIM_LO, CLAIM_HI]}))


if __name__ == "__main__":
    main()
