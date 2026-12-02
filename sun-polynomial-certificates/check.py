"""Degree-sieve certificates for Sun's binomial polynomials over Q.

Requires python-flint 0.9.0. Discovery uses factorization; the verifier uses
independent Frobenius gcds and never calls a factorization routine.
"""

import argparse
import json
import sys
from math import comb, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
if (HERE / "vendor").is_dir():
    sys.path.insert(0, str(HERE / "vendor"))

from flint import nmod_poly


def prime(value):
    return value >= 2 and all(value % p for p in range(2, isqrt(value) + 1))


def prime_power(value):
    for p in range(2, isqrt(value) + 1):
        if value % p == 0:
            while value % p == 0:
                value //= p
            return value == 1
    return value >= 2


def coefficients(n):
    # Consecutive a_k ratios over Z, a_0=1.
    result = [1]
    for k in range(n):
        numerator = result[-1] * (n-k)**2 * 2 * (2*k+1)
        quotient, remainder = divmod(numerator, (k+1)**3)
        assert not remainder
        result.append(quotient)
    return result


def possible_degrees(degrees, n):
    choices = 1
    for d in degrees:
        choices |= choices << d
    return choices & ((1 << (n//2 + 1))-2)


def discover(n):
    coeff = coefficients(n)
    initial = (1 << (n//2 + 1))-2
    choices = initial
    tests = []
    p = 41 if n == 14 else 2*n+1
    while choices:
        if not prime(p):
            p += 1
            continue
        f = nmod_poly(coeff, p)
        if f.degree() == n and f.gcd(f.derivative()).is_one():
            degrees = [g.degree() for g, exponent in f.factor()[1] if exponent == 1]
            assert sum(degrees) == n
            allowed = possible_degrees(degrees, n)
            if choices & allowed != choices:
                tests.append((p, allowed))
                choices &= allowed
        p += 1
        if p > 100000 + 100*n:
            raise RuntimeError(f"Could not certify n={n}")
    i = 0
    while i < len(tests):
        without = initial
        for j, (_, mask) in enumerate(tests):
            if j != i:
                without &= mask
        if not without:
            del tests[i]
        else:
            i += 1
    return [p for p, _ in tests]


def frobenius_degrees(f, p):
    """Recover the degrees of all irreducible factors of the squarefree input."""
    assert f.degree() > 0 and f.gcd(f.derivative()).is_one()
    remaining = f/f.leading_coefficient()
    x = nmod_poly([0,1], p)
    h = x
    degrees = []
    d = 1
    while remaining.degree() >= 2*d:
        h = h.pow_mod(p, remaining)
        block = remaining.gcd(h-x)
        size, extra = divmod(block.degree(), d)
        assert not extra
        if size:
            degrees.extend([d]*size)
            remaining, residue = divmod(remaining, block)
            assert residue.is_zero()
            if remaining.degree() > 0:
                h %= remaining
        d += 1
    if remaining.degree() > 0:
        degrees.append(remaining.degree())
    assert sum(degrees) == f.degree()
    return degrees


def verify_row(n, primes):
    # Reconstruct from the original binomial definition, independent of the
    # recurrence used in discovery. Reduce mod p only after exact construction.
    c = [comb(n,k)**2*comb(2*k,k) for k in range(n+1)]
    possible = set(range(1, n//2+1))
    for p in primes:
        assert type(p) is int and prime(p)
        f = nmod_poly(c, p)
        assert f.degree() == n
        ds = frobenius_degrees(f, p)
        sums = {0}
        for d in ds:
            sums |= {b+d for b in sums if b+d <= n//2}
        possible.intersection_update(sums)
    assert not possible, (n, sorted(possible))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action",choices=["discover","verify"])
    parser.add_argument("limit",type=int)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("--use",type=Path,help="reuse previously discovered prime lists")
    args = parser.parse_args()
    assert __debug__, "Do not run with Python assertions disabled"
    required = [n for n in range(2,args.limit+1) if not prime_power(n)]
    if args.action == "discover":
        prior = json.loads(args.use.read_text(encoding="utf-8")) if args.use else {}
        rows = {str(n):prior[str(n)] if str(n) in prior else discover(n) for n in required}
        args.certificate.write_text(json.dumps(rows, indent=1)+"\n",encoding="utf-8")
    else:
        rows = json.loads(args.certificate.read_text(encoding="utf-8"))
        assert sorted(map(int,rows)) == required
        for n in required:
            verify_row(n, rows[str(n)])
    print(f"{args.action}: {len(required)} degrees from 2 through {args.limit}; "
          f"{sum(map(len, rows.values()))} good-prime witnesses, "
          f"max prime {max(p for row in rows.values() for p in row)}.")


if __name__ == "__main__":
    main()
