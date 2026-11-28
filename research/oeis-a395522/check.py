"""Independent finite checks for the proof of OEIS A395522. Python 3.9+."""
from collections import Counter
from math import gcd, isqrt


def fibonacci_period(modulus):
    """Compute one full Pisano period by the first return of the pair."""
    a, b = 0, 1 % modulus
    first = a, b
    result = []
    while True:
        result.append(a)
        a, b = b, (a + b) % modulus
        if (a, b) == first:
            return result


def divisors(n):
    return sorted({d for i in range(1, isqrt(n)+1) if n % i == 0
                   for d in (i, n//i)})


def components(values, d):
    """Transitive closure of all output pairs at input distance d."""
    parent = dict.fromkeys(values)
    for x in parent:
        parent[x] = x

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in zip(values, values[d:] + values[:d]):
        a, b = root(x), root(y)
        if a != b:
            parent[max(a, b)] = min(a, b)
    return {x: root(x) for x in parent}


def predicted_class(x, d):
    r, q = x % 24, d//gcd(24,d)
    z = x % q
    if d % 24 == 0 or r == 0:
        return r, z
    return 1, min(z, (-z) % q)


def certify_relations(e):
    n = 24 * 5**e
    f = fibonacci_period(n)
    assert len(f) == n
    values = list(range(n))
    for _ in range(4):
        values = [f[x] for x in values]
    assert {x % 24 for x in values} == {0, 1, 5, 13, 17}
    assert len(set(values)) == 5 * 5**e
    next_values = [f[x] for x in values]
    for d in divisors(n):
        if d % 12:
            continue
        groups = components(values, d)
        assert groups == components(next_values, d)
        # Check both inclusions against the formula in the proof.
        predicted = {predicted_class(x, d) for x in groups}
        pairs = {(predicted_class(x, d), label) for x, label in groups.items()}
        assert len(predicted) == len(pairs) == len(set(groups.values()))
    print(f'e={e}: all {n} inputs and all {2*(e+1)} candidate divisors checked')


def check_column(k):
    # Build the actual tower without a formula for its Pisano periods.
    tables = []
    n = k
    while True:
        f = fibonacci_period(n)
        if len(f) == n:
            break
        tables.append(f)
        n = len(f)
    coloring = list(range(n))
    for layer in reversed(tables):
        coloring = [layer[x] for x in coloring]
    for _ in range(4):
        coloring = [coloring[x] for x in f]
    first = coloring
    candidates = divisors(n)
    periods = Counter()
    while True:
        t = next(d for d in candidates if
                 all(x == y for x, y in zip(coloring, coloring[d:]+coloring[:d])))
        periods[t] += 1
        coloring = [coloring[x] for x in f]
        if coloring == first:
            break
    assert len(periods) == 1
    if k > 1:
        assert t % 12 == 0
    print(f'k={k}: all {periods[t]} recurrent phases have least period {t}')


if __name__ == '__main__':
    for e in range(5):
        certify_relations(e)
    for k in (1, 2, 5, 7, 11, 25, 125, 3001):
        check_column(k)
