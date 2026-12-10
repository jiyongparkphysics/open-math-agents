"""Directly enumerate every row support containing 1 in six small independent cases."""
from collections import Counter
from csv import DictReader
from itertools import combinations
from math import comb
from pathlib import Path


def brute(p, mask):
    digits = [i + 1 for i in range(10) if mask & (1 << i)]
    k = len(digits)
    sets = {r: {r * e % p for e in digits} for r in range(1, p)}
    blocked = profiles = 0
    for h in range(1, k + 1):
        for others in combinations(range(2, p), h - 1):
            rows = (1,) + others
            count = Counter(v for r in rows for v in sets[r])
            if min(count.values()) < 2:
                continue
            component = {1}
            while True:
                joined = component | {b for a in component for b in rows if sets[a] & sets[b]}
                if component == joined:
                    break
                component = joined
            if len(component) == h:
                blocked += 1
                profiles += comb(k - 1, h - 1)
    return blocked, profiles


if __name__ == "__main__":
    results = {(int(z["p"]), int(z["mask"])): (int(z["blocked"]), int(z["profiles"]))
               for z in DictReader(Path("universal-mul.tsv").open(), delimiter="\t")}
    for key in [(23, 15), (23, 302), (23, 303), (29, 31), (29, 377), (31, 47)]:
        actual = brute(*key)
        if results[key] != actual:
            raise ValueError((key, results[key], actual))
        print(key, actual)
