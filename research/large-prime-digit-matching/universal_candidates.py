"""List all possible fully blocked digit sets of size at most eight, for every prime >=23.

For each pivot e, a directed cycle of length j>=2 implies p | e^j - product(f),
where each f is a nonpivot digit and j<=|S|. Taking e=max S makes the difference
strictly positive. The other pivots then give additional necessary divisibilities.
"""
from functools import cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import csv

root = Path(__file__).resolve().parent
prime_flags = bytearray([1]) * 10001
prime_flags[:2] = bytes(2)
for i in range(2, isqrt(len(prime_flags)) + 1):
    if prime_flags[i]:
        prime_flags[i*i::i] = bytes(len(prime_flags[i*i::i]))
trial = tuple(i for i in range(2, 10001) if prime_flags[i])

@cache
def prime_factors(n):
    assert 1 <= n < 10 ** 8
    result = set()
    for q in trial:
        if q*q > n:
            break
        if n % q == 0:
            if q >= 23:
                result.add(q)
            while n % q == 0:
                n //= q
    if n >= 23:
        result.add(n)
    return frozenset(result)

@cache
def products(digits, length):
    if length == 0:
        return frozenset([1])
    return frozenset(d*x for d in digits for x in products(digits,length-1))

def candidate_pivots(s, e):
    others = tuple(d for d in s if d != e)
    factors = set()
    for k in range(2,len(s)+1):
        power = e**k
        values = products(others,k)
        if power in values:
            return None
        for x in values:
            factors.update(prime_factors(abs(power-x)))
    return factors

def main():
    rows=[]
    for k in range(2,9):
        for s in combinations(range(1,11),k):
            allowed = candidate_pivots(s,s[-1])
            for e in s[:-1]:
                if not allowed:
                    break
                bound = candidate_pivots(s,e)
                if bound is not None:
                    allowed.intersection_update(bound)
            mask=sum(1<<(e-1) for e in s)
            rows.extend((p,k,mask) for p in allowed)
    rows.sort()
    with (root/"universal-hard.tsv").open("w",encoding="ascii", newline="") as out:
        writer=csv.writer(out,delimiter="\t",lineterminator="\n")
        writer.writerow(("p","k","mask"))
        writer.writerows(rows)
    print("hard pairs:",len(rows),"primes:",len({p for p,_,_ in rows}),"maximum prime:",rows[-1][0])

if __name__=="__main__":
    main()
