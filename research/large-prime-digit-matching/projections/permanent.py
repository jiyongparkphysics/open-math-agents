"""Test coprime powers of the digit Vandermonde permanent on fully blocked pairs."""
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path
import csv


def permanent(p, digits, power):
    k = len(digits)
    powers = [[pow(d,j*power,p) for j in range(k)] for d in digits]
    table = [0]*(1<<k)
    table[0] = 1
    for mask in range(1,1<<k):
        j = mask.bit_count()-1
        table[mask] = sum(table[mask^(1<<i)] * powers[i][j]
                          for i in range(k) if mask>>i&1) % p
    return table[-1]


def least_witness(p,mask):
    digits = [d for d in range(1,11) if mask>>(d-1)&1]
    return next((h for h in range(1,p-1) if gcd(h,p-1)==1 and permanent(p,digits,h)),None)


if __name__ == '__main__':
    here = Path(__file__).resolve().parent.parent
    hard = [(int(r['p']),int(r['mask'])) for r in
            csv.DictReader((here/'combinatorial/universal-mul.tsv').open(),delimiter='\t')
            if int(r['blocked'])]
    assert len(hard)==518
    refused = []
    tally = Counter()
    for p,m in hard:
        h = least_witness(p,m)
        tally[h] += 1
        if h is None:
            refused.append((p,m))
    print('First nonzero twist:',tally)
    print('Exceptions by k:',sorted(Counter(m.bit_count() for p,m in refused).items()))
    print('Exceptions by p:',sorted(Counter(p for p,m in refused).items()))
    print('First fifteen exceptions:',refused[:15])
