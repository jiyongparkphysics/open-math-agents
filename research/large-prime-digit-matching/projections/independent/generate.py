"""Build proof data. The TSV supplies hints, and verify.py checks every assertion independently."""
import csv
import json
from collections import Counter, defaultdict
from functools import cache
from itertools import count
from math import gcd
from pathlib import Path

from verify import digit_masks, permutation_sum


def probable_prime(n):
    small = (2,3,5,7,11,13,17,19,23,29,31,37)
    if n in small:
        return True
    if n < 2 or any(n%q==0 for q in small):
        return False
    u = n-1
    while u%2==0:
        u//=2
    for a in small:
        x=pow(a,u,n)
        if x in (1,n-1):
            continue
        v=u
        while v < (n-1)//2 and x!=n-1:
            x=x*x%n
            v*=2
        if x != n-1:
            return False
    return True


@cache
def factors(n):
    if n==1:
        return []
    if probable_prime(n):
        return [n]
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0:
            return [q]+factors(n//q)
    for c in count(1):
        x=y=2
        divisor=1
        while divisor==1:
            x=(x*x+c)%n
            y=(y*y+c)%n
            y=(y*y+c)%n
            divisor=gcd(x-y,n)
        if divisor!=n:
            return factors(divisor)+factors(n//divisor)


def encode(powers):
    return [[str(q),e] for q,e in sorted(powers.items())]


def main():
    root=Path(__file__).resolve().parent
    twists=defaultdict(dict)
    with (root.parent/'distinct-twists.tsv').open() as stream:
        for row in csv.DictReader(stream,delimiter='\t'):
            p,m,h=map(int,(row['p'],row['mask'],row['h']))
            twists[m][p]=h
    cases=[]
    primes=set()
    for mask,digits in digit_masks():
        n=permutation_sum(digits,1)
        remainder=n
        powers=Counter()
        for q in [2,3,5,7,11,13,17,19,*sorted(twists[mask])]:
            while remainder%q==0:
                powers[q]+=1
                remainder//=q
        if remainder!=1:
            raise ValueError(f'Missing factor for digit mask {mask}')
        primes.update(powers)
        cases.append(dict(mask=mask,permanent=str(n),factors=encode(powers),
                          twists=[[str(p),h] for p,h in sorted(twists[mask].items())]))
    nodes={}

    def prove(p):
        if p==2 or p in nodes:
            return
        powers=Counter(factors(p-1))
        for q in powers:
            prove(q)
        a=next(a for a in range(2,p) if pow(a,p-1,p)==1 and
               all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in powers))
        nodes[p]=[str(p),a,encode(powers)]

    for p in sorted(primes):
        prove(p)
    doc={'version':1,'pratt':[nodes[p] for p in sorted(nodes)],'sets':cases}
    (root/'certificate.json').write_bytes((json.dumps(doc,separators=(',',':'))+'\n').encode())
    print('Wrote',len(cases),'digit sets and',len(nodes),'Pratt nodes.')


if __name__=='__main__':
    main()
