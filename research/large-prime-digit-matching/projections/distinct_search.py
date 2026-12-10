"""Find all prime moduli obstructing the untwisted or twisted digit permanents."""
from collections import Counter
import csv
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import os
import subprocess
from permanent import permanent,least_witness


@cache
def value(mask,h):
    digits=[d for d in range(1,11) if mask>>(d-1)&1]
    n=len(digits)
    v=[[d**(j*h) for j in range(n)] for d in digits]
    table=[0]*(1<<n)
    table[0]=1
    for s in range(1,1<<n):
        j=s.bit_count()-1
        table[s]=sum(table[s^(1<<i)]*v[i][j] for i in range(n) if s>>i&1)
    return table[-1]


def witness(p,mask):
    for h in (1,3,5,7,11,13,17,19,23,29,31):
        if gcd(h,p-1)==1 and value(mask,h)%p:
            return h
    digits=[d for d in range(1,11) if mask>>(d-1)&1]
    return next((h for h in range(2,min(p-1,1000)) if gcd(h,p-1)==1 and permanent(p,digits,h)),0)


def main():
    here=Path(__file__).resolve().parent.parent
    known={(int(r['p']),int(r['mask'])) for r in csv.DictReader(
        (here/'universal-hard.tsv').open(),delimiter='\t')}
    failures=[]
    certificates=[]
    tally=Counter()
    digit_sets=[D for k in range(3,9) for D in combinations(range(1,11),k)]
    all_values={D:value(sum(1<<(d-1) for d in D),1) for D in digit_sets}
    command=['wsl.exe','--exec','factor'] if os.name=='nt' else ['factor']
    raw=''.join(str(v)+'\n' for v in all_values.values()).encode('ascii')
    out=subprocess.run(command,input=raw,capture_output=True,check=True)
    by_value={}
    for line in out.stdout.decode('ascii').splitlines():
        number,rest=line.split(':')
        factors=Counter(map(int,rest.split()))
        assert int(number)==__import__('math').prod(p**e for p,e in factors.items())
        by_value[int(number)]=factors
    for k in range(3,9):
        for digits in combinations(range(1,11),k):
            mask=sum(1<<(d-1) for d in digits)
            f=value(mask,1)
            factors=by_value[f]
            assert f==__import__('math').prod(int(p)**int(exp) for p,exp in factors.items())
            for pp in sorted(factors):
                p=int(pp)
                if p<23: continue
                h=witness(p,mask)
                tally[h]+=1
                if not h:
                    failures.append((p,k,mask,tuple(digits),(p,mask) in known))
                certificates.append((p,mask,h))
    print('ALL DIGIT SETS: exceptional prime/mask pairs at h=1',len(certificates),flush=True)
    print('twists',sorted(tally.items()),flush=True)
    print('uncertified',len(failures),'pivot-blocked',sum(f[-1] for f in failures),flush=True)
    print('group by size',sorted(Counter(row[1] for row in failures).items()),flush=True)
    print('pivot-blocked exceptions',[f[:3] for f in failures if f[-1]][:70],flush=True)
    print('largest unresolved prime',max((f[0] for f in failures),default=0))
    with (here/'projections/distinct-twists.tsv').open('w',newline='') as stream:
        w=csv.writer(stream,delimiter='\t',lineterminator='\n')
        w.writerow(['p','mask','h']);w.writerows(certificates)


if __name__=='__main__':
    main()
