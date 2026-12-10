"""Generate sparse hitting-set trees on positive rationals and check specializations."""
from fractions import Fraction
from itertools import combinations
from math import prod, gcd
from pathlib import Path
import ast, re, collections

ROOT=Path(__file__).resolve().parents[1]

def candidates():
    out={}
    for line in (ROOT/'universal-hard.tsv').read_text().splitlines()[1:]:
        p,k,m=map(int,line.split())
        if p>3000:
            s=tuple(i for i in range(1,11) if m>>(i-1)&1)
            out.setdefault(s,set()).add(p)
    return out

def coarse():
    txt=(ROOT/'lean'/'ArithmeticNumbers.lean').read_text(encoding='utf8')
    def data(x):return [ast.literal_eval(a) for a in re.findall(r'def '+x+r'\d+ : [^\n]*? := ([^\n]+)',txt)]
    B=list(zip(map(set,data('ds')),map(set,data('ps')),({q for q,_ in f if q>3000} for f in data('fs'))))
    out={}
    for k in range(3,9):
        for s in combinations(range(1,11),k):
            S=set(s); P=set.intersection(*(q for U,T,q in B if T<=S<=U))
            if P:out[s]=P
    return out

def build(s, mod=0, required=None):
    k=len(s); use=required or s
    ratios={(e,f):(e*pow(f,-1,mod)%mod if mod else Fraction(e,f)) for e in use for f in s if e!=f}
    def nbrs(r,e):return frozenset((r*v)%mod if mod else r*v for (d,f),v in ratios.items() if d==e)
    def search(rows):
        opt={}
        for r in sorted(rows):
            for d in use:
                nxt=nbrs(r,d)
                if not nxt&rows:opt[r,d]=nxt
        if not opt:raise RuntimeError((s,rows))
        remaining=dict(opt); picked=[]
        while remaining:
            i=min(remaining,key=lambda a:sum(not v.isdisjoint(remaining[a]) for v in remaining.values()))
            picked.append(i); remaining={a:v for a,v in remaining.items() if v.isdisjoint(opt[i])}
            if len(rows)+len(picked)>k:return ('c',tuple(sorted(rows)),tuple(picked),tuple(opt[i] for i in picked))
        i=picked[0]
        return ('b',i,[(x,search(rows|{x})) for x in sorted(opt[i])])
    return search(frozenset([1 if mod else Fraction(1)]))

def specialize(tree, qs):
    Q=prod(qs); bad=set(); leaves=0; nodes=0; maxdiff=0
    def walk(t):
        nonlocal leaves,nodes,maxdiff
        nodes+=1
        if t[0]=='b':
            for _,u in t[2]:walk(u)
            return
        leaves+=1
        bundles=[(r,) for r in t[1]]+list(t[3])
        for i,g in enumerate(bundles):
            for h in bundles[:i]:
                for x in g:
                    for y in h:
                        d=abs(x.numerator*y.denominator-x.denominator*y.numerator)
                        assert d
                        maxdiff=max(maxdiff,d)
                        g0=gcd(d,Q)
                        if g0>1:bad.update(p for p in qs if not g0%p)
    walk(tree);return bad,nodes,leaves,maxdiff

def main():
    for what,allsets in [('exact',candidates()),('coarse',coarse())]:
        bads=[]; n=0; maximum=0
        for s,qs in allsets.items():
            bad,nodes,_,md=specialize(build(s),qs)
            n+=nodes; maximum=max(maximum,md)
            bads.extend((s,q) for q in bad)
        print(what,'sets',len(allsets),'nodes',n,'pairs',sum(map(len,allsets.values())),
              'failed pairs',len(bads),'largest cross difference',maximum,'failures',bads[:8],flush=True)

if __name__=='__main__': main()
