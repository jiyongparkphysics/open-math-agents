"""Find one rational certificate that remains sound at every prime in each batch."""
from collections import Counter
from math import prod
from pathlib import Path
import argparse, json
from rational import ROOT, candidates, coarse

def make(s, primes, maxnodes=2400, start=None):
    Q=prod(primes); k=len(s); count=0; max_groups=0
    inv={f:pow(f,-1,Q) for f in s}
    choices={d:[d*inv[f]%Q for f in s if f!=d] for d in s}
    def search(rows):
        nonlocal count,max_groups
        count+=1
        if count>maxnodes or len(rows)>k:raise ValueError
        old=[{r%p for r in rows} for p in primes]
        opt={}
        values={}
        for ri,r in enumerate(rows):
            for d in s:
                ns=tuple(r*z%Q for z in choices[d]); key=ri*16+d
                sig=[{x%p for x in ns} for p in primes]
                if all(a.isdisjoint(b) for a,b in zip(sig,old)):
                    opt[key]=sig;values[key]=ns
        if not opt:raise ValueError
        keys=list(opt); adj={i:{i} for i in keys}
        for z,i in enumerate(keys):
            for j in keys[:z]:
                if any(not a.isdisjoint(b) for a,b in zip(opt[i],opt[j])):
                    adj[i].add(j);adj[j].add(i)
        remaining=set(keys); selected=[]
        while remaining:
            i=min(remaining,key=lambda a:(len(remaining&adj[a]),a))
            selected.append(i);remaining-=adj[i]
            if len(rows)+len(selected)>k:
                max_groups=max(max_groups,len(rows)+len(selected))
                return ['c',selected]
        i=selected[0]
        return ['b',i,[search((x,)+rows) for x in values[i]]]
    init=(1,) if start is None else tuple(a*pow(b,-1,Q)%Q for a,b in start)
    return search(init),count

def partitions(s,ps):
    try:
        tree,n=make(s,ps)
        return [(prod(ps),tree,n)]
    except ValueError:
        if len(ps)==1:raise
        k=len(ps)//2
        return partitions(s,ps[:k])+partitions(s,ps[k:])

def term(t):
    if t[0]=='c':return '.c ['+','.join(map(str,t[1]))+']'
    return '.b '+str(t[1])+' ['+','.join(map(term,t[2]))+']'

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--family',choices=['exact','coarse'],default='exact')
    args=parser.parse_args()
    data=candidates() if args.family=='exact' else coarse()
    result=[]
    for s,ps in sorted(data.items()):
        certs=partitions(s,sorted(ps));result.append([list(s),sorted(ps),certs])
    path=ROOT/'sparse'/('rational-'+args.family+'.json')
    path.write_text(json.dumps(result,separators=(',',':')),encoding='utf8')
    print(args.family,'masks',len(result),'pairs',sum(len(ps) for s,ps,c in result),'certificates',sum(len(c) for s,ps,c in result),'nodes',sum(n for _,_,c in result for q,t,n in c),'largest tree',max(n for _,_,c in result for q,t,n in c),'bytes',path.stat().st_size)
    for label,row in [('single',result[0]),('multi',max(result,key=lambda r:len(r[1])))]:
        ds,ps,cs=row; Q,t,n=cs[0]
        header='import RationalTree\nopen RationalSparse\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
        txt=header+f'def tree : Tree := {term(t)}\nset_option trace.profiler true in\nexample : check {Q} {len(ds)} {ds} 9 [(1,1)] tree = true := by decide +kernel\n'
        (ROOT/'lean'/('RatBench'+args.family+label+'.lean')).write_text(txt,encoding='utf8')

if __name__=='__main__':main()
