"""Independently check the candidate sieve, and verify every result line."""
import csv
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0,str(base/"projections"))
from screen import DIGITS, factor_powers, pivot_obstructions

def triples(path):
    with path.open(encoding="ascii",newline="") as f:
        rows=[tuple(int(row[c]) for c in ("p","k","mask")) for row in csv.DictReader(f,delimiter="\t")]
    if len(rows)!=len(set(rows)):
        raise ValueError("Repeated input triple")
    return set(rows)

def verify_sieve():
    candidates=set()
    for high in range(2,11):
        for length in range(2,9):
            for word in combinations_with_replacement(range(1,high),length):
                candidates.update(q for q,_ in factor_powers(high**length-prod(word)) if q>=23)
    ordered=sorted(candidates)
    blocked=pivot_obstructions(ordered)
    expected=set()
    for mask in range(1,1024):
        k=mask.bit_count()
        if not 2<=k<=8:
            continue
        remaining=(1<<len(ordered))-1
        for d in DIGITS:
            if mask & (1<<(d-1)):
                remaining &= blocked[d][k][mask]
        while remaining:
            bit=remaining&-remaining
            expected.add((ordered[bit.bit_length()-1],k,mask))
            remaining^=bit
    if expected!=triples(base/"universal-hard.tsv"):
        raise RuntimeError("Independent pivot screens disagree")
    print("Independent divisibility screens agree on",len(expected),"prime/digit pairs")
    return expected

if __name__=="__main__":
    required=verify_sieve()
    if sys.argv[1:]==["sieve"]:
        sys.exit(0)
    for name in ("universal-log.tsv","universal-mul.tsv"):
        path=base/"combinatorial"/name
        if triples(path)!=required:
            raise RuntimeError(f"Incomplete enumeration: {name}")
        print(name,len(required))
