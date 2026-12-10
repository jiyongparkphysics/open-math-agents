"""Cross-check the exact moduli admitting a fully blocked square."""
import csv
from collections import Counter
from pathlib import Path
from direct import projected

here = Path(__file__).resolve().parent.parent


def support_pairs(path):
    pairs = {}
    for row in csv.DictReader(path.open(), delimiter='\t'):
        key = (int(row['p']), int(row['mask']))
        assert key not in pairs and int(row['k']) == key[1].bit_count()
        pairs[key] = int(row['blocked']) > 0
    return pairs


direct = support_pairs(here/'combinatorial/universal-mul.tsv')
log = support_pairs(here/'combinatorial/universal-log.tsv')
assert direct == log and len(direct) == 31051
hits = [key for key in direct if direct[key]]
counts = Counter(p for p,_ in hits)
assert (len(hits),len(counts),max(counts)) == (518,13,211)
assert [m for p,m in hits if p==211] == [302]
assert {d for d in range(1,11) if 302>>(d-1)&1} == {2,3,4,6,9}
print('Fully blocked digit sets by prime:', sorted(counts.items()))
remaining = [(p,m) for p,m in hits if not projected(p,m)]
assert len(remaining) == 305
print('After the prime-power criterion:', sorted(Counter(p for p,_ in remaining).items()))
