"""Count exactly which finite candidates the cyclic character theorem covers."""
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path
from screen import factor_powers


def projected(p, mask, allow_prime_powers=True):
    digits = [d for d in range(1, 11) if mask & (1 << (d-1))]
    for q, power in factor_powers(p-1):
        if len(digits) >= q:
            continue
        h = (p-1) // (power if allow_prime_powers else q)
        if len({pow(x,h,p) for x in digits}) == len(digits):
            return True
    return False


def main():
    here = Path(__file__).resolve().parent
    cases = [(int(r['p']), int(r['mask'])) for r in
             csv.DictReader((here.parent/'universal-hard.tsv').open(), delimiter='\t')]
    roots = [sum(1 << (d-1) for d in (1,*tail)) for tail in combinations(range(2,11),7)]
    primes = [int(r['p']) for r in csv.DictReader((here/'candidate_primes.tsv').open(),delimiter='\t')]
    assert len(cases) == 31051 and len(primes)*len(roots) == 60120
    eligible = [(p,m) for p in primes for m in roots]
    for label, pairs in [('eight_digit_roots', eligible), ('all_pivots_blocked', cases)]:
        total = Counter(p for p,m in pairs)
        for prime_power in [False,True]:
            good = Counter(p for p,m in pairs if projected(p,m,prime_power))
            fully = sorted(p for p,v in good.items() if v==total[p])
            remaining = [p for p in total if p not in fully]
            print(label,'prime_power' if prime_power else 'prime',sum(good.values()),'/',len(pairs),
                  'all sets for',len(fully),'primes','largest residual',max(remaining))
            if label == 'all_pivots_blocked' and prime_power:
                print('p=6841',good[6841],'/',total[6841])
                print('first ten completely covered',fully[:10])


if __name__ == '__main__':
    main()
