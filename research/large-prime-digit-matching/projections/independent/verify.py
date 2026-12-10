"""Offline verification for the distinct-coefficient digit matching theorem."""
import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, prod
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digit_masks():
    for k in range(3, 9):
        for digits in combinations(range(1, 11), k):
            yield sum(1 << (d-1) for d in digits), digits


@cache
def permutation_sum(digits, h):
    # Split the literal Leibniz sum at the first row. The remaining rows are
    # multiplied directly for each permutation; no subset recurrence is used.
    n = len(digits)
    powers = [{d: d ** (j*h) for d in digits} for j in range(1, n)]
    return sum(prod(col[d] for col, d in zip(powers, order))
               for order in permutations(digits, n-1))


def ryser(digits, h, p=0):
    # Inclusion-exclusion on columns, with Gray-code updates of their row sums.
    n = len(digits)
    columns = [[pow(d, j*h, p) if p else d**(j*h) for d in digits] for j in range(n)]
    sums = [0]*n
    previous = total = 0
    for i in range(1, 1 << n):
        s = i ^ (i >> 1)
        bit = s ^ previous
        col = columns[bit.bit_length()-1]
        direction = 1 if s & bit else -1
        for row, x in enumerate(col):
            sums[row] += direction*x
        term = prod(sums)
        total += -term if (n-s.bit_count()) % 2 else term
        previous = s
    return total % p if p else total


def factorization(value, factors, allowed):
    check(all(isinstance(x, list) and len(x)==2 for x in factors), 'Malformed factors')
    pairs = [(int(p), e) for p,e in factors]
    check(all(isinstance(e,int) and 1 <= e <= value.bit_length() for p,e in pairs),
          'Invalid exponent')
    check([p for p,e in pairs] == sorted({p for p,e in pairs}), 'Unsorted or duplicate factors')
    check(all(p in allowed for p,e in pairs), 'Prime factor missing a primality proof')
    check(prod(p**e for p,e in pairs) == value, f'Factorization mismatch for {value}')
    return [p for p,e in pairs]


def prime_proofs(nodes):
    proved = {2}
    previous = 2
    for p_text, a, factors in nodes:
        p = int(p_text)
        check(p > previous and 1 < a < p, 'Invalid Pratt node or order')
        qs = factorization(p-1, factors, proved)
        check(pow(a,p-1,p)==1, f'Fermat order check failed at {p}')
        check(all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in qs), f'Short order at {p}')
        proved.add(p)
        previous = p
    return proved


def exceptional_triple(digits, p):
    check(len(digits)==3, 'Exceptional direct matching is restricted to triples')
    units = [h for h in range(1, p-1) if gcd(h,p-1)==1]
    for h in units:
        check(ryser(digits,h,p) == permutation_sum(digits,h) % p == 0,
              f'Triple admits a nonzero twisted permanent: {(digits,p,h)}')
    choices = tuple(permutations(digits))
    all_rows = distinct_rows = 0
    for b,c in product(range(1,p), repeat=2):
        check(any(len({u,b*v%p,c*w%p})==3 for u,v,w in choices),
              f'No matching for {digits} and normalized rows {(1,b,c)} at {p}')
        all_rows += 1
        distinct_rows += len({1,b,c})==3
    return len(units), all_rows, distinct_rows


def verify(path):
    bundle = json.loads(path.read_bytes())
    check(bundle['version']==1, 'Unknown certificate version')
    proved = prime_proofs(bundle['pratt'])
    cases = bundle['sets']
    families = list(digit_masks())
    check(len(cases)==len(families)==957, 'Wrong digit-family count')
    result = Counter()
    exceptions = []
    for row, (mask,digits) in zip(cases, families):
        check(row['mask']==mask, 'Missing or reordered digit family')
        value = permutation_sum(digits,1)
        check(value==ryser(digits,1)==int(row['permanent']), f'Untwisted permanent {mask}')
        factors = factorization(value,row['factors'],proved)
        witnesses = [(int(p),h) for p,h in row['twists']]
        check([p for p,h in witnesses]==[p for p in factors if p>=23],
              'Each eligible exceptional prime must occur exactly once')
        for p,h in witnesses:
            result[h] += 1
            if h==0:
                exceptions.append((digits,p,*exceptional_triple(digits,p)))
            else:
                check(isinstance(h,int) and 1<=h<p-1 and gcd(h,p-1)==1,'Invalid twist')
                remainder = ryser(digits,h,p)
                check(remainder==permutation_sum(digits,h)%p!=0, f'Zero/incorrect twist {(p,mask,h)}')
    check(result=={0:2,3:817,5:535,7:164,11:20,13:1}, 'Unexpected twist totals')
    check(exceptions==[((3,7,8),73,24,5184,4970),((5,7,8),89,40,7744,7482)],
          'Unexpected residual triples')
    print('Digit sets:',len(families),' | certified primes including 2:',len(proved))
    print('Exceptional prime/digit pairs:',sum(result.values()),' | twists:',sorted(result.items()))
    print('Direct triples (digits,p,unit powers,all normalized rows,distinct normalized rows):')
    for item in exceptions:
        print(item)
    print('PASS')


if __name__=='__main__':
    verify(Path(__file__).with_name('certificate.json'))
