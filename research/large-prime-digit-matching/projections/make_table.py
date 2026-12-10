"""Generate the finite Lean certificate table with one witness per eligible prime."""
from pathlib import Path
from screen import factor_powers, prime_sieve

here = Path(__file__).resolve().parent
certificates = []
for p in prime_sieve(6841):
    if p < 23:
        continue
    witnesses = []
    for q, order in factor_powers(p-1):
        h = (p-1)//order
        if q <= 8 or len({pow(d,h,p) for d in range(1,11)}) != 10:
            continue
        e = 0
        while order > 1:
            e += 1
            order //= q
        witnesses.append((h,q,e))
    if witnesses:
        h,q,e = min(witnesses)
        certificates.append((p,q,e,h))

assert len(certificates) == len({p for p,*_ in certificates}) == 533
nl = '\n'
lines = ['import DigitArithmetic', '', 'namespace MatchingPeeling.DecimalTable',
         'set_option maxRecDepth 32768', 'set_option maxHeartbeats 3000000', '']
names = []
for start in range(0,len(certificates),24):
    i = start//24
    chunk = certificates[start:start+24]
    name = f'block{i}'
    names.append(name)
    terms = [f'⟨{p},{q},{e},{h}⟩' for p,q,e,h in chunk]
    lines.extend([f'private def {name} : List DigitCertificate :=',
                  '  [' + (','+nl+'   ').join(', '.join(terms[j:j+4]) for j in range(0,len(terms),4)) + ']',
                  f'private theorem {name}_ok : {name}.all (fun w => decide w.Valid) = true := by decide +kernel',''])
lines.extend(['def table : List DigitCertificate :=', '  ' + ' ++ '.join(names),
              'def primes : List ℕ := table.map DigitCertificate.p',
              'theorem table_ok : table.all (fun w => decide w.Valid) = true := by',
              '  simp only [table,List.all_append,' + ','.join(name+'_ok' for name in names) + ',Bool.and_self]',
              'theorem prime_count : primes.length = 533 := by decide +kernel',
              'theorem distinct_primes : primes.Nodup := by',
              '  have chain : primes.IsChain (· < ·) := by decide +kernel',
              '  exact (List.isChain_iff_pairwise.mp chain).imp (fun h => Nat.ne_of_lt h)','',
              'end MatchingPeeling.DecimalTable'])
(here.parent/'lean/DecimalRows.lean').write_text(nl.join(lines)+nl,encoding='utf-8')
lines = ['import DecimalRows','import DigitCertificate','','namespace MatchingPeeling.DecimalTable',
              'theorem matching {p : ℕ} (hp : p ∈ primes) {R : Type*} (I : Finset R) (J : Finset ℕ)',
              '    (size : I.card = J.card) (small : J.card ≤ 8) (digits : J ⊆ Finset.Icc 1 10)',
              '    (a : R → ZMod p) (ha : ∀ i ∈ I, IsUnit (a i)) :',
              '    ∃ f : I → J, Function.Injective f ∧ Function.Injective',
              '      (fun i => a i.val * ((f i).val : ZMod p)) := by',
              '  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp',
              '  exact w.matching (of_decide_eq_true (List.all_eq_true.mp table_ok w hw)) I J size small digits a ha',
              '', 'end MatchingPeeling.DecimalTable']
(here.parent/'lean/DecimalTable.lean').write_text(nl.join(lines)+nl,encoding='utf-8')
print('Wrote',len(certificates),'distinct prime certificates.')
