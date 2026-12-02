"""Certify all doubled prime degrees through a requested prime bound."""
from math import isqrt
from sys import argv
from mixed_stdlib import certificate


if __name__ == "__main__":
    assert __debug__
    limit=int(argv[1]) if len(argv)>1 else 100_000_000
    sieve=bytearray([1])*(limit+1)
    sieve[:2]=bytes(2)
    for i in range(2,isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes(1+(limit-i*i)//i)
    checked=0
    exceptions=[]
    for p in range(7,limit+1,2):
        if not sieve[p]:
            continue
        checked+=1
        mersenne=(p & (p+1))==0
        wieferich=pow(6,p-1,p*p)==1
        if mersenne or wieferich:
            correction,gcd=certificate(2,p)
            assert gcd==[1],(p,correction,gcd)
            exceptions.append((p,mersenne,wieferich,correction))
    print("Odd primes from 7 through",limit,":",checked)
    print("Each exceptional test below has polynomial gcd 1.")
    for row in exceptions:
        print(*row)
