"""Independent standard-library check of the mixed tower certificates."""
from math import comb, isqrt


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def reduce_poly(a, f, modulus):
    a = trim([v % modulus for v in a])
    inv = pow(f[-1], -1, modulus)
    while len(a) >= len(f):
        shift = len(a)-len(f)
        scale = a[-1]*inv % modulus
        for i, coeff in enumerate(f):
            a[i+shift] = (a[i+shift]-scale*coeff) % modulus
        trim(a)
    return a


def mul_mod(a,b,f,modulus):
    if not a or not b:
        return []
    result = [0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            result[i+j] += v*w
    return reduce_poly(result,f,modulus)


def certificate(m,p):
    assert p>=3 and p%2 and all(p%i for i in range(2,isqrt(p)+1))
    q = p*p
    f = [comb(m,k)**2*comb(2*k,k)%q for k in range(m+1)]
    assert f[-1]%p
    xp, base, exponent = [1], [0,1], p
    while exponent:
        if exponent & 1:
            xp = mul_mod(xp,base,f,q)
        base = mul_mod(base,base,f,q)
        exponent //= 2
    val = []
    for c in reversed(f):
        val = mul_mod(val,xp,f,q)
        if not val:
            val.append(0)
        val[0] = (val[0]+c)%q
        trim(val)
    assert all(x%p == 0 for x in val)
    correction = [x//p for x in val]
    a,b = [c%p for c in f], correction
    while b:
        a,b=b,reduce_poly(a,b,p)
    return correction, [(x*pow(a[-1],-1,p))%p for x in a]


if __name__ == "__main__":
    assert __debug__
    powers_two = [(2,5),(2,7),(2,13),(2,31),(4,11),(8,7),(16,7),(32,5)]
    for m,p in powers_two:
        cp,g=certificate(m,p)
        assert g==[1] and m&(m-1)==0
        print(m,p,cp)
    cases=[(3,7,2,1),(12,11,2,1),(15,47,2,1),(30,79,2,1),
           (35,11,16,1),(105,43,32,26)]
    for m,p,period,start in cases:
        odd=m//(m & -m)
        two=1<<odd.bit_length()
        assert certificate(m,p)[1]==[1]
        assert odd*pow(p,start,two)%two==1 and pow(p,period,two)==1
        print(m,p,"all exponents",period,"j +",start)
    assert certificate(2,67)[1]==[25,1]
