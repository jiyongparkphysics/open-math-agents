"""Standard-library verification of a Rabin certificate for g_14 modulo 41."""
from math import comb

P = 41


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def remainder(a,b):
    a = trim(a.copy())
    inv = pow(b[-1],-1,P)
    while a and len(a) >= len(b):
        scale, shift = a[-1]*inv%P, len(a)-len(b)
        for i,c in enumerate(b):
            a[i+shift]=(a[i+shift]-scale*c)%P
        trim(a)
    return a


def product(a,b,f):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            v[i+j]=(v[i+j]+c*d)%P
    return remainder(v,f)


def frobenius(a,f):
    v=[1]
    power=P
    while power:
        if power&1:
            v=product(v,a,f)
        a=product(a,a,f)
        power//=2
    return v


if __name__=="__main__":
    assert __debug__
    f=[comb(14,k)**2*comb(2*k,k)%P for k in range(15)]
    assert f[-1]==27
    x=[0,1]
    h=x
    for i in range(1,15):
        h=frobenius(h,f)
        if i in (2,7):
            a,b=f,h.copy()
            b[1]=(b[1]-1)%P
            while b:
                a,b=b,remainder(a,b)
            assert len(a)==1
            print("degree of gcd at",i,"is zero")
    assert h==x
    print("x^(41^14) = x mod g_14; irreducibility confirmed.")
