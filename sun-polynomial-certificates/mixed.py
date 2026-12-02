"""Check the one-step obstruction controlling all g_(2^t p^a), a >= 1."""
from check import coefficients, nmod_poly, prime


def obstruction(m,p):
    if not prime(p) or p==2:
        raise ValueError("p must be an odd prime")
    q=p*p
    poly=nmod_poly(coefficients(m),q)
    if int(poly.leading_coefficient()) % p == 0 or poly.degree()!=m:
        return None
    monic=poly*pow(int(poly.leading_coefficient()),-1,q)
    xp=nmod_poly([0,1],q).pow_mod(p,monic)
    value=poly.compose_mod(xp,monic)
    cs=[int(c) for c in value.coeffs()]
    assert all(c%p==0 for c in cs)
    quotient=nmod_poly([c//p for c in cs],p)
    return quotient, quotient.gcd(nmod_poly(coefficients(m),p))


if __name__=="__main__":
    for m in (2,4,8,16,32):
        for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67):
            data=obstruction(m,p)
            if data and data[1].is_one():
                print(m,p,[int(x) for x in data[0].coeffs()])
                break
    for p in (5,7,13,31,67):
        print("m=2",p,obstruction(2,p))
    for m,p,period,start in ((3,7,2,1),(12,11,2,1),(15,47,2,1),
                             (30,79,2,1),(35,11,16,1),(105,43,32,26)):
        odd=m//(m & -m)
        modulus=1<<odd.bit_length()
        data=obstruction(m,p)
        assert data and data[1].is_one()
        assert odd*pow(p,start,modulus)%modulus==1 and pow(p,period,modulus)==1
        print(f"All g_({m} * {p}^({period}j+{start})), j >= 0: certified.")
