"""Exact gcd certificate excluding every odd multiple of 3511^2 in A138004.

All arithmetic is over F2. Set p=3511, k=p^2, d=ord_p(2), Q=2^d-1,
E=Q/7, C=(X^p+1)/(X+1) and V=(1+X)^(Q/k). The degrees printed below
certify that some nonzero Ducci eigenvalues at width k have order dividing E
and others do not. For a zero u of C, the eigenvalue 1+u never passes the
E-th power test, whereas the eigenvalue 1+V(u)^7 passes at some zeros of C.
Because V(u)^k=1, the latter are also width-k eigenvalues. Repeating a
binary k-tuple embeds these distinct cycle lengths into each multiple of k.
"""


def polynomial_gcd(a, b):
    while b:
        if a.bit_length() < b.bit_length():
            a, b = b, a
        else:
            a ^= b << (a.bit_length() - b.bit_length())
    return a


def square_byte(x):
    return sum(((x >> i) & 1) << (2 * i) for i in range(8))


SQUARE_TABLE = tuple(square_byte(x).to_bytes(2, "big") for x in range(256))


def cyclic_power(base, exponent, width):
    # Work modulo X^width+1, which contains C as a factor.
    mask = (1 << width) - 1
    products = [0] * 256
    for byte in range(1, 256):
        products[byte] = (products[byte >> 1] << 1) ^ (base if byte & 1 else 0)
    nbytes = (width + 7) // 8
    acc = 1
    for bit in bin(exponent)[2:]:
        expanded = b"".join(SQUARE_TABLE[b] for b in acc.to_bytes(nbytes, "big"))
        squared = int.from_bytes(expanded, "big")
        acc = (squared & mask) ^ (squared >> width)
        if bit == "1":
            product = 0
            for byte in acc.to_bytes(nbytes, "big"):
                product = (product << 8) ^ products[byte]
            acc = (product & mask) ^ (product >> width)
    return acc


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so certificate assertions are checked.")
    p = 3511
    k = p * p
    d = 1755
    assert all(p % i for i in range(2, 60))
    assert pow(2, d, p) == 1
    assert all(pow(2, d // q, p) != 1 for q in (3, 5, 13))
    group = (1 << d) - 1
    assert group % k == 0 and group % 7 == 0
    exponent = group // 7
    c = (1 << p) - 1
    v = cyclic_power(3, group // k, p)
    assert polynomial_gcd(c, cyclic_power(v, k, p) ^ 1) == c
    first = polynomial_gcd(c, cyclic_power(3, exponent, p) ^ 1)
    translated = 1 ^ cyclic_power(v, 7, p)
    second = polynomial_gcd(c, cyclic_power(translated, exponent, p) ^ 1)
    degrees = first.bit_length() - 1, second.bit_length() - 1
    assert degrees == (0, 1755)
    print(f"width {k}, gcd degrees {degrees}")


if __name__ == "__main__":
    main()
