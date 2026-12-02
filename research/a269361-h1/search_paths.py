"""Bounded searches and independent witness checks for A269361.R1.H1."""

import argparse


def neighbors(y, lower, upper):
    """Yield all odd neighbors in [lower,upper] when y is 1 modulo 4."""
    z = lower + (1 - lower) % 4
    while z <= upper:
        product = y * z
        collision = product & (product >> 1)
        if not collision:
            yield z
            z += 4
            continue
        width = collision.bit_length() + 1
        # The highest adjacent pair stays set up to the next block boundary.
        boundary = ((product >> width) + 1) << width
        z = (boundary + y - 1) // y
        z += (1 - z) % 4


def is_minimum(y):
    # Removing powers of two from z only shifts the product. With odd y = 1
    # modulo 4, an odd legal z cannot be 3 modulo 4 (the product ends in 11).
    return next(neighbors(y, 1, y - 1), None) is None


def find_bridge(y, limit):
    """One intermediate vertex above y, then one below y."""
    for middle in neighbors(y, y + 1, limit):
        endpoint = next(neighbors(middle, 1, y - 1), None)
        if endpoint is not None:
            path = (endpoint, middle, y)
            assert endpoint > 0 and endpoint < y and endpoint % 4 == 1
            assert all('11' not in f'{a*b:b}' for a,b in zip(path,path[1:]))
            return path
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100000)
    parser.add_argument("--bridge-factor", type=int, default=20)
    parser.add_argument("--direct-through", type=int, default=25000,
                        help="recheck reported local minima through this bound by scanning every z")
    args = parser.parse_args()
    minima = [y for y in range(4097, args.limit + 1, 4) if is_minimum(y)]
    print(f"local minima above 4096 through {args.limit}: {minima}")
    bridge_count = 0
    for y in minima:
        if y <= args.direct_through:
            assert all('11' in f'{y*z:b}' for z in range(1, y))
        path = find_bridge(y, args.bridge_factor * y)
        bridge_count += path is not None
        print(y, path, [a*b for a,b in zip(path,path[1:])] if path else None)
    print(f"two-edge witnesses: {bridge_count}/{len(minima)}")


if __name__ == '__main__':
    main()
