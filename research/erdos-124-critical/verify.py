"""Independent integer check of the finite data in Erdős 124, bases 3, 5, 6, 21."""
from fractions import Fraction
from hashlib import sha256

BASES = (3, 5, 6, 21)
COUNTS = (10, 6, 5, 2)
CUTOFF = 52_567
MODULUS = 2 * 3**12

def subset_sums(terms):
    sums = [0]
    for term in terms:
        sums += [s + term for s in sums]
    return sums

def verify():
    assert sum(Fraction(1, d - 1) for d in BASES) == 1
    terms = [d**e for d, count in zip(BASES, COUNTS) for e in range(2, 2 + count)]
    total = sum(terms)
    assert len(set(terms)) == len(terms) == 23 and total == 429_048
    left, right = subset_sums(terms[:11]), subset_sums(terms[11:])
    seen = bytearray(total + 1)
    for x in left:
        for y in right:
            seen[x + y] = 1
    nxt = [d**(2 + c) for d, c in zip(BASES, COUNTS)]
    assert CUTOFF - 1 < min(nxt)
    assert seen[CUTOFF - 1] == 0
    assert all(seen[CUTOFF:total - CUTOFF + 1])
    holes = seen[:CUTOFF].count(0)
    print(f"Seed: {len(left) * len(right):,} subsets; total {total:,}")
    print(f"Coverage [{CUTOFF:,}, {total-CUTOFF:,}]; largest gap {CUTOFF-1:,}")
    print(f"Missing positive integers: {holes:,}")
    print(f"Seed membership bytes SHA-256: {sha256(seen).hexdigest()}")
    smallest_margin = total
    for _ in range(19):
        weight = min(nxt)
        margin = total - 2*CUTOFF + 1 - weight
        assert margin >= 0
        smallest_margin = min(smallest_margin, margin)
        total += weight
        i = nxt.index(weight)
        nxt[i] *= BASES[i]
    assert total == 1_024_296_880
    assert 20*total + 800 == sum(c*w for c,w in zip((10,5,4,1), nxt))
    assert nxt[0] % MODULUS == 3**12 and nxt[2] % MODULUS == 0
    print(f"19 extensions; minimum overlap margin {smallest_margin:,}")
    print(f"Tail starts at total {total:,}; next powers {nxt}")
    print(f"Guaranteed extra length {3**12 // 5:,}; required {2*CUTOFF+40-1:,}")

if __name__ == "__main__":
    verify()
