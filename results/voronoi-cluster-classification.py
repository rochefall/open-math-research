#!/usr/bin/env python3
"""Verify the classification of sublattice tilings by 4D Voronoi clusters.

The input is the sixteen Voronoi graph representatives in The Chromatic
Number of 4-Dimensional Lattices by Vallentin, Weißbach, and Zimmermann.
See Tables 2.1 through 2.4 at https://arxiv.org/html/2407.03513v2.
A representative lists one vector from every opposite pair of relevant vectors.

For a cluster of m Voronoi cells, only sublattices of index m can tile.
The script visits every column Hermite normal form of that index. It counts
the forms for which the cluster centers have distinct remainder vectors.
It uses only the Python standard library and exact integer arithmetic.
"""

from itertools import product


VECTORS = (
    (0, 0, 0, 1), (0, 0, 1, -1), (0, 0, 1, 0), (0, 0, 1, 1),
    (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 1, 1),
    (1, -1, 0, 0), (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0),
    (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0),
    (1, 1, 1, 1),
)

TYPES = (
    ("K5", (1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17)),
    ("K3,3", (1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17)),
    ("111−", (1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17)),
    ("K5−1", (1, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17)),
    ("211+", (1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17)),
    ("K5−1−1", (1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 16, 17)),
    ("221+", (1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17)),
    ("K5−2−1", (1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17)),
    ("222+", (1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17)),
    ("C2221", (1, 3, 4, 5, 6, 8, 10, 11, 13, 15, 17)),
    ("K5−3", (1, 3, 4, 5, 7, 8, 10, 11, 13, 17)),
    ("K4+1", (1, 3, 4, 5, 6, 7, 8, 10)),
    ("C221+1", (1, 3, 4, 5, 7, 8, 10)),
    ("C3+C3", (3, 5, 7, 8, 10, 17)),
    ("C3+1+1", (1, 3, 5, 7, 10)),
    ("1+1+1+1", (1, 3, 5, 10)),
)

EXPECTED_COUNTS = (24, 24, 0, 12, 0, 16, 8, 16, 12, 0, 20, 48, 84, 24, 48, 72)


def diagonals(index, dimension):
    """Yield the ordered positive diagonal tuples with product index."""
    if dimension == 1:
        yield (index,)
        return
    for divisor in range(1, index + 1):
        if index % divisor == 0:
            for suffix in diagonals(index // divisor, dimension - 1):
                yield (divisor, *suffix)


def hermite_forms(index):
    """Yield each index-m sublattice of Z^4 once, in column HNF."""
    for a, b, c, d in diagonals(index, 4):
        upper_entries = (range(a), range(a), range(a), range(b), range(b), range(c))
        for h, i, j, k, l, m in product(*upper_entries):
            yield ((a,), (h, b), (i, k, c), (j, l, m, d))


def remainder(vector, columns):
    """Return the unique coset representative in the diagonal box."""
    x, y, z, w = vector
    a, b, c, d = columns[3]
    quotient, w = divmod(w, d)
    x, y, z = x - quotient * a, y - quotient * b, z - quotient * c
    a, b, c = columns[2]
    quotient, z = divmod(z, c)
    x, y = x - quotient * a, y - quotient * b
    a, b = columns[1]
    quotient, y = divmod(y, b)
    return ((x - quotient * a) % columns[0][0], y, z, w)


def cluster_centers(indices):
    centers = [(0, 0, 0, 0)]
    for i in indices:
        vector = VECTORS[i - 1]
        centers.extend([vector, tuple(-coordinate for coordinate in vector)])
    return centers


def tiling_sublattices(centers):
    for columns in hermite_forms(len(centers)):
        seen = set()
        for vector in centers:
            residue = remainder(vector, columns)
            if residue in seen:
                break
            seen.add(residue)
        else:
            yield columns


def main():
    print("Type  Representative  Index  Tiling sublattices")
    counts = []
    for number, (name, indices) in enumerate(TYPES, start=1):
        centers = cluster_centers(indices)
        count = sum(1 for _ in tiling_sublattices(centers))
        counts.append(count)
        print(f"{number:>4}  {name:<14}  {len(centers):>5}  {count:>18}")
    if tuple(counts) != EXPECTED_COUNTS:
        raise SystemExit("The computed counts differ from the stated classification.")


if __name__ == "__main__":
    main()
