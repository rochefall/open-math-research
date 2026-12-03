"""Construct an optimal n-step trapped walk for OEIS A076874, for n >= 7.

The returned coordinates are in walking order, starting at (0, 0) with first
step to (1, 0). The last vertex has all four neighbors already visited.
"""

from collections.abc import Iterator
from math import isqrt


Point = tuple[int, int]


def _rows(
    top: int, bottom: int, left: int, right: int, shortened_from: int | None = None
) -> Iterator[Point]:
    """Peel rows from a left corner when row widths grow downwards by at most one."""
    column = left
    for y in range(top, bottom - 1, -1):
        end = right - int(shortened_from is not None and y >= shortened_from)
        if column == left:
            yield from ((x, y) for x in range(left, end + 1))
            column = end
        else:
            # These uses either have constant width or grow from width one to two.
            assert column == end
            yield from ((x, y) for x in range(end, left - 1, -1))
            column = left


def _odd_rectangle(width: int, height: int, full_rows: int) -> Iterator[Point]:
    """Peel a rectangle with the upper part of its rightmost column removed."""
    yield from ((1, 1), (2, 1), (2, 0), (1, 0))

    # At width three the left column is peeled bottom to top at this point.
    # Replace that segment by two-column detours to widen the shape.
    left = 3 - width
    for x in range(0, left, -2):
        yield (x, 0)
        yield (x - 1, 0)
    yield from ((left, y) for y in range(height))
    for x in range(left + 2, 1, 2):
        yield from ((x - 1, y) for y in range(height - 1, 0, -1))
        yield from ((x, y) for y in range(1, height))

    yield from _rows(height - 1, 2, 1, 2, full_rows)


def _even_square(side: int) -> Iterator[Point]:
    """Remove the trap, walk the outer ring, then peel the inner rectangle."""
    yield from ((1, 1), (0, 1), (0, 0))
    yield from ((x, 0) for x in range(1, side))
    yield from ((side - 1, y) for y in range(1, side))
    yield from ((x, side - 1) for x in range(side - 2, -1, -1))
    yield from ((0, y) for y in range(side - 2, 1, -1))
    yield from ((1, y) for y in range(2, side - 1))
    yield from _rows(side - 2, 1, 2, side - 2)


def optimal_trapped_walk(n: int) -> list[Point]:
    """Return a walk with exactly n - 2 - isqrt(4*n + 1) two-choice vertices."""
    if n < 7:
        raise ValueError("The construction requires at least seven steps.")

    sites = n + 1
    side_sum = isqrt(4 * n + 1) + 1
    half = side_sum // 2
    for width in (half, half + 1, half - 1, half - 2):
        height = side_sum - width
        removed = width * height - sites
        if width >= 3 and width % 2 and 0 <= removed <= height - 2:
            backward = list(_odd_rectangle(width, height, height - removed))
            break
    else:
        assert half % 2 == 0 and side_sum == 2 * half and sites == half**2
        backward = list(_even_square(half))

    origin_x, origin_y = backward[-1]
    step_x = backward[-2][0] - origin_x
    step_y = backward[-2][1] - origin_y
    return [
        ((x - origin_x) * step_x + (y - origin_y) * step_y,
         (y - origin_y) * step_x - (x - origin_x) * step_y)
        for x, y in reversed(backward)
    ]
