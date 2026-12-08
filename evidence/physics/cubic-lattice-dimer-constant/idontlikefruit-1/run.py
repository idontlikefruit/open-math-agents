"""Verify a cubic-lattice dimer entropy bound using short cycles."""
from fractions import Fraction
from itertools import combinations, product
import json
from math import isqrt


ORIGIN = (0, 0, 0)
TARGET = (1, 0, 0)
CELLS = 262_144
SCALE = 6 * CELLS * 10**12
LOWER = "0.4449846"
UPPER = "0.4576"


def neighbors(point):
    for axis in range(3):
        for step in (-1, 1):
            yield point[:axis] + (point[axis] + step,) + point[axis + 1:]


def adjacent(left, right):
    return sum(abs(a - b) for a, b in zip(left, right)) == 1


def cycles_through_target(length):
    """Return the path from ORIGIN to TARGET before closing with their edge."""
    def visit(path):
        if len(path) == length - 1:
            if adjacent(path[-1], TARGET):
                yield path + (TARGET,)
            return
        for point in neighbors(path[-1]):
            if point != TARGET and point not in path:
                yield from visit(path + (point,))

    yield from visit((ORIGIN,))


def alternating_matchings(cycle):
    length = len(cycle)
    for offset in (0, 1):
        yield tuple((cycle[i], cycle[(i + 1) % length])
                    for i in range(offset, length, 2))


def has_insertable_plaquette(cycle):
    for matching in alternating_matchings(cycle):
        for left, right in combinations(matching, 2):
            a, b = left
            c, d = right
            if not ((adjacent(a, c) and adjacent(b, d))
                    or (adjacent(a, d) and adjacent(b, c))):
                continue
            remaining = next(edge for edge in matching if edge not in (left, right))
            if all(any(adjacent(u, v) for v in left + right) for u in remaining):
                return True
    return False


def block_type(cycle):
    ranges = [range(min(column), max(column) + 1) for column in zip(*cycle)]
    shape = sorted(map(len, ranges))
    if shape == [1, 2, len(cycle) // 2]:
        return "rectangle"
    if shape == [2, 2, 2]:
        missing = set(product(*ranges)) - set(cycle)
        if not missing or adjacent(*missing):
            return "cube"
    return None


def count_blocks(length):
    counts = {"rectangle": 0, "cube": 0}
    for cycle in cycles_through_target(length):
        kind = block_type(cycle)
        if kind is None:
            continue
        if length == 6 and not has_insertable_plaquette(cycle):
            raise ArithmeticError("The selected six-cycle has no insertion certificate")
        counts[kind] += 1
    return counts


def plaquette_probability(q):
    c = SCALE - 2 * q
    root_bound = isqrt(c * c + 4 * q * q) + 1
    return 2 * q * q // (c + root_bound)


def insertion_probability(activity_numerator, activity_denominator):
    # Lower bound for an edge whose endpoints have at most four other neighbors.
    n, d = activity_numerator, activity_denominator
    return SCALE * n * d // (d * d + 9 * n * d + 16 * n * n)


def log_gap(q_lo, q_hi, four_cycles, six_cycles, eight_cycles):
    # Each probability here is rounded downward in units of 1/SCALE.
    a = plaquette_probability(q_lo)
    q_product_upper = q_hi * (SCALE - q_hi)
    if 6 * q_hi == SCALE:
        insertion = 0
        extra_blockers = 0
    else:
        t_lo = q_lo, SCALE - 6 * q_lo
        t_hi = (q_product_upper - four_cycles * a * a,
                (SCALE - 6 * q_hi) ** 2)
        insertion = min(insertion_probability(*t_lo), insertion_probability(*t_hi))
        n, d = t_hi
        extra_blockers = q_lo * d**2 // (n + d)**2 + q_lo * d**3 // (n + d)**3
    support = SCALE - 2 * q_lo + a
    rectangle = a * a // support
    cube = a * a // (support - extra_blockers)
    inserted = a * insertion // SCALE
    cycle_sum = four_cycles * a * a
    cycle_sum += six_cycles["rectangle"] * max(rectangle, inserted)**2
    cycle_sum += six_cycles["cube"] * max(cube, inserted)**2
    cycle_sum += eight_cycles["rectangle"] * rectangle**2
    cycle_sum += eight_cycles["cube"] * cube**2
    x = SCALE * cycle_sum // q_product_upper
    if not 0 <= x < SCALE:
        raise ArithmeticError("Invalid lower bound for the cycle sum divided by Q")

    power = x
    total = 0
    for k in range(1, 9):
        total += power // k
        power = power * x // SCALE
    return total


def main():
    four_cycles = sum(1 for _ in cycles_through_target(4))
    six_cycles = count_blocks(6)
    eight_cycles = count_blocks(8)
    if (four_cycles != 4 or six_cycles != {"rectangle": 12, "cube": 24}
            or eight_cycles != {"rectangle": 16, "cube": 16}):
        raise ArithmeticError("Unexpected lattice cycle counts")

    step = SCALE // (6 * CELLS)
    gap_sum = sum(log_gap(i * step, (i + 1) * step, four_cycles, six_cycles, eight_cycles)
                  for i in range(CELLS))
    z = Fraction(1829, 4421)
    tree_entropy = sum(z**k / k for k in range(1, 64, 2))
    lower_bound = tree_entropy + Fraction(gap_sum, 2 * CELLS * SCALE)
    if lower_bound < Fraction(LOWER):
        raise ArithmeticError("The integer certificate falls below the claimed bound")

    print(json.dumps({"interval": [LOWER, UPPER]}))


if __name__ == "__main__":
    main()
