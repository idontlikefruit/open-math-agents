"""Exact area certificate for the Gilbert model (unit connection distance)."""

import json
from fractions import Fraction as Q


def side(a, b, p):
    """Positive on the left of the oriented line through a and b."""
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def interpolate(a, b, t):
    return tuple(x + t * (y - x) for x, y in zip(a, b))


def rotate(point):
    """A 60-degree rotation in coordinates (x, y/sqrt(3))."""
    x, z = point
    return (x - 3 * z) / 2, (x + z) / 2


def convex(polygon):
    return len(set(polygon)) == len(polygon) and all(
        side(a, b, point) > 0
        for a, b in edges(polygon)
        for point in polygon
        if point not in (a, b)
    )


def clip(polygon, a, b):
    result = []
    for start, end in edges(polygon):
        first, second = side(a, b, start), side(a, b, end)
        if first >= 0:
            result.append(start)
        if first * second < 0:
            result.append(interpolate(start, end, first / (first - second)))
    return result


def area(polygon):
    return sum((a[0] * b[1] - a[1] * b[0] for a, b in edges(polygon)), Q(0)) / 2


def cell(spacing):
    hexagon = [(Q(0), spacing / 3)]
    for _ in range(5):
        hexagon.append(rotate(hexagon[-1]))

    polygon = []
    for index, vertex in enumerate(hexagon):
        polygon.extend((
            interpolate(vertex, hexagon[index - 1], Q(9, 100)),
            interpolate((0, 0), vertex, Q(491, 500)),
            interpolate(vertex, hexagon[(index + 1) % 6], Q(9, 100)),
        ))
    if not convex(polygon) or {rotate(p) for p in polygon} != set(polygon):
        raise ValueError("invalid cell polygon")
    if any(side(a, b, p) < 0 for a, b in edges(hexagon) for p in polygon):
        raise ValueError("cell protrudes outside its Voronoi hexagon")
    if any(side(a, b, (0, 0)) <= 0 for a, b in edges(polygon)):
        raise ValueError("root point is outside its cell")
    return polygon


def disk_polygon():
    arc = []
    for index in range(16):
        t = Q(index, 48)
        arc.append(((1 - 3 * t * t) / (1 + 3 * t * t), 2 * t / (1 + 3 * t * t)))
    vertices = []
    for _ in range(6):
        vertices.extend(arc)
        arc = [rotate(point) for point in arc]
    if not convex(vertices) or any(x * x + 3 * z * z != 1 for x, z in vertices):
        raise ValueError("invalid polygon inside the unit disk")
    return vertices


def reachable_area_lower():
    spacing = Q(533, 1000)
    polygon = cell(spacing)
    disk_edges = tuple(edges(disk_polygon()))
    areas = []
    for x, z in polygon:
        overlap = [(spacing + u - x, v - z) for u, v in polygon]
        for a, b in disk_edges:
            overlap = clip(overlap, a, b)
        areas.append(area(overlap))

    sqrt3_lower = Q(173205, 100000)
    if sqrt3_lower <= 0 or sqrt3_lower**2 >= 3:
        raise ValueError("invalid area conversion factor")
    return min(areas) * sqrt3_lower


def log2_upper():
    t = Q(1, 3)
    terms = 8
    partial = sum(2 * t**(2 * n + 1) / (2 * n + 1) for n in range(terms))
    tail = 2 * t**(2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return partial + tail


def enclosure():
    lower = Q(3849, 5000)  # Kong and Yeh (arXiv:math/0610751v3).
    upper = Q(3209, 1000)
    if upper * reachable_area_lower() <= log2_upper():
        raise ValueError("the site probability is not strictly above one half")
    return lower, upper


if __name__ == "__main__":
    print(json.dumps({"interval": [str(endpoint) for endpoint in enclosure()]}))
