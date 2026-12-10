#!/usr/bin/env python3
"""Exact finite and arithmetic checks for the Brown-Erdos-Sos (7,4)-problem."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod
from random import Random


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


popcount = int.bit_count


def mask(vertices):
    return sum(1 << v for v in vertices)


def masks(edges):
    return [mask(e) for e in edges]


def linear(edges):
    return all(popcount(a & b) <= 1 for a, b in combinations(edges, 2))


def free(edges):
    return all(popcount(a | b | c | d) >= 8 for a, b, c, d in combinations(edges, 4))


def deletion_bound(n):
    if n == 4:
        return 2
    return 2 * (n // 5) + int(n % 5 == 4)


def orbit_check(show_catalog):
    # Enumerate labelled families on seven points; unused points are isolated.
    triples = list(combinations(range(7), 3))
    edge_masks = masks(triples)
    index = {e: i for i, e in enumerate(edge_masks)}
    actions = [
        tuple(index[mask(p[v] for v in e)] for e in triples) for p in permutations(range(7))
    ]
    unseen = set(combinations(range(35), 4))
    orbit_counts, labelled_counts = Counter(), Counter()
    linear_reps = set()
    incidence_types = set()
    for indices in combinations(range(35), 4):
        if indices not in unseen:
            continue
        a, b, c, d = indices
        orbit = {tuple(sorted((p[a], p[b], p[c], p[d]))) for p in actions}
        check(orbit <= unseen, "Two vertex-permutation orbits overlap.")
        unseen.difference_update(orbit)
        edges = [edge_masks[i] for i in indices]
        # Independently describe the orbit by the incidence types of its points,
        # allowing all 24 reorderings of the four triples.
        signatures = []
        for ordered in permutations(edges):
            types = [
                sum(1 << j for j, edge in enumerate(ordered) if edge & (1 << point))
                for point in range(7)
            ]
            signatures.append(tuple(sorted(types)))
        signature = min(signatures)
        check(signature not in incidence_types, "The catalogue repeats an incidence type.")
        incidence_types.add(signature)
        stabilizer = signatures.count(signature) * prod(
            factorial(count) for count in Counter(signature).values()
        )
        check(
            len(orbit) * stabilizer == factorial(7), "The stabilizer gives a wrong orbit size."
        )
        v = popcount(edges[0] | edges[1] | edges[2] | edges[3])
        key = v, linear(edges)
        orbit_counts[key] += 1
        labelled_counts[key] += len(orbit)
        check(
            any(popcount(x | y | z) <= 6 for x, y, z in combinations(edges, 3)),
            "A forbidden family has no three-edge subfamily on six or fewer vertices.",
        )
        rep = "/".join("".join(str(v + 1) for v in triples[i]) for i in indices)
        if key[1]:
            linear_reps.add(rep)
        if show_catalog:
            print(v, "linear" if key[1] else "nonlinear", rep, len(orbit))
    check(
        not unseen and sum(labelled_counts.values()) == comb(35, 4),
        "The catalogue does not partition all 52,360 labelled families.",
    )
    check(
        orbit_counts
        == {
            (4, False): 1,
            (5, False): 5,
            (6, False): 14,
            (6, True): 1,
            (7, False): 15,
            (7, True): 2,
        },
        "The orbit counts by support and linearity disagree with the catalogue.",
    )
    check(
        labelled_counts
        == {
            (4, False): 35,
            (5, False): 4305,
            (6, False): 24990,
            (6, True): 210,
            (7, False): 20720,
            (7, True): 2100,
        },
        "The labelled counts by support and linearity disagree with the catalogue.",
    )
    check(
        linear_reps == {"123/145/246/356", "123/145/167/246", "123/145/246/357"},
        "The three linear representatives differ from those in the paper.",
    )
    print("Configuration catalogue: 52,360 labelled families, 38 orbits (3 linear).")


def linearize(n, edges):
    """Return a maximum linear subsystem, by independent sets in conflict components."""
    unseen = set(range(len(edges)))
    kept, used_support = [], 0
    while unseen:
        seed = unseen.pop()
        component = [seed]
        for i in component:
            neighbors = [j for j in unseen if popcount(edges[i] & edges[j]) >= 2]
            unseen.difference_update(neighbors)
            component.extend(neighbors)
        check(len(component) <= 3, "A conflict component has more than three vertices.")
        group = [edges[i] for i in component]
        if len(group) > 1:
            support = 0
            for e in group:
                support |= e
            check(
                support & used_support == 0,
                "Two nontrivial conflict components meet in their supports.",
            )
            used_support |= support
        for size in range(len(group), 0, -1):
            candidate = next((g for g in combinations(group, size) if linear(g)), None)
            if candidate is not None:
                kept.extend(candidate)
                break
    check(
        linear(kept) and 3 * len(kept) >= len(edges),
        "The selected subsystem fails the linearity or size requirement.",
    )
    check(
        len(edges) - len(kept) <= deletion_bound(n),
        "The number of deleted triples exceeds the sharp bound.",
    )
    return kept


def small_extrema():
    # Vertex deletion gives (n-3)m <= n f(n-1); the only gap here is n=10.
    grid = [tuple(3 * i + j for j in range(3)) for i in range(3)]
    grid += [tuple(3 * i + j for i in range(3)) for j in range(3)]
    witnesses = {
        7: [(0, 1, 2), (0, 3, 4), (1, 3, 5)],
        8: [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 6, 7)],
        9: grid,
        10: grid + [(0, 4, 9)],
        11: grid + [(0, 4, 9), (1, 3, 10), (8, 9, 10)],
        12: [
            (0, 1, 2),
            (0, 3, 4),
            (1, 3, 5),
            (0, 6, 7),
            (2, 6, 8),
            (1, 9, 10),
            (2, 9, 11),
            (3, 8, 11),
            (4, 7, 9),
            (4, 8, 10),
            (5, 6, 10),
            (5, 7, 11),
        ],
        13: [(i, (i + 1) % 13, (i + 4) % 13) for i in range(13)],
        14: [
            (0, 1, 4),
            (0, 3, 13),
            (0, 6, 12),
            (1, 2, 5),
            (1, 7, 13),
            (2, 3, 6),
            (2, 4, 10),
            (3, 8, 11),
            (4, 8, 9),
            (4, 11, 12),
            (5, 6, 9),
            (5, 11, 13),
            (6, 7, 8),
            (7, 10, 12),
            (9, 10, 13),
        ],
    }
    witnesses[15] = witnesses[14] + [(1, 8, 14), (3, 10, 14), (5, 12, 14)]
    for n, family in witnesses.items():
        check(
            all(max(e) < n for e in family) and linear(masks(family)) and free(masks(family)),
            "An extremal witness has an invalid vertex, repeated pair or forbidden union.",
        )
    check(
        (8 * 3 // 5, 9 * 4 // 6, 10 * 6 // 7, 11 * 7 // 8) == (4, 6, 8, 9),
        "The deletion recurrence gives a wrong bound on 8 through 11 points.",
    )
    # Every six-edge system on nine vertices is the incidence dual of a simple
    # cubic graph on six vertices. Enumerate all labelled dual graphs, then try
    # every pair of new triples (including pairs that intersect twice).
    pairs = list(combinations(range(6), 2))
    cubic = 0
    for dual in combinations(pairs, 9):
        if any(sum(v in pair for pair in dual) != 3 for v in range(6)):
            continue
        cubic += 1
        base = [mask(i for i, e in enumerate(dual) if v in e) for v in range(6)]
        check(
            free(base), "The incidence dual of a simple cubic graph fails the four-edge test."
        )
        for four in combinations(range(9), 4):
            subset = mask(four)
            check(
                any(popcount(subset & ~(base[u] | base[v])) <= 1 for u, v in dual),
                "Four dual edges have no adjacent pair of vertices touching at least three.",
            )
        new = [mask((x, y, 9)) for x, y in combinations(range(9), 2)]
        admissible = [e for e in new if free(base + [e])]
        check(
            all(not free(base + [a, b]) for a, b in combinations(admissible, 2)),
            "Two triples through the tenth point extend a six-edge cubic dual.",
        )
    check(
        cubic == 70,
        "The catalogue of labelled simple cubic graphs on six vertices is incomplete.",
    )
    check(12 * 9 // 9 == 12, "The deletion recurrence gives a wrong bound on twelve points.")
    print("Exact optima, general and linear, n=7..15: 3, 4, 6, 7, 9, 12, 13, 15, 18.")
    return witnesses


def finite_upper_bounds(witnesses):
    # The exhaustive cubic-dual check rules out eight triples at n=10.
    general = {7: 3}
    for n in range(8, 13):
        general[n] = n * general[n - 1] // (n - 3)
        if n == 10:
            general[n] = min(general[n], 7)
    linear_bounds = dict(general)
    for n in range(13, 26):
        cap = (2 * n + 3) // 3
        permitted = []
        for m in range(n * cap // 9 + 1):
            d, remainder = divmod(3 * m, n)
            min_square_sum = (n - remainder) * d * d + remainder * (d + 1) ** 2
            if min_square_sum <= cap * m:
                permitted.append(m)
        linear_bounds[n] = max(permitted)
        nonlin = general[n - 4] + max(3, 2 + (n - 4) // 2)
        general[n] = min(max(nonlin, linear_bounds[n]), n * general[n - 1] // (n - 3))
        if n == 16:
            # An extremal twelve-point remainder protects every pair in a
            # loose triangle; see the twelve-point argument in the paper.
            check(
                nonlin == 20 and linear_bounds[n] == 19,
                "The preliminary sixteen-point upper bounds disagree with the proof.",
            )
            general[n] = min(general[n], nonlin - 1)
    for n, e in witnesses.items():
        check(
            len(e) == linear_bounds[n] == general[n],
            "An extremal witness does not meet both upper bounds.",
        )
    check(
        [general[n] for n in range(16, 26)] == [19, 22, 25, 27, 30, 35, 36, 40, 45, 47],
        "The general upper bounds disagree with the interval table.",
    )
    check(
        [linear_bounds[n] for n in range(16, 26)] == [19, 22, 25, 27, 30, 35, 36, 40, 45, 46],
        "The linear upper bounds disagree with the interval table.",
    )
    twelve = masks(witnesses[12])
    triangle_supports = {
        a | b | c for a, b, c in combinations(twelve, 3) if popcount(a | b | c) == 6
    }
    check(
        all(
            any(mask(pair) & u == mask(pair) for u in triangle_supports)
            for pair in combinations(range(12), 2)
        ),
        "An old pair in the twelve-point witness belongs to no loose triangle.",
    )


def greedy(n, require_linear, seed):
    rng = Random(seed)
    candidates = masks(combinations(range(n), 3))
    rng.shuffle(candidates)
    edges, unions_of_three = [], set()
    for e in candidates:
        if require_linear and any(popcount(e & f) > 1 for f in edges):
            continue
        if any(popcount(u | e) < 8 for u in unions_of_three):
            continue
        unions_of_three.update(e | a | b for a, b in combinations(edges, 2))
        edges.append(e)
    return edges


def tuple_edges(n, edges):
    return [tuple(i for i in range(n) if e & (1 << i)) for e in edges]


def cayley(n, steps):
    return [(x, n + (x + d) % n, 2 * n + (x + 2 * d) % n) for x in range(n) for d in steps]


def designs():
    fano = sorted({tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 8), 2)})
    affine = sorted(
        {
            tuple(sorted((3 * a + b, 3 * c + d, 3 * ((-a - c) % 3) + (-b - d) % 3)))
            for (a, b), (c, d) in combinations(product(range(3), repeat=2), 2)
        }
    )
    for n, system, anti_pasch in [(7, fano, False), (9, affine, True)]:
        es = masks(system)
        check(
            linear(es) and 3 * len(es) == comb(n, 2) and not free(es),
            "The Steiner system fails the pair-cover or forbidden-configuration count.",
        )
        spans = [popcount(a | b | c | d) for a, b, c, d in combinations(es, 4)]
        check(
            (6 not in spans) == anti_pasch and 7 in spans,
            "The Pasch and seven-point configuration counts disagree with the example.",
        )
    for n in (3, 5, 7):
        group = [(x, n + y, 2 * n + (x + y) % n) for x, y in product(range(n), repeat=2)]
        check(
            linear(masks(group)) and not free(masks(group)),
            "The group-table example fails its configuration test.",
        )
    # The ternary digit set {0,1,3,4} is 3-AP-free in the integers and mod 11.
    steps = (0, 1, 3, 4)
    check(
        not any(
            (a + d) % 11 in steps and (a + 2 * d) % 11 in steps
            for a in steps
            for d in range(1, 11)
        ),
        "The ternary digit set contains a nonconstant three-term progression.",
    )
    rs = masks(cayley(11, steps))
    check(
        linear(rs) and free(rs),
        "The arithmetic construction fails the linearity or four-edge test.",
    )
    check(
        all(popcount(a | b | c) > 6 for a, b, c in combinations(rs, 3)),
        "Three arithmetic triples span at most six vertices.",
    )
    four_term_free = (0, 1, 2)
    check(
        not any(
            all((a + i * d) % 7 in four_term_free for i in range(4))
            for a in four_term_free
            for d in range(1, 7)
        ),
        "The three-step example contains a nonconstant four-term progression.",
    )
    bad = [cayley(7, [d])[x] for x, d in [(0, 0), (0, 1), (5, 1), (5, 2)]]
    check(
        linear(masks(bad)) and len(set().union(*map(set, bad))) == 7,
        "The four specified arithmetic triples fail to give the seven-point example.",
    )
    print("Steiner, anti-Pasch, group-table and arithmetic-progression controls passed.")
    return cayley(11, steps)


def graph_checks(n, edges, samples):
    """Compare the proof's counts with direct vertex, edge and neighbourhood scans."""
    es = masks(edges)
    check(
        all(len(set(e)) == 3 and min(e) >= 0 and max(e) < n for e in edges),
        "A triple contains an invalid or repeated vertex.",
    )
    check(
        len(es) == len(set(es)) and linear(es) and free(es),
        "A finite test system contains repeated edges, repeated pairs or a forbidden union.",
    )
    neighbors = [set() for _ in range(n)]
    third = {}
    for edge in edges:
        for a, b in permutations(edge, 2):
            neighbors[a].add(b)
            third[a, b] = next(v for v in edge if v != a and v != b)
    raw = [len(row) for row in neighbors]
    h = [F(d, n) for d in raw]
    p = F(sum(raw), n**2)
    check(
        p == F(6 * len(edges), n**2),
        "The degree and edge normalizations of the shadow disagree.",
    )
    var = sum((d - p) ** 2 for d in h) / n
    common = [[len(neighbors[a] & neighbors[b]) for b in range(n)] for a in range(n)]
    for a, b in combinations(range(n), 2):
        check(
            3 * common[a][b] <= raw[a] + raw[b], "The off-diagonal two-link inequality fails."
        )
    q_at = {}
    zeros = singles = 0
    for edge in edges:
        projected = [
            (set(f) - set(edge), next(iter(set(f) & set(edge))))
            for f in edges
            if f != edge and set(f) & set(edge)
        ]
        degree = Counter(v for pair, _ in projected for v in pair)
        zero = n - 3 - len(degree)
        single = Counter()
        for pair, root in projected:
            check(len(pair) == 2, "A root projection does not have two outside endpoints.")
            ends = sorted(degree[v] for v in pair)
            check(
                ends in ([1, 1], [1, 2]),
                "A projected edge belongs to neither an isolated edge nor a two-edge path.",
            )
            if ends == [1, 1]:
                single[root] += 1
        check(
            zero == sum(not (neighbors[v] & set(edge)) for v in range(n)),
            "The two counts of isolated vertices in the root projection disagree.",
        )
        zeros += zero
        singles += sum(single.values())
        check(
            3 * sum(raw[x] // 2 for x in edge) == 2 * n + 3 - 2 * zero - sum(single.values()),
            "The projected component counts fail the single-triple identity.",
        )
        for x, y, k in permutations(edge):
            q_at[x, y] = single[k]
            check(
                4 * common[x][y]
                == raw[x] + raw[y] - raw[k] + 2 + 2 * (single[k] - single[x] - single[y]),
                "The common-neighbor identity on a shadow edge fails.",
            )
    z, q = F(zeros, n**3), F(singles, n**3)
    check(
        2 * z + q + F(3, 4) * var == (2 + F(3, n)) * p / 6 - F(3, 4) * p * p,
        "The summed single-root identity fails.",
    )
    # Each extra shadow triangle has exactly the three stated hyperedges
    # and six absent diagonals on the resulting six vertices.
    loose_triangles = 0
    for a, b, c in combinations(range(n), 3):
        if b in neighbors[a] and c in neighbors[a] and c in neighbors[b] and third[a, b] != c:
            vertices = {a, b, c, third[a, b], third[b, c], third[c, a]}
            check(
                len(vertices) == 6,
                "An extra shadow triangle does not lift to six distinct vertices.",
            )
            check(
                sum(y in neighbors[x] for x, y in combinations(vertices, 2)) == 9,
                "A loose triangle fails the induced three-sun criterion.",
            )
            loose_triangles += 1
    check(
        loose_triangles == sum(popcount(a | b | c) == 6 for a, b, c in combinations(es, 3)),
        "The counts of extra shadow triangles and loose triangles disagree.",
    )
    r = [
        [sum(x in e and not (neighbors[y] & set(e)) for e in edges) for y in range(n)]
        for x in range(n)
    ]
    check(sum(map(sum, r)) == 3 * zeros, "The missing-triple double count fails.")
    B = [[(h[x] + h[y]) / 4 - F(common[x][y], n) for y in range(n)] for x in range(n)]
    for x, y in product(range(n), repeat=2):
        if (x, y) in third:
            check(
                B[x][y] >= h[third[x, y]] / 4 - F(q_at[x, y] + 1, 2 * n),
                "The edge lower estimate for the pair score fails.",
            )
        else:
            check(
                B[x][y] <= F(r[x][y] + r[y][x], 2 * n),
                "The nonedge upper estimate for the pair score fails.",
            )

    # Test several partitions, including diagonal blocks and repeated samples.
    for roots in samples:
        ids = [tuple(int(s in neighbors[x]) for s in roots) for x in range(n)]
        classes = {}
        for i, key in enumerate(ids):
            classes.setdefault(key, []).append(i)
        blocks = {
            (a, b): F(sum(y in neighbors[x] for x in aa for y in bb), len(aa) * len(bb))
            for a, aa in classes.items()
            for b, bb in classes.items()
        }
        w = [F(0) for _ in range(n)]
        W2 = inner = sampled_inner = sample_error = phi_sum = absolute_sum = F(0)
        for x, y in product(range(n), repeat=2):
            A = int(y in neighbors[x])
            W = blocks[ids[x], ids[y]]
            W2 += W * W
            g = F(3, 2) / (1 - W) if W <= F(2, 5) else 1 / W
            phi = min(F(3, 2) * W, 1 - W)
            check(
                0 <= g <= F(5, 2) and W * g <= 1 and (1 - W) * g <= F(3, 2),
                "A block weight exceeds one of its three bounds.",
            )
            check(
                W * (1 - W) * g == phi == (1 + W / 2 - abs(F(5, 2) * W - 1)) / 2,
                "The two formulas for the weight of a block disagree.",
            )
            phi_sum += phi
            absolute_sum += abs(F(5, 2) * W - 1)
            inner += (A - W) * g * B[x][y]
            estimate = F(
                sum(
                    int(s in neighbors[x])
                    + int(s in neighbors[y])
                    - 4 * int(s in neighbors[x] and s in neighbors[y])
                    for s in roots
                ),
                4 * len(roots),
            )
            sampled_inner += (A - W) * g * estimate
            sample_error += abs(B[x][y] - estimate)
            if A:
                w[third[x, y]] += (1 - W) * g / n
        W2 /= n * n
        inner /= n * n
        D, Y = sum(w) / n, sum(deg * mass for deg, mass in zip(h, w)) / n
        check(
            all(0 <= mass <= F(3, 2) * deg for deg, mass in zip(h, w)),
            "A completing vertex carries excess weight.",
        )
        check(
            W2 <= 2 * p / 3 + F(len(classes), 3 * n),
            "The partition second moment exceeds its two-link bound.",
        )
        check(
            D == phi_sum / n**2 and D == (1 + p / 2 - absolute_sum / n**2) / 2,
            "The block sum and the two expressions for the total completing weight disagree.",
        )
        check(
            (absolute_sum / n**2) ** 2 <= 1 - 5 * p + F(25, 4) * W2,
            "The absolute-deviation bound on the block densities fails.",
        )
        check(
            sampled_inner == 0 and abs(inner) <= F(5, 2) * sample_error / n**2,
            "The sampled score fails block cancellation or its error bound.",
        )
        check(
            Y / 4 <= F(3, 2) * q + 3 * z + D / (2 * n) + inner,
            "The weighted comparison of edges and nonedges fails.",
        )
        check(
            2 * Y + 9 * (p * p + var) <= 4 * p + (6 * p + 4 * D) / n + 8 * inner,
            "The finite weighted inequality fails before bounding the sampling error.",
        )


def certificate():
    def sqrt_interval(x):
        scale = 10**24
        m = isqrt(x.numerator * scale**2 // x.denominator)
        lo, hi = F(m, scale), F(m + 1, scale)
        check(
            0 <= lo and lo * lo <= x < hi * hi,
            "The integer square root does not bracket the requested radical.",
        )
        return lo, hi

    # gamma = -2 + (4/3)*sqrt(3). Verify both coefficients of
    # (3/2)*gamma^2 + 6*gamma - 2 in the basis (1,sqrt(3)).
    a, b = F(-2), F(4, 3)
    check(
        F(3, 2) * (a * a + 3 * b * b) + 6 * a - 2 == 0,
        "The rational coefficient of the quadratic identity for gamma is nonzero.",
    )
    check(
        F(3, 2) * (2 * a * b) + 6 * b == 0,
        "The radical coefficient of the quadratic identity for gamma is nonzero.",
    )
    gl, gu = (a + b * v for v in sqrt_interval(F(3)))
    check(0 < gl < gu < F(1, 3), "The interval for gamma is outside its stated bounds.")

    def root_sign(edge_density):
        p = 6 * edge_density
        lo, hi = sqrt_interval(1 - F(5, 6) * p)
        dl, du = (1 + p / 2 - hi) / 2, (1 + p / 2 - lo) / 2
        check(
            dl > 0,
            "The lower radical bound for the block weight is nonpositive at a root endpoint.",
        )
        return (3 * p + gl * dl) ** 2 - 4 * p, (3 * p + gu * du) ** 2 - 4 * p

    low, high = F(67256054114484, 10**15), F(67256054114485, 10**15)
    left_lo, left_hi = root_sign(low)
    right_lo, right_hi = root_sign(high)
    check(
        left_hi < 0 < right_lo,
        "The outward-rounded intervals do not isolate the positive root.",
    )
    scale = 10**15
    check(
        -9 < scale * left_lo <= scale * left_hi < -8
        and 16 < scale * right_lo <= scale * right_hi < 17,
        "The two rational sign certificates disagree with the printed enclosures.",
    )
    check(high < F(67256054115, 10**12), "The public decimal upper bound is too small.")
    check(
        F(403536324686, 10**12) <= 6 * low < 6 * high < F(403536324687, 10**12),
        "The certified shadow coefficient disagrees with its printed digits.",
    )
    check(
        25**2 * 6 < 64**2 and F(4, 3) * F(13, 2) / 3 < 3,
        "The radical or square-difference bound in the explicit finite rate fails.",
    )
    check(
        high < F(2, 27),
        "The certified upper endpoint does not improve the previous coefficient.",
    )
    check(
        F(9204326, 10**8) < 1 - high / F(2, 27) < 1 - low / F(2, 27) < F(9204328, 10**8),
        "The relative improvement is outside the stated rational interval.",
    )
    check(
        -5 + F(25, 4) * F(2, 3) == -F(5, 6),
        "The coefficient of p in the second-moment estimate is incorrect.",
    )
    check(
        F(25, 4) * F(1, 3) == F(25, 12),
        "The coefficient of the diagonal correction is incorrect.",
    )
    # Remaining uses of squares/averaging, with exact rational checks.
    values = (F(-1, 2), F(0), F(1, 4))
    check(
        all(v * v <= F(1, 4) for v in values),
        "A single sampled score exceeds the second-moment bound.",
    )
    for weights in product(range(4), repeat=3):
        total = sum(weights)
        if total == 0:
            continue
        mu = sum(a * b for a, b in zip(values, weights)) / total
        var = sum(b * (a - mu) ** 2 for a, b in zip(values, weights)) / total
        pair_sos = sum(
            a * b * (x - y) ** 2
            for x, a in zip(values, weights)
            for y, b in zip(values, weights)
        ) / (2 * total**2)
        check(
            var == pair_sos and var <= F(1, 4),
            "The variance identity or the one-sample variance bound fails.",
        )
        # The iid four-sample experiment checks all atoms, including repeated
        # samples and all degenerate score distributions in this test set.
        expectation_abs = expectation_sq = F(0)
        for draws in product(range(3), repeat=4):
            prob = F(1)
            for i in draws:
                prob *= F(weights[i], total)
            error = sum(values[i] for i in draws) / 4 - mu
            expectation_abs += prob * abs(error)
            expectation_sq += prob * error**2
        check(
            expectation_sq == var / 4 and expectation_abs**2 <= expectation_sq,
            "The four-draw variance or first-moment bound fails.",
        )
        check(
            expectation_abs <= F(1, 4), "The four-draw mean absolute error exceeds one quarter."
        )

    # Universal variance certificate. In (sum t_i) sum t_i x_i^2 -
    # (sum t_i x_i)^2 the coefficient of t_i^2 vanishes, and the
    # coefficient of t_i*t_j is (x_i-x_j)^2 for arbitrary i != j.
    def multiply_linear(u, v):
        return (u[0] * v[0], u[0] * v[1] + u[1] * v[0], u[1] * v[1])

    x, y = (F(1), F(0)), (F(0), F(1))
    xx, yy, xy = multiply_linear(x, x), multiply_linear(y, y), multiply_linear(x, y)
    mixed = tuple(i + j - 2 * k for i, j, k in zip(xx, yy, xy))
    delta = tuple(i - j for i, j in zip(x, y))
    check(
        mixed == multiply_linear(delta, delta),
        "The mixed coefficient in the variance identity fails.",
    )
    # Multipliers of p, p^2, p/n in 12*(2z+q+3V/4).
    check(
        (12 * F(1, 3), -12 * F(3, 4), 12 * F(1, 2)) == (4, -9, 6),
        "The coefficients from the single-root identity fail to match.",
    )
    check(
        (8 * F(3, 2), 8 * F(3), 8 * F(5, 4)) == (12, 24, 10),
        "The coefficients from the weighted comparison fail to match.",
    )
    check(
        [F(4, 5) / 6, F(4, 7) / 6, F(4, 9) / 6] == [F(2, 15), F(2, 21), F(2, 27)],
        "The published shadow thresholds do not give the stated edge coefficients.",
    )
    check(
        all(l - 1 <= F(2 * l, 3) for l in (1, 2, 3)),
        "An allowed alternating path violates the two-link inequality.",
    )
    # Positive-density numerical feasibility of the scalar relaxation.
    p, D, z = F(1, 3), F(1, 5), F(1, 72)
    check(
        2 * z == p / 3 - F(3, 4) * p * p and p * D / 4 <= 3 * z,
        "The positive scalar example violates the budget or the weighted comparison.",
    )
    check(
        (1 + p / 2 - 2 * D) ** 2 <= 1 - F(5, 6) * p,
        "The positive scalar example violates the radical lower bound for D.",
    )
    check(
        0 <= D <= 3 * p / 2 and (3 * p + gu * D) ** 2 <= 2 * p * D + 9 * p * p <= 4 * p,
        "The scalar obstruction fails the final quadratic constraint.",
    )
    atoms = [(F(0), F(9, 20)), (F(1, 3), F(1, 10)), (F(2, 3), F(9, 20))]
    check(sum(m for _, m in atoms) == 1, "The scalar example is not a probability law.")
    check(
        sum(m * u for u, m in atoms) == p,
        "The density distribution of the scalar example has the wrong mean.",
    )
    check(
        sum(m * u * u for u, m in atoms) == F(19, 90) <= 2 * p / 3,
        "The density distribution of the scalar example has the wrong second moment.",
    )
    check(
        sum(m * min(3 * u / 2, 1 - u) for u, m in atoms) == D,
        "The density distribution of the scalar example has the wrong total weight.",
    )
    print("Rational coefficient and sum-of-squares checks passed.")


# Fixed larger witnesses, in the vertex alphabet used in the appendix.
INTERVAL_EXAMPLES = {
    21: (
        "024 06E 0GI 0HK 14J 16C 1EF 23D 289 35H 39B 3FI "
        "3GJ 45F 46B 4AG 5CG 79G 7AD 7FK 8CI 8EK ABH CDK"
    ),
    22: (
        "02H 04K 056 0AF 19A 1BI 1DK 1GL 23B 28D 2CG 378 "
        "3AG 467 49C 4EJ 58I 5BE 6FL 79I 7EH 8AJ 8CF 9DE "
        "BFK BHL"
    ),
    23: (
        "06D 08J 09K 0IL 125 17K 18M 1DF 2DH 2GK 34E 3CJ "
        "3FK 48D 49H 4BL 5CI 6CH 6EI 7AH 7IJ 8AC 9AG ABE "
        "BCF CLM EGJ EKM"
    ),
    24: (
        "018 03N 0AD 0BI 123 1HM 1JL 2BM 2CF 2GJ 34E 36D "
        "37C 45G 46I 49F 4JN 56K 578 5AC 68J 7GM 7IL 8BE "
        "9BL 9CD 9EH AEK AFI DHJ KMN"
    ),
    25: (
        "049 0AH 0BM 12B 14I 15L 18J 1AC 26I 29H 37D 39B "
        "3CO 3IK 45O 47G 58M 59F 5KN 67A 689 6EG 6KL 7FJ "
        "9DL AFN AMO BEF BJK CGJ CHK DEI DHN GMN"
    ),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--catalog",
        action="store_true",
        help="print each forbidden type and its labelled orbit size",
    )
    args = parser.parse_args()
    orbit_check(args.catalog)
    certificate()
    examples = small_extrema()
    finite_upper_bounds(examples)
    rs = designs()
    compact = masks([(0, 1, 2), (0, 1, 3), (0, 2, 3)])
    check(
        free(compact) and len(linearize(4, compact)) == 1,
        "The exceptional four-point system has the wrong deletion cost.",
    )
    check(
        not free(compact + masks([(4, 5, 6)])),
        "An edge disjoint from the exceptional system fails to give a forbidden union.",
    )
    for n in range(5, 41):
        full, rem = divmod(n, 5)
        triples = [(5 * j, 5 * j + 1, 5 * j + i) for j in range(full) for i in (2, 3, 4)]
        if rem == 4:
            triples.extend((5 * full, 5 * full + 1, 5 * full + i) for i in (2, 3))
        sharp = masks(triples)
        check(
            free(sharp) and len(sharp) - len(linearize(n, sharp)) == deletion_bound(n),
            "A sharp deletion example fails to attain the prescribed bound.",
        )
    systems = [(n, family) for n, family in examples.items()]
    systems += [(33, rs), (8, []), (13, [(0, 1, 2), (0, 1, 3), (4, 5, 6)])]
    seventeen = [
        (0, 1, 4),
        (0, 3, 13),
        (0, 6, 12),
        (1, 2, 5),
        (1, 8, 14),
        (1, 13, 15),
        (2, 3, 6),
        (2, 4, 16),
        (2, 7, 10),
        (3, 8, 11),
        (3, 10, 14),
        (4, 8, 9),
        (4, 11, 12),
        (5, 6, 9),
        (5, 7, 11),
        (5, 12, 14),
        (6, 15, 16),
        (7, 8, 15),
        (9, 10, 13),
        (10, 12, 15),
        (11, 13, 16),
    ]
    eighteen = seventeen + [(0, 7, 17), (9, 16, 17)]
    systems.extend([(17, seventeen), (18, eighteen)])
    fixed = {16: examples[15], 17: seventeen, 18: eighteen}
    fixed[19] = fixed[20] = fixed[18]
    for n, words in INTERVAL_EXAMPLES.items():
        fixed[n] = [tuple(int(char, 36) for char in word) for word in words.split()]
    lower_endpoints = [18, 21, 23, 23, 23, 24, 26, 28, 31, 34]
    for n, endpoint in zip(range(16, 26), lower_endpoints, strict=True):
        family = fixed[n]
        check(len(family) == endpoint, f"The printed witness on {n} points has the wrong size.")
        check(
            all(len(e) == len(set(e)) == 3 and 0 <= min(e) <= max(e) < n for e in family),
            f"The printed witness on {n} points contains an invalid triple.",
        )
        check(
            linear(masks(family)) and free(masks(family)),
            f"The printed witness on {n} points fails a pair or four-edge test.",
        )
    systems.extend((n, fixed[n]) for n in INTERVAL_EXAMPLES)
    for n in range(7, 26):
        for require_linear in (False, True):
            es = greedy(n, require_linear, 7400 + 2 * n + require_linear)
            check(
                free(es) and (not require_linear or linear(es)),
                "A greedy test family fails its required configuration checks.",
            )
            systems.append((n, tuple_edges(n, linearize(n, es))))
        if n >= 13:
            cyclic = [tuple(sorted((i, (i + 1) % n, (i + 4) % n))) for i in range(n)]
            systems.append((n, cyclic))
    for n, family in systems:
        es = masks(family)
        if not linear(es):
            check(free(es), "A nonlinear test family contains a forbidden configuration.")
            family = tuple_edges(n, linearize(n, es))
        graph_checks(n, family, [(0,), (0, 1, 0, n - 1), tuple(range(n))])
    lower = [
        max(len(f) for v, f in systems if v <= n and linear(masks(f))) for n in range(16, 26)
    ]
    check(
        all(a >= b for a, b in zip(lower, lower_endpoints, strict=True)),
        "A certified lower endpoint exceeds the size of every available witness.",
    )
    print("Local and partition identities checked on", len(systems), "finite systems.")
    print("PASS")


if __name__ == "__main__":
    main()
