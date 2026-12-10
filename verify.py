#!/usr/bin/env python3
"""Finite configurations and exact arithmetic for the Brown-Erdos-Sos (k+3,k)-problem."""

import argparse
from collections import Counter, defaultdict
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
        tuple(index[mask(p[v] for v in e)] for e in triples)
        for p in permutations(range(7))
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
        check(
            signature not in incidence_types, "The catalogue repeats an incidence type."
        )
        incidence_types.add(signature)
        stabilizer = signatures.count(signature) * prod(
            factorial(count) for count in Counter(signature).values()
        )
        check(
            len(orbit) * stabilizer == factorial(7),
            "The stabilizer gives a wrong orbit size.",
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
            all(max(e) < n for e in family)
            and linear(masks(family))
            and free(masks(family)),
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
            free(base),
            "The incidence dual of a simple cubic graph fails the four-edge test.",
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
    check(
        12 * 9 // 9 == 12,
        "The deletion recurrence gives a wrong bound on twelve points.",
    )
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
    check(
        [general[n] for n in range(7, 16)] == [3, 4, 6, 7, 9, 12, 13, 15, 18],
        "The finite upper bounds disagree with the exact values.",
    )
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
        [linear_bounds[n] for n in range(16, 26)]
        == [19, 22, 25, 27, 30, 35, 36, 40, 45, 46],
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
    return [
        (x, n + (x + d) % n, 2 * n + (x + 2 * d) % n) for x in range(n) for d in steps
    ]


def designs():
    fano = sorted(
        {tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 8), 2)}
    )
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
        group = [
            (x, n + y, 2 * n + (x + y) % n) for x, y in product(range(n), repeat=2)
        ]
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
    print(
        "Steiner, anti-Pasch, group-table and arithmetic-progression controls passed."
    )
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
            3 * common[a][b] <= raw[a] + raw[b],
            "The off-diagonal two-link inequality fails.",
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
            check(
                len(pair) == 2, "A root projection does not have two outside endpoints."
            )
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
            3 * sum(raw[x] // 2 for x in edge)
            == 2 * n + 3 - 2 * zero - sum(single.values()),
            "The projected component counts fail the single-triple identity.",
        )
        for x, y, k in permutations(edge):
            q_at[x, y] = single[k]
            check(
                4 * common[x][y]
                == raw[x]
                + raw[y]
                - raw[k]
                + 2
                + 2 * (single[k] - single[x] - single[y]),
                "The common-neighbor identity on a shadow edge fails.",
            )
    z, q = F(zeros, n**3), F(singles, n**3)
    check(
        2 * z + q + F(3, 4) * var == (2 + F(3, n)) * p / 6 - F(3, 4) * p * p,
        "The summed single-root identity fails.",
    )
    for c in range(n):
        link = [set(triple) - {c} for triple in edges if c in triple]
        for left, right in combinations(link, 2):
            check(
                sum(y in neighbors[x] for x in left for y in right) <= 1,
                "Two completion edges have two covered cross-pairs.",
            )
        induced_twice = sum(len(neighbors[i] & neighbors[c]) for i in neighbors[c])
        degree = len(link)
        check(
            induced_twice <= degree * degree + degree,
            "The triangle count at a root exceeds the neighborhood bound.",
        )
    # Each extra shadow triangle has exactly the three stated hyperedges
    # and six absent diagonals on the resulting six vertices.
    loose_triangles = 0
    for a, b, c in combinations(range(n), 3):
        if (
            b in neighbors[a]
            and c in neighbors[a]
            and c in neighbors[b]
            and third[a, b] != c
        ):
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
        loose_triangles
        == sum(popcount(a | b | c) == 6 for a, b, c in combinations(es, 3)),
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


def sharp_linearization_checks():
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
        triples = [
            (5 * j, 5 * j + 1, 5 * j + i) for j in range(full) for i in (2, 3, 4)
        ]
        if rem == 4:
            triples.extend((5 * full, 5 * full + 1, 5 * full + i) for i in (2, 3))
        sharp = masks(triples)
        check(
            free(sharp) and len(sharp) - len(linearize(n, sharp)) == deletion_bound(n),
            "A sharp deletion example fails to attain the prescribed bound.",
        )
        if rem == 0:
            check(
                3 * len(linearize(n, sharp)) == len(sharp),
                "The five-point blocks fail to attain the one-third factor.",
            )
    print("Sharp additive and multiplicative linearization examples passed.")


def shadow(n, edges):
    neighbors = [set() for _ in range(n)]
    partner = [{} for _ in range(n)]
    for edge in edges:
        for a, b, c in permutations(edge):
            check(b not in partner[a], "repeated pair in linear input")
            neighbors[a].add(b)
            partner[a][b] = c
    return neighbors, partner


def reciprocal_count(partner, neighbors):
    bad = 0
    for mates in partner:
        for i, j in mates.items():
            for u, v in mates.items():
                if u != i and u != j and v in neighbors[i] and j in neighbors[u]:
                    bad += 1
    return bad


def partition_energy(n, neighbors):
    coarse = [(v in neighbors[0], v % 2) for v in range(n)]
    fine = [(coarse[v], v in neighbors[n - 1], v % 3) for v in range(n)]

    def means(labels):
        sizes = Counter(labels)
        totals = Counter((labels[x], labels[y]) for x in range(n) for y in neighbors[x])
        return {
            (a, b): F(totals[a, b], sizes[a] * sizes[b])
            for a, b in product(sizes, repeat=2)
        }

    coarse_mean, fine_mean = means(coarse), means(fine)
    sizes = Counter(fine)
    gain = change_sq = change_abs = witness = excess = high = retained = squares = F(0)
    theta = F(1, 1024)
    for (a, b), fine_value in fine_mean.items():
        weight = F(sizes[a] * sizes[b], n * n)
        coarse_value = coarse_mean[a[0], b[0]]
        delta = fine_value - coarse_value
        gain += weight * (fine_value**2 - coarse_value**2)
        change_sq += weight * delta**2
        change_abs += weight * abs(delta)
        if a[2] == 0 and b[1]:
            witness += weight * delta
        excess += weight * max(coarse_value - F(1, 2), 0)
    coarse_sizes = Counter(coarse)
    for a, size in coarse_sizes.items():
        beta = F(
            sum(
                t
                for b, t in coarse_sizes.items()
                if coarse_mean[a, b] > F(1, 2) + theta
            ),
            n,
        )
        mass = F(size, n)
        high += mass * beta
        if mass >= theta / len(coarse_sizes):
            retained += mass * beta
            squares += mass * beta * beta
    check(
        gain == change_sq and gain >= change_abs**2 and gain >= witness**2,
        "nested partition energy and discrepancy",
    )
    check(
        excess <= theta + high / 2
        and retained >= high - theta
        and squares >= retained**2,
        "retained density rectangles",
    )


def rectangle_checks(n, neighbors, partner, bad):
    # Weights are integer multiples of 1/4, allowing split vertex atoms.
    # All sums here are unnormalized. U is measured in units of 1/4 as well.
    test_sets = [
        ([4] * n, [4] * n),
        ([4 * (i % 2 == 0) for i in range(n)], [4 * (j % 3 != 0) for j in range(n)]),
        ([(3 * i + 1) % 5 for i in range(n)], [(2 * j + 3) % 5 for j in range(n)]),
    ]
    for left, right in test_sets:
        cells = [[left[i] * right[j] for j in range(n)] for i in range(n)]
        covered = [[0] * n for _ in range(n)]
        sizes, cross = [], 0
        for mates in partner:
            weights = {i: cells[i][j] for i, j in mates.items() if cells[i][j]}
            size = sum(weights.values())
            sizes.append(size)
            inner = diagonals = faults = 0
            for i, wi in weights.items():
                for u, wu in weights.items():
                    j, v = mates[i], mates[u]
                    term = wi * wu
                    covered[i][v] += term
                    inner += term * (v in neighbors[i])
                    if u in (i, j):
                        diagonals += term
                    elif v in neighbors[i] and j in neighbors[u]:
                        faults += term
            check(2 * inner <= size**2 + diagonals + faults, "paired cross entries")
            check(diagonals <= 32 * size, "two orientations of the same edge")
            cross += 2 * inner - size**2
        mass = sum(cells[i][j] for i in range(n) for j in neighbors[i])
        check(mass == sum(sizes), "rectangle mass from proper colors")
        check(mass**2 <= n * sum(x * x for x in sizes), "rectangle Jensen")
        check(cross <= 32 * mass + 256 * bad, "reciprocal and diagonal error")
        for i, j in product(range(n), repeat=2):
            check(covered[i][j] <= 4 * sum(left) * cells[i][j], "color overlap")
        # Direct finite form, with the actual signed cut-error sum in place
        # of its uniform cut norm upper bound. U need not be a shadow.
        d4 = 3
        deficit = signed_error = 0
        for i, j in product(range(n), repeat=2):
            u4 = (i + j) % 5
            deficit += max(d4 - u4, 0) * cells[i][j]
            signed_error += (u4 - 4 * (j in neighbors[i])) * covered[i][j]
        check(
            (d4 - 2) * mass**2
            <= n * (4 * sum(left) * deficit + signed_error + 64 * mass + 512 * bad),
            "rectangle transfer",
        )


def local_checks(n, edges, neighbors, partner):
    p = F(6 * len(edges), n * n)
    h = [F(len(ns), n) for ns in neighbors]
    h2 = sum(x * x for x in h) / n
    common = [[len(a & b) for b in neighbors] for a in neighbors]
    triangle = F(sum(common[i][j] for i in range(n) for j in neighbors[i]), n**3)
    singles_total = signed_q = 0
    for e in edges:
        root = set(e)
        q = {}
        for i in e:
            q[i] = sum(
                1
                for f in edges
                if set(f) & root == {i}
                and all(len(neighbors[v] & root) == 1 for v in set(f) - {i})
            )
        singles_total += sum(q.values())
        alpha = {(i, j): F(1 + (i + j) % 5, 5) for i, j in permutations(e, 2)}
        weighted_pairs = weighted_roots = 0
        for i, j, k in permutations(e):
            b = (h[i] + h[j]) / 4 - F(common[i][j], n)
            check(b == h[k] / 4 + F(q[i] + q[j] - q[k] - 1, 2 * n), "signed edge count")
            weighted_pairs += alpha[i, j] * (2 * n * (b - h[k] / 4) + 1)
            weighted_roots += q[k] * (alpha[i, k] + alpha[j, k] - alpha[i, j])
            check(
                4 * common[i][j] <= len(neighbors[i]) + len(neighbors[j]),
                "edge two-link bound",
            )
            signed_q += q[i] + q[j] - q[k]
            centers = (neighbors[i] & neighbors[j]) - {k}
            endpoints = set()
            for c in centers:
                y, z = partner[j][c], partner[i][c]
                check(
                    neighbors[y] & root == {j} and neighbors[z] & root == {i},
                    "forced endpoints of a centered path",
                )
                check(
                    z not in neighbors[y] and not ({y, z} & endpoints),
                    "matched missing pair per center",
                )
                endpoints.update([y, z])
        check(weighted_pairs == weighted_roots, "three distinct pair weights")
    check(signed_q == 2 * singles_total, "unweighted q bonus")
    check(
        triangle == h2 / 4 + p / (2 * n) - F(singles_total, n**3), "triangle identity"
    )
    for x, y in product(range(n), repeat=2):
        if y in neighbors[x]:
            continue
        delta = 0
        for a, b in [(x, y), (y, x)]:
            for e in edges:
                if a in e:
                    hits = len((set(e) - {a}) & neighbors[b])
                    delta += int(hits == 0) - int(hits == 2)
        check(
            2 * n * ((h[x] + h[y]) / 4 - F(common[x][y], n)) == delta,
            "exact missing-pair count",
        )
    # The cut-limit ceiling is asymptotic. Test Goodman's identity on a
    # bounded kernel U=A/2; equality/near-extremal kernels are checked below.
    slack = sum(
        len((set(range(n)) - neighbors[i]) - neighbors[j])
        for i in range(n)
        for j in neighbors[i]
    )
    check(triangle - 2 * h2 + p == F(slack, n**3), "weighted Goodman identity")
    fourth_walks = sum(common[i][j] ** 2 for i, j in product(range(n), repeat=2))
    check(
        fourth_walks
        == sum(
            common[i][j] for v in range(n) for i in neighbors[v] for j in neighbors[v]
        ),
        "four-cycle trace",
    )


def free_k(k, edges):
    return all(popcount(union(s)) > k + 3 for s in combinations(edges, k))


def union(items):
    total = 0
    for item in items:
        total |= item
    return total


def projected_components(n, edges, e):
    # Parallel projected edges retain distinct hyperedge labels.
    incidence = defaultdict(list)
    for f in edges:
        if popcount(f & e) == 1:
            for x in range(n):
                if (f & ~e) >> x & 1:
                    incidence[x].append(f)
    unseen = {x for x in range(n) if not (e >> x & 1)}
    while unseen:
        start = unseen.pop()
        points, labels = {start}, set()
        stack = [start]
        while stack:
            for f in incidence[stack.pop()]:
                if f in labels:
                    continue
                labels.add(f)
                for v in range(n):
                    if (f & ~e) >> v & 1 and v in unseen:
                        unseen.remove(v)
                        points.add(v)
                        stack.append(v)
        yield frozenset(points), frozenset(labels)


def flag_closure(edges, root, vertex):
    """Close a root and an outside vertex under completing any covered pair."""
    reached = root | (1 << vertex)
    while True:
        enlarged = reached | union(f for f in edges if popcount(f & reached) >= 2)
        if enlarged == reached:
            return reached
        reached = enlarged


def rooted_checks(n, family, k, check_freeness=True):
    edges = masks(family)
    if check_freeness:
        check(free_k(k, edges), "The input contains a forbidden k-edge family.")
    r = k - 1
    small = cyclic = full = nonperfect = projected = simple_count = 0
    flag_owner = {}
    full_roots = defaultdict(set)
    charged = Counter()
    good_fours = Counter()
    degree = [sum((e >> x) & 1 for e in edges) for x in range(n)]
    deficient = set()
    for e in edges:
        cyclic_edges = 0
        at_root = 0
        for points, labels in projected_components(n, edges, e):
            v, t = len(points), len(labels)
            check(t <= r - 1 and v <= t + 1, "connected projection size")
            at_root += t
            if v <= t:
                cyclic += v
                cyclic_edges += t
            elif v < r:
                small += v
            if v <= t or v < r:
                deficient.update((e, x) for x in points)
                continue
            full += 1
            cluster = labels | {e}
            full_roots[cluster].add(e)
            support = union(cluster)
            check(popcount(support) == r + 3 and len(cluster) == r, "full rooted tree")
            check(
                all(f in cluster or popcount(f & support) <= 1 for f in edges),
                "sealed full configuration",
            )
            poor_roots = [
                f for f in cluster if any(popcount(f & g) != 1 for g in cluster - {f})
            ]
            if not poor_roots:
                check(k < 6, "intersecting linear configuration on r+3 points")
                if k == 5:
                    degrees = [sum((g >> x) & 1 for g in cluster) for x in range(n)]
                    check(degrees.count(3) == 1, "sail apex")
                    per_point = [sum((g >> x) & 1 for g in labels) for x in points]
                    apex = degrees.index(3)
                    expected = [1, 1, 2, 2] if e & (1 << apex) else [1, 1, 1, 3]
                    check(sorted(per_point) == expected, "star or path at a sail root")
                    good_fours[tuple(sorted(cluster))] += sum(
                        comb(i, 2) for i in per_point
                    )
                continue
            nonperfect += 1
            check(len(poor_roots) >= 2, "two incompatible roots")
            for f in poor_roots:
                for x in range(n):
                    if not ((e & ~f) >> x & 1):
                        continue
                    key = (f, x)
                    if key in flag_owner:
                        check(
                            flag_owner[key] == cluster,
                            "unique closure charged at a flag",
                        )
                    else:
                        check(
                            flag_closure(edges, f, x) == support,
                            "closure reconstruction",
                        )
                        flag_owner[key] = cluster
                    charged[key] += 1
        projected += at_root
        check(cyclic_edges <= r - 1, "cyclic component budget")
        incidence_count = sum(degree[x] - 1 for x in range(n) if (e >> x) & 1)
        check(
            0 <= incidence_count - at_root <= 6 * (k - 2), "nonlinear root correction"
        )
        simple_count += incidence_count
    check(set(charged) <= deficient, "charges land outside full trees")
    check(max(charged.values(), default=0) <= 3, "at most three charges per flag")
    check(
        4 * nonperfect <= sum(charged.values()) <= 3 * (small + cyclic),
        "global re-rooting charge",
    )
    check(
        r * full + small + cyclic == (n - 3) * len(edges), "coverage of the root flags"
    )
    check(cyclic <= (r - 1) * len(edges), "cyclic vertices")
    check(
        simple_count == sum(d * d for d in degree) - 3 * len(edges), "degree summation"
    )
    check(
        all(total == 9 for total in good_fours.values()), "four re-rootings of a sail"
    )
    check(
        projected
        <= F(r - 1, r) * ((n - 3) * len(edges) - cyclic)
        - F(small, r * (r - 1))
        + (r - 1) * len(edges),
        "forest deficit",
    )
    if k >= 6:
        check(full == nonperfect, "absence of perfect full trees")
        seen_flags = set()
        for cluster, roots in full_roots.items():
            u = len(roots)
            check(1 <= u <= 3, "at most three full roots")
            for f in cluster - roots:
                xs = union(roots) & ~f
                check(
                    popcount(xs) >= u + 1,
                    "distinct initiating vertices at a nonfull root",
                )
                for x in range(n):
                    if not (xs >> x & 1):
                        continue
                    key = (f, x)
                    check(
                        key in deficient and key not in seen_flags,
                        "disjoint closure flags",
                    )
                    check(
                        flag_closure(edges, f, x) == union(cluster),
                        "A generating flag fails to recover its full family.",
                    )
                    seen_flags.add(key)
            check(3 * (r - u) * (u + 1) >= 4 * (r - 3) * u, "local flag ratio")
        check(3 * len(seen_flags) >= 4 * (r - 3) * full, "distinct nonfull flags")
        check(
            (7 * r - 12) * (small + cyclic) >= 4 * (r - 3) * (n - 3) * len(edges),
            "higher-k improvement",
        )
    if k == 5 and linear(edges):
        ns, partners = shadow(n, family)
        bad = reciprocal_count(partners, ns)
        # Each reciprocal is witnessed by a full nonperfect tree or Pasch
        # component at its first edge. At most 12 orientations per component.
        check(
            bad <= 12 * (nonperfect + cyclic), "opposite-pair exceptions for five edges"
        )
        check(
            small + cyclic + r * nonperfect <= 4 * (small + cyclic),
            "flags outside sail components",
        )
        check(
            (n - 3) * len(edges) - 16 * len(good_fours)
            == small + cyclic + 4 * nonperfect,
            "exact coverage by sail flags",
        )
        degree_pairs = sum(
            comb(len(ns[v] & set(e)), 2) for e in family for v in range(n) if v not in e
        )
        tri_numer = sum(len(ns[i] & ns[j]) for i in range(n) for j in ns[i])
        check(
            tri_numer == 6 * len(edges) + 2 * degree_pairs,
            "triangle flags at five edges",
        )
        check(
            0
            <= degree_pairs - 9 * len(good_fours)
            <= 3 * (small + cyclic + r * nonperfect),
            "sail triangle residual",
        )
    return full, nonperfect, len(good_fours)


def has_forbidden(k, edges, required=0):
    """Find k edges on at most k+3 vertices, optionally with one edge preselected."""

    def extend(start, need, support):
        if need == 0:
            return True
        for i in range(start, len(edges) - need + 1):
            enlarged = support | edges[i]
            if popcount(enlarged) <= k + 3 and extend(i + 1, need - 1, enlarged):
                return True
        return False

    return extend(0, k - int(bool(required)), required)


def free_subsystem(n, family, k):
    kept = []
    for f in masks(family):
        if not has_forbidden(k, kept, f):
            kept.append(f)
    check(
        not has_forbidden(k, kept), "forbidden configuration in the selected subsystem"
    )
    return tuple_edges(n, kept)


def diamond_checks(n, family):
    edges = masks(family)
    unused = set(edges)
    diamonds = []
    for a, b in combinations(edges, 2):
        if a in unused and b in unused and popcount(a & b) == 2:
            unused.difference_update([a, b])
            diamonds.append((a | b, a, b))
    check(linear(unused), "maximal disjoint diamond collection")
    pairs = Counter()
    selected = []
    for block, a, b in diamonds:
        for i, j in combinations(range(n), 2):
            if block >> i & block >> j & 1:
                pairs[i, j] += 1
        if all(popcount(block & other) <= 1 for other, _, _ in selected):
            selected.append((block, a, b))
    check(
        max(pairs.values(), default=0) <= 2, "diamond support pair occurs at most twice"
    )
    check(len(diamonds) <= 7 * len(selected), "linear four-block extraction")
    check(
        all(
            popcount(a | b | c) > 6
            for a, b, c in combinations([a for _, a, _ in selected], 3)
        ),
        "triangle-removal input has no loose triangle",
    )
    return len(diamonds)


def weighted_graphon(atoms, matrix):
    n = len(atoms)
    check(sum(atoms) == 1 and all(v >= 0 for v in atoms), "graphon weights")
    check(
        all(
            0 <= matrix[i][j] <= F(1, 2) and matrix[i][j] == matrix[j][i]
            for i, j in product(range(n), repeat=2)
        ),
        "half-bounded graphon",
    )
    h = [sum(w * u for w, u in zip(atoms, row)) for row in matrix]
    p = sum(w * x for w, x in zip(atoms, h))
    h2 = sum(w * x * x for w, x in zip(atoms, h))
    t = slack = 0
    for i, j, k in product(range(n), repeat=3):
        weight = atoms[i] * atoms[j] * atoms[k] * matrix[i][j]
        a, b = matrix[i][k], matrix[j][k]
        t += weight * a * b
        slack += weight * (F(1, 2) - a) * (F(1, 2) - b)
    check(t - h2 + p / 4 == slack >= 0, "scaled Goodman inequality")
    check(h2 >= p * p, "degree convexity")
    for j in (2, 3, 4):
        moment = sum(
            atoms[x] * atoms[y] * matrix[x][y] ** j
            for x, y in product(range(n), repeat=2)
        )
        check(moment <= p / 2 ** (j - 1), "block kernel moment")
    return p, h2, t


def three_atom_equality_check():
    """Exhaust kernels on three equal atoms with entries 0, 1/4 or 1/2."""
    maximizers = []
    pairs = [(i, j) for i in range(3) for j in range(i, 3)]
    for entries in product(range(3), repeat=len(pairs)):
        matrix = [[0] * 3 for _ in range(3)]
        for (i, j), value in zip(pairs, entries, strict=True):
            matrix[i][j] = matrix[j][i] = value
        row_sums = [sum(row) for row in matrix]
        if sum(row_sums) != 12:  # integral of W = 12 / (4 * 9)
            continue
        triangles = sum(
            matrix[i][j] * matrix[j][k] * matrix[k][i]
            for i, j, k in product(range(3), repeat=3)
        )
        # Both t(W) and the upper bound (integral of h^2)/4 have denominator 12^3.
        if triangles <= sum(s * s for s in row_sums):
            maximizers.append(matrix)
    check(
        maximizers == [[[0, 2, 2], [2, 0, 2], [2, 2, 0]]],
        "The three-atom equality test gives an unexpected kernel.",
    )


def certificates():
    b = F(1, 2)
    three_atom_equality_check()
    three = [[b * int(i != j) for j in range(3)] for i in range(3)]
    check(
        weighted_graphon([F(1, 3)] * 3, three) == (F(1, 3), F(1, 9), F(1, 36)),
        "tripartite equality in the analytic relaxation",
    )
    check(
        weighted_graphon([F(1)], [[b]]) == (b, b * b, b**3), "constant five-edge limit"
    )
    rng = Random(523)
    for _ in range(100):
        atoms = [rng.randrange(1, 9) for i in range(4)]
        weights = [F(a, sum(atoms)) for a in atoms]
        mat = [[F(0)] * 4 for i in atoms]
        for i in range(4):
            for j in range(i + 1):
                mat[i][j] = mat[j][i] = F(rng.randrange(9), 16)
        weighted_graphon(weights, mat)
    a = F(2, 5)
    for p in [F(i, 90) for i in range(61)] + [F(1, 3)]:
        M = 2 * p / 3
        s2 = M - 2 * a * p + a * a
        check(
            (p - a) ** 2 <= s2 <= min(a, 1 - a) ** 2, "two-moment extremizers in [0,1]"
        )
    for M in [F(2, 9), F(19, 90)]:
        p = F(1, 3)
        s2 = M - 2 * a * p + a * a
        scale = 10**14
        low = isqrt(s2.numerator * scale**2 // s2.denominator)
        lo, hi = F(low, scale), F(low + 1, scale)
        check(
            lo * lo <= s2 < hi * hi and (p - a) ** 2 <= s2,
            "two-atom radical certificate",
        )
        lower, upper = ((1 + p / 2 - F(5, 2) * u) / 2 for u in (hi, lo))
        expected = F(158415, 10**6) if M == F(2, 9) else F(179360, 10**6)
        check(expected < lower <= upper < expected + F(1, 10**6), "sharp moment value")
    for s in (F(1, 4), F(1, 3), F(2, 5)):
        for u in [F(i, 90) for i in range(91)] + [a - s, a + s]:
            dual = ((u - a) ** 2 + s * s) / (2 * s)
            check(
                dual - abs(u - a) == (abs(u - a) - s) ** 2 / (2 * s),
                "quadratic dual identity",
            )
            check(
                (1 + u / 2 - F(5, 2) * dual) / 2 <= min(3 * u / 2, 1 - u),
                "quadratic minorant",
            )
    check(F(1, 18) / F(2, 27) == F(3, 4), "comparison for k=4")
    for r in range(5, 151):
        gs = F(r - 1, 9 * r)
        improved = gs - F(4 * (r - 3), 9 * r * (r - 1) * (7 * r - 12))
        per_tree = min(F((r - u) * (u + 1), u) for u in (1, 2, 3))
        deficit = per_tree / (r + per_tree)
        check(
            improved == (F(r - 1, r) - deficit / (r * (r - 1))) / 9,
            "The charge on nonfull flags gives a different coefficient.",
        )
        check(0 < improved < gs < F(2, 15), "higher-k comparison")
        if r == 5:
            check(improved == F(2, 23), "six-edge constant")
        else:
            check(
                comb(r, 2) > F(3, 2) * (2 * r - 3), "intersecting triples obstruction"
            )
    check(F(3, 16) * b == F(3, 32) < b**3, "sail triangle contradiction")
    theta = F(1, 2**10)
    eta = theta**3 / 16
    check(eta**-2 == 2**68 and 256 * theta**-8 == 2**88, "multilevel energy budget")
    for K in [1, 4, 16, 257, 2**12]:
        g = theta**4 / (16 * K * K)
        eps = theta**4 / (512 * K * K)
        check(
            g**-2 == 2**88 * K**4 and eps == F(1, 2**49 * K * K), "symbolic recurrence"
        )
        check(
            F(27, 4) * eps <= g and F(1, 8) - (F(3, 32) + 36 * eps) > F(1, 64),
            "reciprocal budget and triangle cut discrepancy",
        )
        check(
            F(1, 256) - eps > 2 * theta and F(1, 64) / 3 > F(1, 256),
            "initial coarse partition",
        )
        check(
            eta + (g + F(27, 4) * eps) * K * K / theta
            <= 3 * theta**3 / 16
            < theta**3 / 4,
            "five-edge quantitative contradiction",
        )
    check(
        F(4, 7) / 6 == F(2, 21) and F(1, 2) / 6 == F(1, 12), "literature normalization"
    )
    p, D, z = F(2, 5), F(1, 5), F(1, 150)
    atoms = [F(2, 25), F(18, 25)]
    check(
        sum(atoms) / 2 == p and sum(u * u for u in atoms) / 2 <= 2 * p / 3,
        "two-point moment constraints",
    )
    check(
        sum(min(3 * u / 2, 1 - u) for u in atoms) / 2 == D, "two-point tent expectation"
    )
    check(
        2 * z == p / 3 - 3 * p * p / 4 and p * D / 4 == 3 * z and 0 <= D <= 3 * p / 2,
        "scalar feasibility at density 2/5",
    )
    p = F(1, 3)
    check(
        2 * F(1, 72) == p / 3 - 3 * p * p / 4 and p * F(1, 5) / 4 <= 3 * F(1, 72),
        "scalar feasibility at density 1/3",
    )
    three_point_law = [(F(0), F(9, 20)), (F(1, 3), F(1, 10)), (F(2, 3), F(9, 20))]
    check(
        sum(u * w for u, w in three_point_law) == p
        and sum(u * u * w for u, w in three_point_law) == F(19, 90)
        and sum(w * min(3 * u / 2, 1 - u) for u, w in three_point_law) == F(1, 5),
        "three-point tent moments",
    )
    for j in (2, 3, 4):
        for u in [F(i, 90) for i in range(91)]:
            check(
                u**j <= F(1, 2) ** (j - 1) * u + j * max(u - F(1, 2), 0),
                "fixed-block moment transfer",
            )
    print("Scalar extremizers, constants, and 102 bounded graphons passed.")


def full_tree_templates():
    trees = [
        [(0, 1), (1, 2), (2, 3), (3, 4)],
        [(0, 1), (0, 2), (0, 3), (0, 4)],
        [(0, 1), (0, 2), (0, 3), (3, 4)],
    ]
    ratios = []
    # Every tree on five points is a path, a star, or the degree-three tree.
    for tree in trees:
        for colors in product(range(3), repeat=4):
            family = [(0, 1, 2)] + [
                (c, a + 3, b + 3) for c, (a, b) in zip(colors, tree)
            ]
            rooted_checks(8, family, 6)
            es = masks(family)
            full_flags = set()
            deficient_generators = set()
            for e in es:
                for pts, labels in projected_components(8, es, e):
                    for x in pts:
                        support = flag_closure(es, e, x)
                        if popcount(support) == 8:
                            if len(pts) == 5 and len(labels) == 4:
                                full_flags.add((e, x))
                            else:
                                deficient_generators.add((e, x))
            ratios.append(F(len(deficient_generators), len(full_flags)))
            if tree == trees[0] and colors == (0, 1, 0, 1):
                expected_roots = set(masks([(0, 1, 2), (1, 4, 5), (0, 5, 6)]))
                expected_flags = {(mask((0, 3, 4)), x) for x in (1, 2, 5, 6)}
                expected_flags.update((mask((1, 6, 7)), x) for x in (0, 2, 4, 5))
                check(
                    {e for e, x in full_flags} == expected_roots
                    and len(full_flags) == 15,
                    "The eight-point example has different full roots or full flags.",
                )
                check(
                    deficient_generators == expected_flags,
                    "The eight-point example has different generating flags.",
                )
    check(
        len(ratios) == 243 and min(ratios) == F(8, 15),
        "exact full-tree flag ratio for k=6",
    )
    print("All 243 rooted six-edge-problem tree templates passed.")


def examples():
    base = small_extrema()
    finite_upper_bounds(base)
    rs = designs()
    families = list(base.items())
    families += [(33, rs), (8, []), (13, [(0, 1, 2), (0, 1, 3), (4, 5, 6)])]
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
    families += [(17, seventeen), (18, eighteen)]
    originals = []
    for n in range(7, 26):
        for lin in (False, True):
            es = greedy(n, lin, 7400 + 2 * n + lin)
            check(free(es) and (not lin or linear(es)), "Inadmissible greedy family.")
            originals.append((n, tuple_edges(n, es)))
            families.append((n, tuple_edges(n, linearize(n, es))))
        if n >= 13:
            families.append(
                (n, [tuple(sorted((i, (i + 1) % n, (i + 4) % n))) for i in range(n)])
            )

    fixed = {16: base[15], 17: seventeen, 18: eighteen}
    fixed[19] = fixed[20] = fixed[18]
    for n, words in INTERVAL_EXAMPLES.items():
        fixed[n] = [tuple(int(char, 36) for char in word) for word in words.split()]
    sizes = [18, 21, 23, 23, 23, 24, 26, 28, 31, 34]
    for n, endpoint in zip(range(16, 26), sizes, strict=True):
        witness = fixed[n]
        check(len(witness) == endpoint, f"Incorrect size of the witness on {n} points.")
        check(
            all(len(set(e)) == 3 and 0 <= min(e) <= max(e) < n for e in witness),
            f"Invalid vertex in the witness on {n} points.",
        )
        check(
            linear(masks(witness)) and free(masks(witness)),
            f"The witness on {n} points fails the linearity or four-edge condition.",
        )
    families.extend((n, fixed[n]) for n in INTERVAL_EXAMPLES)

    cross = [(0, 1, 2), (1, 3, 4), (0, 3, 5), (1, 6, 7), (0, 6, 8), (4, 6, 9)]
    check(free(masks(cross)), "cross-center witness")
    two_paths = [
        (0, 2, 3),
        (1, 3, 4),
        (0, 4, 5),
        (0, 6, 7),
        (1, 7, 8),
        (0, 8, 9),
        (2, 6, 10),
    ]
    check(free(masks(two_paths)), "cross-edge between two three-edge paths")
    families.extend([(10, cross), (11, two_paths)])
    for size in (5, 7, 9, 11):
        for steps in [(0,), (0, 1), (0, 1, 3)]:
            if size == 5 and len(steps) == 3:
                continue
            fam = cayley(size, steps)
            check(free(masks(fam)), "finite progression-free family")
            families.append((3 * size, fam))
    rs_neighbors, _ = shadow(33, rs)
    check(
        F(sum(11 <= y < 22 for x in range(11) for y in rs_neighbors[x]), 121)
        == F(4, 11)
        and F(6 * len(rs), 33**2) == F(8, 33)
        and all(max(e) >= 22 for e in rs),
        "dense pair with every completion outside",
    )
    # Include free subsystems of the two rejected Steiner parents.
    fano = sorted(
        {
            tuple(sorted((x - 1, y - 1, (x ^ y) - 1)))
            for x, y in combinations(range(1, 8), 2)
        }
    )
    affine = sorted(
        {
            tuple(sorted((3 * a + b, 3 * c + d, 3 * ((-a - c) % 3) + (-b - d) % 3)))
            for (a, b), (c, d) in combinations(product(range(3), repeat=2), 2)
        }
    )
    for n, parent in [(7, fano), (9, affine)]:
        check(
            linear(masks(parent)) and not free(masks(parent)),
            "Steiner negative control",
        )
        for seed in range(3):
            candidate = parent[:]
            Random(140 + seed).shuffle(candidate)
            families.append((n, free_subsystem(n, candidate, 4)))
    return families, originals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--catalog",
        action="store_true",
        help="print the representative and orbit size of each forbidden type",
    )
    args = parser.parse_args()
    orbit_check(args.catalog)
    sharp_linearization_checks()
    certificates()
    full_tree_templates()
    families, originals = examples()
    distinct = set()
    for n, family in families:
        es = masks(family)
        check(free(es), "four-edge finite input")
        if not linear(es):
            family = tuple_edges(n, linearize(n, es))
        ns, partner = shadow(n, family)
        distinct.add((n, tuple(sorted(masks(family)))))
        check(reciprocal_count(partner, ns) == 0, "rainbow opposite pairs")
        graph_checks(n, family, [(0,), (0, 1, 0, n - 1), tuple(range(n))])
        local_checks(n, family, ns, partner)
        rectangle_checks(n, ns, partner, 0)
        partition_energy(n, ns)
    check(len(distinct) >= 83, "Too few distinct labelled linear systems.")
    print(
        "Four-edge checks:",
        len(families),
        "families;",
        len(distinct),
        "distinct labeled linear systems.",
    )
    tests = Counter()
    nonperfect = Counter()
    diamonds = sails = exceptional = 0
    sail = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5)]
    pasch = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]
    minus_edge = [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 6)]
    special = [
        (7, sail),
        (6, pasch),
        (7, minus_edge),
        (10, [(0, 1, 2), (0, 1, 3), (0, 4, 5), (0, 4, 6)]),
    ]
    # Take a maximal admissible subsystem for each value of k.
    for n, family in families + originals + special:
        for k in (5, 6, 7):
            sub = free_subsystem(n, family, k)
            _, bad, good = rooted_checks(n, sub, k, check_freeness=False)
            tests[k] += 1
            nonperfect[k] += bad
            if k == 5:
                sails += good
                diamonds += diamond_checks(n, sub)
                if linear(masks(sub)):
                    ns, partner = shadow(n, sub)
                    err = reciprocal_count(partner, ns)
                    exceptional += err
                    rectangle_checks(n, ns, partner, err)
                    partition_energy(n, ns)
    for k in range(5, 17):
        r = k - 1
        for colors in [[i % 3 for i in range(r - 1)], [0] * (r - 1)]:
            family = [(0, 1, 2)] + [(c, i + 3, i + 4) for i, c in enumerate(colors)]
            _, bad, _ = rooted_checks(r + 3, family, k)
            nonperfect[k] += bad
            tests[k] += 1
    check(
        sails > 0
        and exceptional > 0
        and diamonds > 0
        and all(nonperfect[k] > 0 for k in tests),
        "positive sail, diamond, reciprocal and re-rooting controls",
    )
    print("Higher-k projected counts:", dict(sorted(tests.items())))
    print(
        "Sails, counted oriented reciprocals and selected diamonds:",
        sails,
        exceptional,
        diamonds,
    )
    print("PASS")


if __name__ == "__main__":
    main()
