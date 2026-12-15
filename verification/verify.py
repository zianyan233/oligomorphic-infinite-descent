#!/usr/bin/env python3
"""Exact finite replay; the general argument is not bounded by these widths."""
from collections import defaultdict
from itertools import combinations, product


def subsets(s):
    for k in range(len(s) + 1):
        for t in combinations(s, k):
            yield frozenset(t)


def clean(v):
    return {a: c for a, c in v.items() if c}


def linear(*terms):
    v = defaultdict(int)
    for t, c in terms:
        for a, x in t.items():
            v[a] += c * x
    return clean(v)


def times(v, w):
    out = defaultdict(int)
    for a, c in v.items():
        for b, d in w.items():
            out[a | b] += c * d
    return clean(out)


def cube(blocks):
    unit = {frozenset(): 1}
    v = unit
    for a in blocks:
        v = times(v, linear(({a: 1}, 1), (unit, -1)))
    return v


def expect(v, hitset):
    return sum(c for a, c in v.items() if a.isdisjoint(hitset))


def require(assertion, context):
    if not assertion:
        raise AssertionError(context)


def encode_partition(atoms, k):
    for assignment in product(range(k + 1), repeat=len(atoms)):
        yield tuple(frozenset(x for x, v in zip(atoms, assignment) if v == j)
                    for j in range(1, k + 1))


def refine_prefixes(width, wanted, pattern):
    """Refine the cylinder list of one labelled cell to exactly wanted blocks."""
    pieces = [tuple((j >> bit) & 1 for bit in range(width))
              for j, label in enumerate(pattern) if label]
    while len(pieces) < wanted:
        p = pieces.pop()
        pieces.extend((p + (0,), p + (1,)))
    return pieces


def prefix_matching():
    checked = 0
    # Exhaust all two-coordinate clopen tuples whose two prefix atoms can
    # be split unevenly into four atoms on the other side.
    for left in product(range(4), repeat=2):
        for right in product(range(4), repeat=4):
            if set(left) != set(right):
                continue
            pairs = []
            for cell in set(left):
                m = max(left.count(cell), right.count(cell))
                A = refine_prefixes(1, m, [z == cell for z in left])
                B = refine_prefixes(2, m, [z == cell for z in right])
                pairs += [(p, q, cell) for p, q in zip(A, B)]
            for depth, coordinates, ordered in ((1, left, pairs),
                    (2, right, [(q, p, c) for p, q, c in pairs])):
                horizon = max(len(p) for p, _, _ in ordered)
                for w in product(range(2), repeat=horizon):
                    cover = [(p, c) for p, _, c in ordered if w[:len(p)] == p]
                    label = coordinates[sum(w[i] << i for i in range(depth))]
                    require(len(cover) == 1 and cover[0][1] == label,
                            ("prefix matching", left, right, w))
            checked += 1
    return checked


def main():
    checked = [0, 0, 0, 0]
    for n in range(1, 8):
        atoms = tuple(range(n))
        subsets_n = tuple(subsets(atoms))
        # Independent alternating-subset formula and evaluation matrix.
        for s in subsets_n:
            v = cube(tuple(frozenset((a,)) for a in s))
            require(v == {t: (-1)**(len(s) - len(t))
                          for t in subsets(tuple(sorted(s)))}, ("expansion", n, s))
            for e in subsets_n:
                expected = (-1)**len(s) if s <= e else 0
                require(expect(v, e) == expected, ("evaluation", n, s, e))
                checked[0] += 1
        for d in range(1, n + 1):
            support = tuple(frozenset((i,)) for i in range(d))
            witness = cube(support)
            E = frozenset(range(d))
            require(expect(witness, E) == (-1)**d, ("separator", n, d))
            require(all(expect(witness, T) == 0 for T in subsets_n if len(T) < d),
                    ("lower moments", n, d))
            checked[1] += 1
    for width in range(1, 6):
        atoms = tuple(range(width))
        for k in range(2, 5):
            for a, b, *tail in encode_partition(atoms, k):
                v = cube((a, b, *tail))
                require(v == linear((cube((a | b, *tail)), 1),
                                    (cube((a, *tail)), -1), (cube((b, *tail)), -1)),
                        ("merge", width, k, a, b, tail))
                # Split the first atom into two; the functional depends only on
                # which parent blocks the selected refined atoms meet.
                def lift(S):
                    return frozenset(j for i in S for j in
                                     ((0, 1) if i == 0 else (i + 1,)))
                E = frozenset(range(min(k, width + 1)))
                E0 = frozenset(max(0, i - 1) for i in E)
                v_refined = cube(tuple(lift(z) for z in (a, b, *tail)))
                require(v_refined == {lift(z): c for z, c in v.items()}
                        and expect(v_refined, E) == expect(v, E0),
                        ("refinement", width, k, a, b, tail))
                checked[2] += 1
                checked[3] += 1
    print(f"PASS: {checked[0]} integer evaluation identities; {checked[1]} strict-layer witnesses")
    print(f"PASS: {checked[2]} merge identities; {checked[3]} refinement checks")
    print(f"PASS: {prefix_matching()} complete labelled prefix matchings")
    print("PASS: all exact checks")


if __name__ == "__main__":
    main()
