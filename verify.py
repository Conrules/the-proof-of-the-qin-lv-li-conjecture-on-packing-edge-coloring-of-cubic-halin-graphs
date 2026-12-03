from itertools import combinations, permutations, product


# Each label is its distinguished color and the set of three incidences.
labels = [(a, frozenset(M)) for M in combinations(range(6), 3) for a in M]
idx = {L: i for i, L in enumerate(labels)}
glue = [[j for j, (b, N) in enumerate(labels)
         if a == b and (M & N) - {0} == ({a} - {0})]
        for a, M in labels]
masks = [sum(1 << j for j in J) for J in glue]
perms = [(0,) + p for p in permutations(range(1, 6))]
ren = [[idx[p[a], frozenset(p[t] for t in M)] for a, M in labels]
       for p in perms]
orbits, named, orbit = [], [], {}
for t in product(range(60), repeat=3):
    if t in orbit:
        continue
    i = len(orbits)
    orbits.append(t)
    x, y, z = t
    names = {(p[x], p[y], p[z]) for p in ren}
    named.append(names)
    orbit.update((u, i) for u in names)
assert len(orbits) == 2154


def leaf():
    return {orbit[idx[a, M], idx[b, M], idx[c, M]]
            for a, b, c in permutations(range(6), 3)
            for M in [frozenset((a, b, c))]}


def sides(S):
    L = [[0] * 60 for _ in labels]
    R = [[0] * 60 for _ in labels]
    for i in S:
        for x, y, z in named[i]:
            for p in glue[x]:
                L[p][y] |= masks[z]
                R[p][z] |= 1 << y
    return L, R


pairs = []
for c, M in labels:
    a, b = sorted(M - {c})
    pairs.append((idx[a, M], idx[b, M]))


def compose(L, R):
    S = set()
    for i, (r, y, z) in enumerate(orbits):
        a, b = pairs[r]
        if (L[a][y] & R[b][z]) or (L[b][y] & R[a][z]):
            S.add(i)
    return S


def closing():
    F, count = set(), 0
    for a, b, c in permutations(range(6), 3):
        for x, y, z in product(range(6), repeat=3):
            U, V, W = map(frozenset, ((a,c,x), (a,b,y), (b,c,z)))
            if min(map(len, (U,V,W))) < 3:
                continue
            if (idx[a,V] not in glue[idx[a,U]] or
                idx[b,W] not in glue[idx[b,V]] or
                idx[c,U] not in glue[idx[c,W]]):
                continue
            count += 1
            for t in product(glue[idx[x,U]], glue[idx[y,V]], glue[idx[z,W]]):
                F.add(orbit[t])
    assert count == 1500 and len(F) == 560
    return F


children = [None,(0,0),(0,1),(1,0),(1,1),(0,2),(0,3),(1,3),(2,0),
            (2,1),(2,3),(3,0),(0,6),(1,6),(2,6),(8,0),(8,1),(8,3),
            (0,12),(15,0)]
sizes = [4,13,44,44,441,135,137,677,137,677,832,135,257,1155,
         1488,257,1155,1488,381,381]
rows, left, right, leaves = [], [], [], []
for i, child in enumerate(children):
    if child is None:
        S, n = leaf(), 1
    else:
        j, k = child
        S, n = compose(left[j], right[k]), leaves[j] + leaves[k]
    assert len(S) == sizes[i]
    rows.append(S)
    leaves.append(n)
    L, R = sides(S)
    left.append(L)
    right.append(R)
F = closing()
for i, j in product(range(20), repeat=2):
    T = compose(left[i], right[j])
    assert any(min(3, leaves[k]) == min(3, leaves[i]+leaves[j])
               and rows[k] <= T for k in range(20))
assert [i for i, S in enumerate(rows) if not (S & F)] == [1]
print("Verified 400 ordered compositions and 19 closing conditions.")
