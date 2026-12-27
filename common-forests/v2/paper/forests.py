if not __debug__: raise RuntimeError('Run without -O')
# Independent exact verification of the displayed graph pair.
# Python 3 standard library only. No input, optimizer, or random search.
N, M = 8, 13
F = (1 << M) - 1
G = [(3,7),(3,0),(0,1),(7,5),(4,0),(4,5),(6,1),
     (1,2),(0,6),(3,5),(7,2),(0,5),(2,6)]
H = [(6,4),(7,1),(0,3),(7,0),(4,5),(3,4),(1,0),
     (0,6),(2,6),(2,0),(1,2),(5,6),(2,3)]
THREE = [415, 64, 7712]
BASES = [1815,1815,2537,2796,2796,2796,5465,5490,
         5779,5779,6253,6430,7586]
def components(edges, mask, omit=-1):
    vertices = set(range(N)) - {omit}
    adj = [set() for _ in range(N)]
    for i, (u, v) in enumerate(edges):
        if (mask >> i) & 1 and u != omit and v != omit:
            adj[u].add(v)
            adj[v].add(u)
    unseen = set(vertices)
    c = 0
    while unseen:
        c += 1
        stack = [unseen.pop()]
        while stack:
            for v in adj[stack.pop()] & unseen:
                unseen.remove(v)
                stack.append(v)
    return c
R = []
for name, E in [("G", G), ("H", H)]:
    assert len(E) == M
    assert all(0 <= u < N and 0 <= v < N and u != v for u,v in E)
    assert len({tuple(sorted(e)) for e in E}) == M
    deletions = [components(E, F, v) for v in range(N)]
    assert deletions == [1]*N
    r = [N - components(E, s) for s in range(F+1)]
    assert r[F] == 7
    # Optional rank-density check, not needed with explicit basis witness.
    assert all(7*s.bit_count() <= 13*r[s] for s in range(F+1))
    tight = [s for s in range(1,F+1) if 7*s.bit_count() == 13*r[s]]
    assert tight == [F]
    good = [s for s in range(F+1)
            if r[s] == s.bit_count() and r[F^s] == (F^s).bit_count()]
    print(name, "rank", r[F], "deletion components", deletions,
          "ordered two-forest partitions", len(good),
          "7-edge side", sum(s.bit_count() == 7 for s in good))
    R.append(r)
assert R and len(R) == 2
common = [R[0][s] == R[1][s] == s.bit_count() for s in range(F+1)]
assert sum(common) == 2427
assert sum(common[s] and s.bit_count() == 7 for s in range(F+1)) == 104
bad_count = sum(common[s] and common[F^s] for s in range(F+1))
assert bad_count == 0
print("Common two-forest partitions", bad_count,
      "; common forests", sum(common), "; common bases", 104)
assert all(0 <= s <= F and common[s] for s in THREE)
assert THREE[0] & THREE[1] == THREE[0] & THREE[2] == THREE[1] & THREE[2] == 0
assert THREE[0] | THREE[1] | THREE[2] == F
assert all(0 <= s <= F and s.bit_count() == 7 and common[s] for s in BASES)
coverage = [sum((s >> i) & 1 for s in BASES) for i in range(M)]
assert len(BASES) == 13 and coverage == [7]*M
print("Three common forest masks:", THREE)
print("Fractional basis cover multiplicities:", coverage)
print("FULL CERTIFICATE PASS")

print('PASS')

# Realise Proposition 8 on a common set of 30 labels.
# The lower bounds restrict to the first 13 labels already exhausted above.
bridges = [(0,16),(16,8),(1,17),(17,9)]
def join(left, right):
    return left+[(u+8,v+8) for u,v in right]+bridges
def swap(i):
    return i ^ 8 if i < 16 else i
def edge_set(edges):
    return {tuple(sorted(e)) for e in edges}
left, right = join(G,H), join(H,G)
assert edge_set([(swap(u),swap(v)) for u,v in left]) == edge_set(right)
N = 18
all_edges = (1 << 30)-1
def forest(edges, mask):
    return mask.bit_count() == N-components(edges,mask)
def full_cover(masks):
    return sum(m.bit_count() for m in masks)==30 and __import__('functools').reduce(int.__or__,masks)==all_edges
for E in (left,right):
    assert len(edge_set(E)) == len(E) == 30 and all(u!=v for u,v in E)
    assert all(components(E,all_edges,i)==1 for i in range(N))
    a, b = [next(m for m in range(F+1) if forest(E,m<<shift) and forest(E,(F^m)<<shift)) for shift in [0,13]]
    one = a | b<<13 | 3<<26
    assert forest(E,one) and forest(E,all_edges^one)
    three = [s | s<<13 | j<<26 for s,j in zip(THREE,[3,12,0])]
    assert full_cover(three) and all(forest(E,z) for z in three)
    multiset = [s | s<<13 | (15^j)<<26 for s in BASES for j in [1,2,4,8]]
    assert len(multiset)==52 and all(forest(E,z) for z in multiset)
    assert [sum((z>>i)&1 for z in multiset) for i in range(30)] == [28]*26+[39]*4
print('18 vertices, 30 labels, isomorphic, simple, 2-connected. Integral 3 and fractional 13/7 verified by lifting. PASS')
