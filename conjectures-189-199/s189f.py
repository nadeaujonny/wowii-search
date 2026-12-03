# WOWII 189 structured blow-up search.
# Skeleton: Q-nodes (each a clique of m true twins, pairwise non-adjacent) and S-nodes (single vertices).
# |Q| >= |S|+2 and S separates the Q-cliques => blow-up has no Hamiltonian path (toughness).
# Hypothesis of 189: max_v distEven(v) <= 1 + sigma (second smallest degree).
# For large m: each S-node touches <= 2 Q-nodes, and the Q-nodes sharing an S-node form a matching
# (a Q-node with two Q-nodes at distance 2 has distEven >= 1+2m > 1+sigma ~ m+O(1)).
# We enumerate: pairs/loops structure of S->Q attachments, then all S-S edge sets (DFS with a monotone prune),
# and test the exact hypothesis for several m.
import sys, itertools
from collections import deque

def check(q, s, att, sadj, ms):
    # nodes 0..q-1 Q, q..q+s-1 S
    V = q + s
    nb = [set() for _ in range(V)]
    for j, A in enumerate(att):
        for x in A: nb[x].add(q+j); nb[q+j].add(x)
    for j in range(s):
        for k in sadj[j]: nb[q+j].add(q+k)
    # connectivity + distances
    D = []
    for v in range(V):
        d = [-1]*V; d[v] = 0; dq = deque([v])
        while dq:
            x = dq.popleft()
            for y in nb[x]:
                if d[y] < 0: d[y] = d[x]+1; dq.append(y)
        if min(d) < 0: return None
        D.append(d)
    hits = []
    for m in ms:
        w = [m]*q + [1]*s
        degs = []
        for v in range(V):
            dv = (w[v]-1) + sum(w[y] for y in nb[v])
            degs += [dv]*w[v]
        degs.sort(); sigma = degs[1]
        mx = 0
        for v in range(V):
            de = 1 + sum(w[y] for y in range(V) if y != v and D[v][y] % 2 == 0)
            mx = max(mx, de)
        if mx <= 1 + sigma: hits.append((m, mx, sigma))
    return hits

def comps_of(total, parts, mins):
    # all tuples of len(parts) nonneg ints >= mins summing to total
    if parts == 0:
        if total == 0: yield ()
        return
    for x in range(mins[0], total+1):
        for rest in comps_of(total-x, parts-1, mins[1:]): yield (x,) + rest

FREE=0
def structures(q, s):
    for f in range(0, s+1):
        for att in structures0(q, s-f):
            yield att + [()]*f

def structures0(q, s):
    # direct generation: p pairs (2i,2i+1), singles from 2p; counts: pair-multiplicity>=1, loops>=0 (singles >=1)
    for p in range(0, q//2+1):
        u = q - 2*p
        slots = p + q           # p pair multiplicities, then loops per Q node
        mins = [1]*p + [0]*(2*p) + [1]*u
        for c in comps_of(s, slots, mins):
            att = []
            for i in range(p): att += [(2*i, 2*i+1)]*c[i]
            for x in range(q): att += [(x,)]*c[p+x]
            yield att

def structures_old(q, s):
    # attachments: list of s tuples (sorted), each a 1- or 2-subset of Q, every Q covered,
    # 2-subsets form a matching (with multiplicity).
    opts = [(i,) for i in range(q)] + list(itertools.combinations(range(q), 2))
    def rec(start, cur):
        if len(cur) == s:
            cov = set(x for a in cur for x in a)
            if len(cov) < q: return
            pairs = set(a for a in cur if len(a) == 2)
            seen = set()
            for a in pairs:
                for x in a:
                    if x in seen: return
                    seen.add(x)
            yield list(cur); return
        # need to still be able to cover: remaining slots*2 >= uncovered
        cov = set(x for a in cur for x in a)
        if 2*(s-len(cur)) < q-len(cov): return
        for i in range(start, len(opts)):
            cur.append(opts[i]); yield from rec(i, cur); cur.pop()
    yield from rec(0, [])

def canon_key(q, att):
    # cheap symmetry reduction over Q relabelings: multiset of attachment "shapes" under best relabel (q small)
    best = None
    for p in itertools.permutations(range(q)):
        k = tuple(sorted(tuple(sorted(p[x] for x in a)) for a in att))
        if best is None or k < best: best = k
    return best

def run(q, s, ms):
    seenk = set(); nstruct = 0; ntest = 0; found = 0
    for att in structures(q, s):
        # exact invariant of a matching+loops multigraph: per component (pair or single) its multiplicities
        loops = [0]*q; pm = {}
        nfree = sum(1 for a in att if len(a)==0)
        for a in att:
            if len(a) == 0: continue
            if len(a) == 1: loops[a[0]] += 1
            else: pm[a] = pm.get(a, 0) + 1
        inpair = set(x for a in pm for x in a)
        comps = [(pm[a],) + tuple(sorted((loops[a[0]], loops[a[1]]))) for a in pm] + [(0, loops[x]) for x in range(q) if x not in inpair]
        k = (nfree, tuple(sorted(comps)))
        if k in seenk: continue
        seenk.add(k); nstruct += 1
        Qof = [set(a) for a in att]
        epairs = list(itertools.combinations(range(s), 2))
        sadj = [set() for _ in range(s)]
        # prune: for S-node j, foreign Q at distance 2 via S-neighbours must be <= 1
        def foreign(j):
            f = set()
            for k2 in sadj[j]: f |= Qof[k2]
            return len(f - Qof[j])
        def dfs(i):
            nonlocal ntest, found
            if i == len(epairs):
                ntest += 1
                h = check(q, s, att, sadj, ms)
                if h:
                    found += 1
                    print("HIT", q, s, att, [sorted(x) for x in sadj], h, flush=True)
                return
            a, b = epairs[i]
            dfs(i+1)
            sadj[a].add(b); sadj[b].add(a)
            if foreign(a) <= 1 and foreign(b) <= 1: dfs(i+1)
            sadj[a].discard(b); sadj[b].discard(a)
        dfs(0)
    print(f"q={q} s={s}: attachment structures {nstruct}, skeletons tested {ntest}, hits {found}", flush=True)

if __name__ == "__main__":
    q, s = int(sys.argv[1]), int(sys.argv[2])
    run(q, s, [2, 3, 5, 10, 30, 100])
