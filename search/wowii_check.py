"""Brute-force check of the 6 open WOWII conjectures (as formalized in
google-deepmind/formal-conjectures) on all small connected graphs.

Usage:
  python3 wowii_check.py atlas            # all graphs up to 7 vertices (networkx atlas)
  python3 wowii_check.py g6 FILE          # graphs from a graph6 file (e.g. geng output)
"""
import sys, math, itertools
from fractions import Fraction
import networkx as nx


def bits(mask, n):
    return [i for i in range(n) if mask >> i & 1]


class Inv:
    def __init__(self, G):
        self.G = nx.convert_node_labels_to_integers(G)
        G = self.G
        self.n = n = G.number_of_nodes()
        self.adj = [0] * n
        for u, v in G.edges():
            self.adj[u] |= 1 << v
            self.adj[v] |= 1 << u
        self.dist = dict(nx.all_pairs_shortest_path_length(G))
        self._sub = None

    # ---- induced-subgraph properties for every vertex subset ----
    def subsets(self):
        if self._sub is None:
            n, adj = self.n, self.adj
            info = {}
            for m in range(1, 1 << n):
                vs = bits(m, n)
                e = sum(bin(adj[v] & m).count("1") for v in vs) // 2
                # connectivity via BFS inside m
                seen = 1 << vs[0]; frontier = seen
                while frontier:
                    nb = 0
                    for v in bits(frontier, n):
                        nb |= adj[v]
                    nb &= m & ~seen
                    seen |= nb; frontier = nb
                conn = seen == m
                k = len(vs)
                # components count for acyclicity: acyclic iff e == k - comps
                comps = 0; rem = m
                while rem:
                    s = rem & -rem; seen = s; fr = s
                    while fr:
                        nb = 0
                        for v in bits(fr, n):
                            nb |= adj[v]
                        nb &= m & ~seen
                        seen |= nb; fr = nb
                    rem &= ~seen; comps += 1
                acyclic = e == k - comps
                degs = [bin(adj[v] & m).count("1") for v in vs]
                is_path = conn and acyclic and max(degs) <= 2
                info[m] = (k, e, conn, acyclic, is_path)
            self._sub = info
        return self._sub

    def tree(self):  # largest induced tree (nonempty)
        return max(k for k, e, c, a, p in self.subsets().values() if c and a)

    def forest(self):  # largest induced forest
        return max(k for k, e, c, a, p in self.subsets().values() if a)

    def path_number(self):  # largest induced path (vertices)
        return max(k for k, e, c, a, p in self.subsets().values() if p)

    def bip(self):  # largest induced bipartite
        G = self.G; best = 0
        for m, (k, *_ ) in self.subsets().items():
            if k > best and nx.is_bipartite(G.subgraph(bits(m, self.n))):
                best = k
        return best

    def ham_masks(self):
        """hp[mask] = True iff induced (sub)graph on mask has a Hamiltonian path."""
        n, adj = self.n, self.adj
        end = [0] * (1 << n)  # end[mask] = bitset of possible endpoints
        for v in range(n):
            end[1 << v] = 1 << v
        for m in range(1, 1 << n):
            e = end[m]
            if not e:
                continue
            for v in bits(e, n):
                nxt = adj[v] & ~m
                for w in bits(nxt, n):
                    end[m | 1 << w] |= 1 << w
        return [bool(x) for x in end]

    def path_cover(self):
        n = self.n; hp = self.ham_masks(); full = (1 << n) - 1
        INF = 99; dp = [INF] * (1 << n); dp[0] = 0
        for m in range(1, 1 << n):
            low = m & -m; rest = m ^ low
            sub = rest
            while True:
                part = sub | low
                if hp[part] and dp[m ^ part] + 1 < dp[m]:
                    dp[m] = dp[m ^ part] + 1
                if sub == 0:
                    break
                sub = (sub - 1) & rest
        return dp[full]

    def has_ham_path(self):
        return self.ham_masks()[(1 << self.n) - 1]

    def ecc(self):
        return [max(self.dist[v].values()) for v in range(self.n)]

    def indep_num(self, mask):
        best = 0; vs = bits(mask, self.n)
        for r in range(len(vs), 0, -1):
            for c in itertools.combinations(vs, r):
                cm = sum(1 << x for x in c)
                if all(not (self.adj[x] & cm) for x in c):
                    return r
        return 0

    def l_v(self):
        return [self.indep_num(self.adj[v]) for v in range(self.n)]

    def vconn(self):
        n = self.n
        if n <= 1:
            return 0
        best = n - 1
        for m, (k, e, c, a, p) in self.subsets().items():
            # m = remaining vertices; removed set size n-k
            if not c and n - k < best:
                best = n - k
        # removing everything leaves empty graph (not connected) -> size n, never < n-1
        return best

    def has_c4(self):  # not necessarily induced 4-cycle
        n, adj = self.n, self.adj
        for a, b, c, d in itertools.permutations(range(n), 4):
            if adj[a] >> b & 1 and adj[b] >> c & 1 and adj[c] >> d & 1 and adj[d] >> a & 1:
                return True
        return False


def check(G):
    I = Inv(G); n = I.n; out = []
    ecc = I.ecc(); rad = min(ecc); degs = sorted(d for _, d in I.G.degree())
    tree = I.tree()
    # 40: ceil((p + b + 1)/2) <= forest
    p, b, f = I.path_cover(), I.bip(), I.forest()
    if math.ceil(Fraction(p + b + 1, 2)) > f:
        out.append((40, dict(p=p, b=b, f=f)))
    # 133: rad + l^cC4 <= path
    lv = I.l_v(); l = Fraction(sum(lv), n); c4 = I.has_c4()
    rhs = rad + (1 if c4 else l)
    pn = I.path_number()
    if rhs > pn:
        out.append((133, dict(rad=rad, l=str(l), c4=c4, path=pn)))
    # 189: max distEven <= 1 + sigma  ->  ham path
    de = max(sum(1 for w in range(n) if I.dist[v][w] % 2 == 0) for v in range(n))
    sigma = degs[1]
    hamp = None
    if de <= 1 + sigma:
        hamp = I.has_ham_path()
        if not hamp:
            out.append((189, dict(distEven=de, sigma=sigma)))
    # 84: 2 rad / delta <= tree
    delta = degs[0]
    if Fraction(2 * rad, delta) > tree:
        out.append((84, dict(rad=rad, delta=delta, tree=tree)))
    # 199: tree - 2 <= kappa -> ham path   (Nat subtraction)
    kappa = I.vconn()
    if max(tree - 2, 0) <= kappa:
        if hamp is None:
            hamp = I.has_ham_path()
        if not hamp:
            out.append((199, dict(tree=tree, kappa=kappa)))
    # 72: ceil(avg ecc + max l / 3) <= tree
    val = Fraction(sum(ecc), n) + Fraction(max(lv), 3)
    if math.ceil(val) > tree:
        out.append((72, dict(avg_ecc=str(Fraction(sum(ecc), n)), maxl=max(lv), tree=tree)))
    return out


def graphs():
    mode = sys.argv[1]
    if mode == "atlas":
        for G in nx.graph_atlas_g():
            yield G
    else:
        with open(sys.argv[2], "rb") as fh:
            for line in fh:
                line = line.strip()
                if line:
                    yield nx.from_graph6_bytes(line)


if __name__ == "__main__":
    count = 0; hits = 0
    for G in graphs():
        if G.number_of_nodes() < 2 or not nx.is_connected(G):
            continue
        count += 1
        for cid, data in check(G):
            hits += 1
            print(f"COUNTEREXAMPLE conj {cid}: n={G.number_of_nodes()} "
                  f"g6={nx.to_graph6_bytes(G, header=False).decode().strip()} {data}")
    print(f"checked {count} connected graphs, {hits} violations")
