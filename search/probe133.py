import networkx as nx, itertools, sys
from fractions import Fraction
sys.setrecursionlimit(10000)
def longest_induced_path(G, target=None):
    adj={v:set(G[v]) for v in G}; best=[0,None]
    def dfs(path, forb, end):
        if len(path)>best[0]: best[0]=len(path); best[1]=list(path)
        if target and best[0]>=target: return True
        for w in adj[end]:
            if w in forb or w in path: continue
            # w must be adjacent only to end among path vertices: forb contains nbrs of all earlier vertices
            path.append(w)
            if dfs(path, forb|adj[end]|{end}, w): return True
            path.pop()
        return False
    for s in G:
        if dfs([s], set(), s): break
    return best[0]
def stats(name,G):
    n=G.number_of_nodes()
    c4=any(len(set(G[u])&set(G[v]))>=2 for u,v in itertools.combinations(G,2))
    rad=nx.radius(G)
    l=Fraction(sum(len(nx.maximal_independent_set(G.subgraph(G[v]))) if False else max_indep(G.subgraph(list(G[v]))) for v in G),n)
    need = rad+1 if c4 else rad+l
    p=longest_induced_path(G)
    print(f"{name}: n={n} c4={c4} rad={rad} l={float(l):.3f} need>={float(need):.3f} path={p} {'VIOLATION' if p<need else 'ok'} slack={float(p-need):.3f}")
def max_indep(H):
    # small: complement clique
    if H.number_of_nodes()==0: return 0
    return max(len(c) for c in nx.find_cliques(nx.complement(H)))
def polarity(q):
    # ER_q for prime q: points of PG(2,q), x~y iff x.y=0
    pts=[]
    for a in range(q):
        for b in range(q):
            pts.append((1,a,b))
    for b in range(q): pts.append((0,1,b))
    pts.append((0,0,1))
    G=nx.Graph(); G.add_nodes_from(range(len(pts)))
    for i,x in enumerate(pts):
        for j,y in enumerate(pts):
            if i<j and sum(a*b for a,b in zip(x,y))%q==0: G.add_edge(i,j)
    return G
def incidence(q):
    pts=[]
    for a in range(q):
        for b in range(q): pts.append((1,a,b))
    for b in range(q): pts.append((0,1,b))
    pts.append((0,0,1))
    G=nx.Graph()
    for i,x in enumerate(pts):
        for j,y in enumerate(pts):
            if sum(a*b for a,b in zip(x,y))%q==0: G.add_edge(('p',i),('l',j))
    return G
stats("Petersen",nx.petersen_graph())
for q in (2,3,5,7): stats(f"ER_{q}",polarity(q))
stats("Heawood",nx.heawood_graph())
stats("PG(2,3) incidence",incidence(3))
stats("McGee",nx.LCF_graph(24,[12,7,-7],8))
stats("Tutte-Coxeter",nx.LCF_graph(30,[-13,-9,7,-7,9,13],5))
stats("Hoffman-Singleton",nx.hoffman_singleton_graph())
stats("Moebius-Kantor",nx.moebius_kantor_graph())
stats("Pappus",nx.pappus_graph())
stats("Desargues",nx.desargues_graph())
stats("Dodecahedron",nx.dodecahedral_graph())
stats("C5",nx.cycle_graph(5)); stats("C7",nx.cycle_graph(7))
