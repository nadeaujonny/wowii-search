# Second family: A1 (clique, x) - a0 - S (3 independent) - c - T (2 independent) - B (clique, y)
import networkx as nx, itertools, math, sys
from fractions import Fraction
from ce72 import indep_num, largest_induced_tree
def build(x,y):
    G=nx.Graph(); A=[f"a{i}" for i in range(x)]; B=[f"b{i}" for i in range(y)]
    G.add_edges_from(itertools.combinations(A,2)); G.add_edges_from(itertools.combinations(B,2))
    G.add_edges_from(("a0'",a) for a in A)
    for s in ("s1","s2","s3"): G.add_edge("a0'",s); G.add_edge(s,"c")
    for t in ("t1","t2"): G.add_edge("c",t); G.add_edges_from((t,b) for b in B)
    return G
x,y=int(sys.argv[1]),int(sys.argv[2]); G=build(x,y); n=G.number_of_nodes(); assert nx.is_connected(G)
ecc=nx.eccentricity(G); avg=Fraction(sum(ecc.values()),n); maxl=max(indep_num(G.subgraph(list(G[v]))) for v in G); tree=largest_induced_tree(G)
lhs=avg+Fraction(maxl,3)
print(f"x={x} y={y} n={n} edges={G.number_of_edges()} avg_ecc={avg} maxl={maxl} tree={tree}; avg+maxl/3={lhs}={float(lhs):.4f} ceil={math.ceil(lhs)} -> conjecture {'HOLDS' if math.ceil(lhs)<=tree else 'FAILS'}")
