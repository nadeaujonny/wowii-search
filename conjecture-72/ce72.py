# Independent check of the candidate counterexample to WOWII Conjecture 72 (Lean statement in
# FormalConjectures/WrittenOnTheWallII/GraphConjecture72.lean), using networkx only.
import networkx as nx, itertools, math, sys
from fractions import Fraction
def build(m):
    G=nx.Graph()
    A=[f"a{i}" for i in range(m)]; B=[f"b{i}" for i in range(m)]
    G.add_edges_from(itertools.combinations(A,2)); G.add_edges_from(itertools.combinations(B,2))
    for s in ("s1","s2"): G.add_edges_from((s,a) for a in A); G.add_edge("c",s)
    for t in ("t1","t2"): G.add_edges_from((t,b) for b in B); G.add_edge("c",t)
    return G
def indep_num(H):
    if H.number_of_nodes()==0: return 0
    return max(len(c) for c in nx.find_cliques(nx.complement(H)))
def largest_induced_tree(G):
    V=list(G); best=0
    for k in range(1,len(V)+1):
        found=False
        for S in itertools.combinations(V,k):
            H=G.subgraph(S)
            if H.number_of_edges()==k-1 and nx.is_connected(H): found=True; break
        if found: best=k
        elif k>best+1: break   # no induced tree of size k => none larger (induced trees are hereditary via leaf removal)
        else: break
    return best
if __name__=="__main__":
  m=int(sys.argv[1]); G=build(m); n=G.number_of_nodes()
  assert nx.is_connected(G)
  ecc=nx.eccentricity(G); avg=Fraction(sum(ecc.values()),n)
  maxl=max(indep_num(G.subgraph(list(G[v]))) for v in G)
  tree=largest_induced_tree(G)
  lhs=avg+Fraction(maxl,3)
  print(f"m={m} n={n} edges={G.number_of_edges()} sum_ecc={sum(ecc.values())} avg_ecc={avg}={float(avg):.4f} maxl={maxl} tree={tree}")
  print(f"avg_ecc + maxl/3 = {lhs} = {float(lhs):.4f}; ceil = {math.ceil(lhs)}; conjecture says ceil <= tree: {math.ceil(lhs)<=tree}")
