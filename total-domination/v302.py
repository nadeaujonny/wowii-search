# Independent check of WOWII 302 on spiders S(1,3^k): center c, one leaf, k legs of length 3.
import itertools, networkx as nx, numpy as np
def spider(k):
    G=nx.Graph(); G.add_edge('c','x')
    for i in range(k): G.add_edges_from([('c',f'a{i}'),(f'a{i}',f'b{i}'),(f'b{i}',f'd{i}')])
    return G
def gamma_t(G):
    V=list(G)
    for r in range(1,len(V)+1):
        for D in itertools.combinations(V,r):
            S=set(D)
            if all(any(u in S for u in G[v]) for v in V): return r
def alpha(H):
    return max((len(c) for c in nx.find_cliques(nx.complement(H))),default=0) if H.number_of_nodes() else 0
for k in range(2,6):
    G=spider(k); n=G.number_of_nodes(); assert nx.is_connected(G) and n>2
    gt=gamma_t(G)
    D=dict(nx.all_pairs_shortest_path_length(G))
    disteven=min(sum(1 for u in G if D[v][u]%2==0) for v in G)
    # lambda as local independence
    l={v:alpha(G.subgraph(G[v])) for v in G}; lmax=max(l.values()); f_loc=sum(1 for v in G if l[v]==lmax)
    # lambda as adjacency eigenvalue
    ev=np.linalg.eigvalsh(nx.to_numpy_array(G)); f_eig=int(np.sum(np.abs(ev-ev.max())<1e-8))
    print(f"k={k} n={n} gamma_t={gt} min disteven={disteven} freq(local)={f_loc} freq(eig)={f_eig} -> bounds {disteven+f_loc}, {disteven+f_eig}  VIOLATED={gt>disteven+max(f_loc,f_eig)}")
