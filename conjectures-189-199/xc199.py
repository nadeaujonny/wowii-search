import sys, itertools, networkx as nx
N=int(sys.argv[1]); T=N*(N-1)//2
hyp=ha=0
for line in open(sys.argv[2]):
    c=int(line.strip(),16); G=nx.Graph(); G.add_nodes_from(range(N)); k=0
    for i in range(1,N):
        for j in range(i):
            if (c>>(T-1-k))&1: G.add_edge(i,j)
            k+=1
    t=1
    for r in range(2,N+1):
        for S in itertools.combinations(range(N),r):
            H=G.subgraph(S)
            if H.number_of_edges()==r-1 and nx.is_connected(H): t=r; break
    kap=nx.node_connectivity(G)
    if t>=3 and t-2<=kap:
        hyp+=1
        a=max(len(c) for c in nx.find_cliques(nx.complement(G)))
        if a>=t: ha+=1
print(N,hyp,ha)
