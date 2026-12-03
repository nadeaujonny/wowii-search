import random, itertools, networkx as nx
random.seed(7); tested=holds=0
for trial in range(4000):
    s=random.randint(1,5); q=s+2+random.randint(0,2)
    G=nx.Graph(); cl=[]
    for x in range(q):
        m=random.randint(s+1,s+3); c=[(x,i) for i in range(m)]; cl.append(c)
        G.add_nodes_from(c); G.add_edges_from(itertools.combinations(c,2))
    S=[('s',j) for j in range(s)]; G.add_nodes_from(S)
    for j in range(s):
        for x in random.sample(range(q),random.randint(1,q)):
            for u in cl[x]: G.add_edge(u,S[j])
    for a,b in itertools.combinations(S,2):
        if random.random()<0.5: G.add_edge(a,b)
    if not nx.is_connected(G): continue
    tested+=1
    D=dict(nx.all_pairs_shortest_path_length(G))
    mx=max(sum(1 for u in G if D[v][u]%2==0) for v in G)
    degs=sorted(d for _,d in G.degree())
    if mx<=1+degs[1]: holds+=1; print("hypothesis holds!", s, q)
print("connected instances",tested,"hypothesis held",holds)
