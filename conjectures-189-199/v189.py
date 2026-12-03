# validate check() against a direct blow-up computation with networkx
import random, itertools, networkx as nx, s189
random.seed(1)
bad=0
for trial in range(300):
    q=random.randint(3,6); s=random.randint(1,q-2)
    att=[sorted(random.sample(range(q),random.randint(1,2))) for _ in range(s)]
    sadj=[set() for _ in range(s)]
    for a,b in itertools.combinations(range(s),2):
        if random.random()<0.4: sadj[a].add(b); sadj[b].add(a)
    m=random.choice([2,3,4])
    G=nx.Graph(); cl={}
    for x in range(q):
        cl[x]=[(x,i) for i in range(m)]; G.add_nodes_from(cl[x]); G.add_edges_from(itertools.combinations(cl[x],2))
    for j in range(s): cl[q+j]=[('s',j)]; G.add_node(('s',j))
    for j,A in enumerate(att):
        for x in A:
            for u in cl[x]: G.add_edge(u,('s',j))
    for j in range(s):
        for k in sadj[j]: G.add_edge(('s',j),('s',k))
    if not nx.is_connected(G):
        assert s189.check(q,s,att,sadj,[m]) is None; continue
    D=dict(nx.all_pairs_shortest_path_length(G))
    mx=max(sum(1 for u in G if D[v][u]%2==0) for v in G)
    degs=sorted(d for _,d in G.degree()); ok = mx<=1+degs[1]
    h=s189.check(q,s,att,sadj,[m]); mine = bool(h)
    if ok!=mine: bad+=1
print("mismatches",bad)
