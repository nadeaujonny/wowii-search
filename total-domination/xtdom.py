import itertools, networkx as nx
N=7; T=N*(N-1)//2
lines=open('/root/w/dump7.txt').read().split('\n'); bad=0; tot=0; i=0
def decode(c):
    G=nx.Graph(); G.add_nodes_from(range(N)); k=0
    for a in range(1,N):
        for b in range(a):
            if (c>>(T-1-k))&1: G.add_edge(a,b)
            k+=1
    return G
while i < len(lines)-1:
    if not lines[i].startswith('G'): i+=1; continue
    code=int(lines[i].split()[1]); d=list(map(int,lines[i+1].split()[1:])); i+=2
    G=decode(code); V=list(G)
    gt=next(r for r in range(1,N+1) for D in itertools.combinations(V,r) if all(any(u in D for u in G[v]) for v in V))
    Dd=dict(nx.all_pairs_shortest_path_length(G)); de=min(sum(1 for u in V if Dd[v][u]%2==0) for v in V)
    H=nx.complement(G)
    def lc(v):
        S=[u for u in H[v]]
        if not S: return 0
        return max(len(c) for c in nx.find_cliques(nx.complement(H.subgraph(S))))  # alpha of H[S]
    l=[lc(v) for v in V]; fmn=l.count(min(l)); fmx=l.count(max(l))
    mm=len(nx.max_weight_matching(G,maxcardinality=True))
    tot+=1
    if [gt,de,fmn,fmx,mm]!=d: bad+=1; print('MISMATCH',code,[gt,de,fmn,fmx,mm],d) if bad<5 else None
print('graphs',tot,'mismatches',bad)
