import sys, re, math
from fractions import Fraction
import networkx as nx
sys.path.insert(0,'.')
from wowii_check import Inv
bad=0; tot=0
for line in sys.stdin:
    g, inv = line.split('|'); vals=list(map(int,inv.split()))
    n=int(re.search(r'n=(\d+)',g).group(1)); G=nx.Graph(); G.add_nodes_from(range(n))
    for a,b in re.findall(r'(\d+)-(\d+)',g): G.add_edge(int(a),int(b))
    I=Inv(G); ecc=I.ecc(); degs=sorted(d for _,d in G.degree()); lv=I.l_v()
    mine=[I.forest(), I.bip(), I.path_cover(), I.tree(), I.path_number(), min(ecc), I.vconn(), max(lv), sum(lv), sum(ecc),
          max(sum(1 for w in range(n) if I.dist[v][w]%2==0) for v in range(n)), degs[1], degs[0], int(I.has_ham_path()), int(I.has_c4())]
    tot+=1
    if mine!=vals:
        bad+=1
        if bad<5: print("MISMATCH",g,vals,mine)
print("compared",tot,"mismatches",bad)
