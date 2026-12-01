import sys,math
N=int(sys.argv[1]); sets=[]
for l in sys.stdin:
    if 'VALID N=' in l: sets.append(tuple(int(x) for x in l.split(':')[1].split()))
units=[u for u in range(1,N) if math.gcd(u,N)==1]
def canon(A):
    best=None
    for u in units:
        B=[(u*a)%N for a in A]
        for c in B:
            C=tuple(sorted((b-c)%N for b in B))
            if best is None or C<best: best=C
    return best
orb={}
for A in sets: orb.setdefault(canon(A),0); orb[canon(A)]+=1
print(f"N={N}: {len(sets)} normalised valid sets, {len(orb)} affine class(es):",list(orb.keys())[:5])
