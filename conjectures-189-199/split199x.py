import itertools, sys
def run(k,m):
    n=k+m; opts=[s for s in range(1,1<<k)]
    tot=held=0
    for ch in itertools.combinations_with_replacement(opts,m):
        adj=[0]*n
        for a in range(k):
            for b in range(k):
                if a!=b: adj[a]|=1<<b
        for i,s in enumerate(ch):
            v=k+i
            for x in range(k):
                if s>>x&1: adj[v]|=1<<x; adj[x]|=1<<v
        def conn(mask):
            if not mask: return False
            r=mask&-mask; fr=r
            while fr:
                nb=0
                for v in range(n):
                    if fr>>v&1: nb|=adj[v]
                nb&=mask&~r; r|=nb; fr=nb
            return r==mask
        full=(1<<n)-1; tot+=1
        # kappa: smallest S with G-S disconnected (or n-1)
        kap=n-1
        for r in range(0,n-1):
            if any(not conn(full&~sum(1<<v for v in S)) for S in itertools.combinations(range(n),r)): kap=r; break
        t=1
        for mask in range(1,1<<n):
            c=bin(mask).count('1')
            if c<=t: continue
            e=sum(bin(adj[v]&mask).count('1') for v in range(n) if mask>>v&1)//2
            if e==c-1 and conn(mask): t=c
        if t-2<=kap: held+=1; print("HOLDS",k,m,ch,t,kap)
    print(f"k={k} m={m}: split graphs {tot}, hypothesis held {held}")
run(3,5); run(3,6); run(4,6)
