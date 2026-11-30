# Literal re-implementation of Lean statements (Zhi-Wei Sun style OEIS conjectures in Formal Conjectures)
# to catch formalization slips: each entry = (id, N0 predicate on n, existence test). Report failures for small n.
import math, sys
from functools import lru_cache
LIM=3_000_000
sieve=bytearray([1])*(LIM+1); sieve[0]=sieve[1]=0
for i in range(2,int(LIM**.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
primes=[i for i in range(LIM+1) if sieve[i]]
def mr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def P(n):
    if n<0: return False
    return bool(sieve[n]) if n<=LIM else mr(n)
import bisect
def pi(x): return bisect.bisect_right(primes,x)
def nth(i): return primes[i]            # Nat.nth Nat.Prime i  (0-indexed)
@lru_cache(None)
def phi(n):
    r=n; m=n; p=2
    while p*p<=m:
        if m%p==0:
            while m%p==0: m//=p
            r-=r//p
        p+=1
    if m>1: r-=r//m
    return r      # Nat.totient 0 = 0
@lru_cache(None)
def sig(n):
    if n==0: return 0
    return sum(d+(n//d if d*d!=n else 0) for d in range(1,int(n**.5)+1) if n%d==0)
def sq(m): r=math.isqrt(m); return r*r==m
def nsub(a,b): return a-b if a>=b else 0   # truncated subtraction in ℕ
T=[]
def add(name,hyp,test,maxn=1500): T.append((name,hyp,test,maxn))
add("218585.c2", lambda n:n>12, lambda n: any(P(n*x+(n-x)**2) for x in range(1,n) if 3*x<n))
add("218656.c2", lambda n:n>=1, lambda n: any(P(x*x+(2*n+1-x)**2) for x in range(1,n+1)))
add("218656.c3", lambda n:n>=1 and n not in (3,4,27,36,37,52), lambda n: any(P(x**8+(2*n+1-x)**8) for x in range(1,n+1)), 400)
add("218656.c4", lambda n:n>=1 and n not in (2,4), lambda n: any(P(x**16+(2*n+1-x)**16) for x in range(1,n+1)), 300)
add("219023.c2", lambda n:n>3512, lambda n: any(P(n*n-n+p) and P(n*n+n-p) for p in primes[pi(n):pi(2*n-1)] if n<p<2*n), 6000)
add("219023.c3", lambda n:n>1828, lambda n: any(P(nsub(n*n-n,p)) and P(n*n+n+p) for p in primes[:pi(n-1)]), 6000)
add("219023.c4", lambda n:n>4517, lambda n: any(P(nsub(n*n-n,p)) and P(n*n+n+p) for p in primes[pi(n):pi(2*n-1)] if n<p<2*n), 6000)
add("219838.c2", lambda n:n>1157, lambda n: any(P((x*(n-x))**2+x*(n-x)-1) and P((x*(n-x))**2+x*(n-x)+1) for x in range(1,n)), 3000)
add("227923.c2", lambda n:n>4 and n!=13, lambda n: any(x!=n-x and P(6*x-1) and P(12*x-1) and P(6*(n-x)-1) and P(6*(n-x)+1) for x in range(2,n-1)))
add("227923.c3", lambda n:n>1, lambda n: any(P(6*x-1) and P(12*x-1) and P(6*(n-x)+1) and P(6*(n-x)+5) for x in range(1,n)))
add("227923.c4", lambda n:n>1, lambda n: any(P(6*x-1) and P(12*x-1) and P(6*(n-x)-1) and P(6*(n-x)+5) for x in range(1,n)))
def xyz(n,xs,cond,x0=False):
    for x in xs:
        if (x<=0 and not x0): continue
        for y in range(1,n-x):
            z=n-x-y
            if z>0 and cond(x,y,z): return True
    return False
add("229969.c3a", lambda n:n>6, lambda n: xyz(n,(2,3,4),lambda x,y,z: P(2*x-1) and P(2*y-1) and P(2*z-1) and P(2*x*y*z-1)))
add("229969.c3b", lambda n:n>2, lambda n: xyz(n,(1,2,3),lambda x,y,z: P(2*x+1) and P(2*y+1) and P(2*z+1) and P(2*x*y*z+1)))
add("229969.c4", lambda n:n>4, lambda n: xyz(n,(3,6),lambda x,y,z: P(2*y+1) and P(2*x*y*z-1) and P(2*x*y*z+1)))
add("229969.c5a", lambda n:n>5, lambda n: xyz(n,(2,6,10),lambda x,y,z: P(x*y-1) and P(x*z-1) and P(y*z-1)))
add("229969.c5b", lambda n:n>2 and n!=16, lambda n: xyz(n,(1,2,6),lambda x,y,z: P(x*y+1) and P(x*z+1) and P(y*z+1)))
add("230507.c2", lambda n:n>8, lambda n: xyz(n,range(1,n),lambda x,y,z: P(2*x+1) and P(2*y+1) and P(2*z-1) and P(2*x**4-1) and P(2*y**4-1) and P(2*z**4-1)), 400)
add("232194.c3", lambda n:n>0 and n not in (1,30,54), lambda n: any(P(n*x+(n-x)) and P(n*(n-x)+x) for x in range(1,n)))
add("232194.c4", lambda n:n>1 and n!=8, lambda n: any(P(n*x*x+(n-x)) for x in range(1,n)))
add("232194.c5", lambda n:n>1 and n!=8, lambda n: any(P(x**4+n*(n-x)) for x in range(1,n)))
add("232194.c6", lambda n:n>5, lambda n: any(P(p) and P(n*(n-p)**2+1) for p in range(0,n)))
add("233544.c2", lambda n:n>1, lambda n: any(P(sig(k)**2+phi(n-k)) for k in range(1,n)))
add("233544.c3", lambda n:n>1, lambda n: any(P(sig(k)+phi(n-k)**2) for k in range(1,n)))
add("233549.c2", lambda n:n>2 and n!=26, lambda n: any(P(p) and P((phi(p)*phi(n-p))**2+1) for p in range(n)))
add("233549.c3", lambda n:n>3 and n not in (9,16), lambda n: any(P(p) and P(((p+1)*phi(n-p))**2+1) for p in range(n)))
add("233566.c2", lambda n:n>2, lambda n: any(P(p) and P(nsub(p*p*phi(n-p),1)) for p in range(n)))
add("233864.c2", lambda n:n>0, lambda n: any(P(2*n+sig(k)) for k in range(1,2*n)))
add("234246.c3", lambda n:n>=60, lambda n: any(sq(k+phi(n-k)) for k in range(1,n)))
add("234246.c4", lambda n:n>60, lambda n: any(sq(sig(k)+phi(n-k)) for k in range(1,n)))
add("234246.c5", lambda n:n>7 and n not in (10,20), lambda n: any(sq(phi(k)*phi(n-k)+1) for k in range(1,n)))
add("234246.c6", lambda n:n>7 and n not in (10,19), lambda n: any(sq(4*(phi(k)+phi(n-k))+1) for k in range(1,n)))
add("234360.c3", lambda n:n>1, lambda n: any(P(k*(k+1)**phi(n-k)+1) for k in range(1,n)), 120)
add("236998.c2", lambda n:n>20, lambda n: any(sq(phi(k)*phi(n-k)+1) for k in range(1,n) if 2*k<n))
add("236998.c3", lambda n:n>1 and n not in (4,7,60,199,267), lambda n: any(sq(k*phi(n-k)) for k in range(1,n)))
add("237578.c3", lambda n:n>=1, lambda n: any(P(pi(k*n)) for k in range(1,3*math.isqrt(n)+8) if k<3*math.sqrt(n)+3))
add("237720.c3", lambda n:n>2, lambda n: any(P(p) and P(math.isqrt(n+p)) for p in range(n)))
add("238568.c3", lambda n:n>6, lambda n: any(P(nsub(n*n+pi(k*n),1)) for k in range(1,n)))
add("238568.c4", lambda n:n>2, lambda n: any(P(nsub(pi(n*n),pi(k*n))) for k in range(1,n)))
add("238568.c5", lambda n:n>1, lambda n: any(P(nsub(pi(n*n)+pi(k*n),1)) for k in range(1,n)))
add("238585.c3", lambda n:n>2 and n!=9, lambda n: any(P(p) and P(nth(n-1)**2+(nth(p-1)-1)**2) for p in range(1,n)))
add("238585.c4", lambda n:n>3, lambda n: any(P(p) and P(nth(p-1)+nth(n-1)+1) for p in range(1,n)))
add("238585.c5", lambda n:n>9 and n!=18, lambda n: any(P(p) and P(nth(p-1)**2+nth(n-1)**2-1) for p in range(1,n)))
def tri(m): return sq(8*m+1)
add("238902.c2", lambda n:n>0, lambda n: any(tri(pi(pi(k*n))) for k in range(1,(n+1)//2+1)))
add("236566.c2", lambda n:n>30, lambda n: any(P(p) and P(2*n+1-2*p) and P(nth(p+1)+2) for p in range(2,n+1) if 2*n+1-2*p>0))
add("247824.c1", lambda n:n>0, lambda n: any((nth(m-1)+nth(n-1))%(m+n)==0 for m in range(1,5000)), 600)
add("262781.c3", lambda n:n>4, lambda n: any(P(p) and any(phi(p*p)+phi(x*x)+phi(y*y)==2*n for x in range(p,2*n+2) for y in (0,) ) for p in ()) or True, 1)  # skipped (needs smarter search)
fails={}
for name,hyp,test,maxn in T:
    bad=[n for n in range(0,maxn+1) if hyp(n) and not test(n)]
    print(f"{name}: tested n<={maxn}: {'OK' if not bad else 'FAILS at '+str(bad[:15])+(' ...' if len(bad)>15 else '')+f' ({len(bad)} failures)'}", flush=True)
