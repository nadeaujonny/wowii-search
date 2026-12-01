// minmod.c -- exhaustive search for valid residue sets (Fonollosa, arXiv 2607.08366, Conjecture 1).
// A set A of n residues mod N is valid iff the all-ones multiset is the only size-n multiset from A
// with sum = sum(A). Equivalently: there are no disjoint R (nonempty subset of A) and P (multiset on
// A\R) with |P| = |R| and sum(P) = sum(R) mod N. Validity passes to subsets and is invariant under
// x -> u*x + c (u a unit). We enumerate sets containing 0, in increasing order, keeping only valid ones.
// For the current set we keep T[k] = { sum(P) - sum(R) mod N : R subset, P multiset on the rest,
// |P| - |R| = k },  k in [-n, n]. Adding x creates a violation iff x in T[+1] (x joins R) or
// -p*x in T[-p] for some p >= 1 (x joins P with multiplicity p).
// usage: minmod n N            -> prints number of valid sets of each size containing 0, and any valid n-set
//        minmod n Nlo Nhi      -> for each N in range, report whether a valid n-set exists
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define W 8            // up to 512 bits
#define KMAX 12        // n <= 12
static int n, N, NW; static u64 MASKLAST;
typedef struct { u64 w[W]; } BS;
static inline void bs_clear(BS*a){ memset(a,0,sizeof(BS)); }
static inline int bs_get(const BS*a,int i){ return (a->w[i>>6]>>(i&63))&1; }
static inline void bs_set(BS*a,int i){ a->w[i>>6]|=1ULL<<(i&63); }
// out |= rotate(a, s): element i -> (i+s) mod N
static void bs_or_rot(BS*out,const BS*a,int s){
  s%=N; if(s<0)s+=N; if(s==0){ for(int q=0;q<NW;q++) out->w[q]|=a->w[q]; return; }
  // shift left by s (elements i -> i+s, for i < N-s), and right by N-s (i -> i+s-N for i >= N-s)
  int ws=s>>6, bsft=s&63;
  for(int q=NW-1;q>=0;q--){ int src=q-ws; if(src<0) break; u64 v=a->w[src]<<bsft; if(bsft && src-1>=0) v|=a->w[src-1]>>(64-bsft); out->w[q]|= (q==NW-1? v&MASKLAST : v); }
  int r=N-s; ws=r>>6; bsft=r&63;
  for(int q=0;q<NW;q++){ int src=q+ws; if(src>=NW) break; u64 v=a->w[src]>>bsft; if(bsft && src+1<NW) v|=a->w[src+1]<<(64-bsft); out->w[q]|=v; }
}
static BS T[KMAX+2][2*KMAX+1];   // T[depth][k+n]
static int A[KMAX+2]; static long cnt[KMAX+2]; static int found; static int stop_at_first;
static void dfs(int d){ // set A[0..d-1] valid, T[d] describes it
  if(d==n){ found++; if(found<=3){ printf("  VALID N=%d:",N); for(int i=0;i<n;i++) printf(" %d",A[i]); printf("\n"); fflush(stdout);} return; }
  for(int x=A[d-1]+1; x<N; x++){
    // need room: remaining elements must fit
    if(N-x < n-d) break;
    // violation tests
    if(bs_get(&T[d][n+1],x)) continue;
    int bad=0; for(int p=1;p<=n && !bad;p++){ long v=(-(long)p*x)%N; if(v<0)v+=N; if(bs_get(&T[d][n-p],(int)v)) bad=1; }
    if(bad) continue;
    A[d]=x; cnt[d+1]++;
    if(d+1<n){ // update T
      for(int k=-n;k<=n;k++){ BS*o=&T[d+1][k+n]; *o=T[d][k+n];
        if(k+1<=n) bs_or_rot(o,&T[d][k+1+n],-x);            // x in R
        for(int p=1;p<=n && k-p>=-n;p++) bs_or_rot(o,&T[d][k-p+n],(long)p*x%N);  // x in P, p times
      }
    }
    dfs(d+1); if(stop_at_first && found) return;
  }
}
static int G, gcdN[1024];
static int gcd_(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
static void dfs2(int d){ // A[0]=0, A[1]=G, A[2..] increasing extras (skip G)
  if(d==n){ found++; if(found<=3 || getenv("ALLSETS")){ printf("  VALID N=%d:",N); for(int i=0;i<n;i++) printf(" %d",A[i]); printf("\n"); fflush(stdout);} return; }
  int lo = (d==2)? 1 : A[d-1]+1;
  for(int x=lo; x<N; x++){ if(x==G) continue;
    if(G>1){ int ok=1; for(int i=0;i<d;i++){ int df=x-A[i]; if(df<0) df+=N; if(gcdN[df]<G){ok=0;break;} } if(!ok) continue; }
    if(bs_get(&T[d][n+1],x)) continue;
    int bad=0; for(int p=1;p<=n && !bad;p++){ long v=(-(long)p*x)%N; if(v<0)v+=N; if(bs_get(&T[d][n-p],(int)v)) bad=1; }
    if(bad) continue;
    A[d]=x; cnt[d+1]++;
    if(d+1<n){ for(int k=-n;k<=n;k++){ BS*o=&T[d+1][k+n]; *o=T[d][k+n];
        if(k+1<=n) bs_or_rot(o,&T[d][k+1+n],-x);
        for(int p=1;p<=n && k-p>=-n;p++) bs_or_rot(o,&T[d][k-p+n],(long)p*x%N); } }
    dfs2(d+1); if(stop_at_first && found) return;
  }
}
static int run_affine(int nn,int NN){ n=nn; N=NN; NW=(N+63)/64; MASKLAST = (N%64)? ((1ULL<<(N%64))-1) : ~0ULL;
  memset(cnt,0,sizeof cnt); found=0; for(int i=0;i<N;i++) gcdN[i]=gcd_(i,N);
  for(int g=1; g<N; g++){ if(N%g) continue; G=g;
    A[0]=0; for(int k=-n;k<=n;k++) bs_clear(&T[1][k+n]); for(int p=0;p<=n;p++) bs_set(&T[1][p+n],0); bs_set(&T[1][-1+n],0);
    A[1]=g; for(int k=-n;k<=n;k++){ BS*o=&T[2][k+n]; *o=T[1][k+n]; if(k+1<=n) bs_or_rot(o,&T[1][k+1+n],-g); for(int p=1;p<=n && k-p>=-n;p++) bs_or_rot(o,&T[1][k-p+n],(long)p*g%N); }
    if(n==2){ found++; return 1; }
    dfs2(2); if(stop_at_first && found) return found; }
  return found; }
static int run(int nn,int NN){ n=nn; N=NN; NW=(N+63)/64; MASKLAST = (N%64)? ((1ULL<<(N%64))-1) : ~0ULL;
  memset(cnt,0,sizeof cnt); found=0; A[0]=0; cnt[1]=1;
  for(int k=-n;k<=n;k++) bs_clear(&T[1][k+n]);
  // set {0}: R subset of {0}, P multiset on rest. R={} P={0}^p: value 0, k=p ; R={0}, P={}: value 0, k=-1
  for(int p=0;p<=n;p++) bs_set(&T[1][p+n],0);
  bs_set(&T[1][-1+n],0);
  if(n==1){ found=1; return 1; }
  dfs(1); return found; }
int main(int argc,char**argv){ int nn=atoi(argv[1]);
  if(argc==3){ stop_at_first=0; run(nn,atoi(argv[2])); printf("n=%d N=%d valid sets containing 0 by size:",nn,N); for(int i=1;i<=nn;i++) printf(" %ld",cnt[i]); printf("  valid %d-sets: %d\n",nn,found); }
  else if(argc==5 && !strcmp(argv[4],"affine")){ stop_at_first=getenv("ALLSETS")?0:1; int lo=atoi(argv[2]),hi=atoi(argv[3]); for(int NN=lo;NN<=hi;NN++){ int f=run_affine(nn,NN); printf("n=%d N=%d: %s  (nodes by depth:",nn,NN,f?"VALID SET EXISTS":"none"); for(int i=1;i<=nn;i++) printf(" %ld",cnt[i]); printf(")\n"); fflush(stdout);} }
  else { stop_at_first=1; int lo=atoi(argv[2]),hi=atoi(argv[3]); for(int NN=lo;NN<=hi;NN++){ int f=run(nn,NN); printf("n=%d N=%d: %s\n",nn,NN,f?"VALID SET EXISTS":"none"); fflush(stdout);} }
  return 0; }
