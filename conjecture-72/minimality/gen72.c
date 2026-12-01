// gen72.c  -- WOWII Conjecture 72 minimality search (own code, no nauty).
// Conjecture 72 (Formal Conjectures form): tree(G) >= ceil(avg_ecc(G) + maxl(G)/3) for connected G.
// A counterexample needs maxl >= 4 and diameter >= 4 (tree >= diam+1, tree >= maxl+1, avg_ecc <= diam).
// Every connected graph with diameter >= 4 that is not a path arises from a connected graph with
// diameter >= 4 on one fewer vertex by adding a vertex (delete a BFS-tree leaf other than the two
// ends of a diametral pair). So we generate that class level by level.
//
// Modes:
//   gen N FILE       FILE = canonical codes of the (N-1)-vertex class; prints canonical codes of all
//                    connected N-vertex one-vertex extensions with diameter >= 4 (pipe to sort -u)
//   chk N FILE [CAP] for each graph: direct check of conj 72, and the smallest counterexample order
//                    reachable by blowing up a maximum-eccentricity vertex into a clique (prints those <= CAP)
//   all N FILE       gen without the diameter filter (validation against the plain generator)
//
// Codes: hex of a 128-bit integer; lower triangle, i=1..n-1, j=0..i-1, first pair = highest bit.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32; typedef unsigned long long u64; typedef unsigned __int128 u128;
#define MAXN 16
static int n; static u32 adj[MAXN];
#define PC __builtin_popcount
#define CTZ __builtin_ctz

static int readcode(FILE*f, u128*c){ char buf[64]; if(fscanf(f,"%63s",buf)!=1) return 0; u128 x=0; for(char*p=buf;*p;p++){ int d = (*p<='9')? *p-'0' : (*p|32)-'a'+10; x=(x<<4)|d; } *c=x; return 1; }
static void printcode(u128 c){ u64 hi=(u64)(c>>64), lo=(u64)c; if(hi) printf("%llx%016llx\n",hi,lo); else printf("%llx\n",lo); }
static void decode(u128 code,int nn){ n=nn; int T=nn*(nn-1)/2,k=0; memset(adj,0,sizeof adj);
  for(int i=1;i<nn;i++) for(int j=0;j<i;j++){ if((code>>(T-1-k))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; } }

// ---------- canonical form (same scheme as wowii.c, widened to 128 bits) ----------
static u64 col[MAXN]; static u128 best; static int T; static const u128 ONES=~(u128)0;
static inline u64 mix(u64 x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return x; }
static void refine(void){ for(int v=0;v<n;v++) col[v]=mix(PC(adj[v])+1);
  for(int it=0;it<n;it++){ u64 nc[MAXN]; for(int v=0;v<n;v++){ u64 s=0,t=0; for(int u=0;u<n;u++){ if(u==v)continue; if(adj[v]>>u&1) s+=mix(col[u]^0x9e3779b97f4a7c15ULL); else t+=mix(col[u]^0x7f4a7c159e3779b9ULL);} nc[v]=mix(col[v]*31+mix(s)*17+mix(t)); } memcpy(col,nc,sizeof(u64)*n);} }
static int perm[MAXN];
static void crec(int pos,u128 code,u32 used){
  if(pos==n){ if(code<best)best=code; return; }
  u64 mc=~0ULL; for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]<mc) mc=col[v];
  u32 rows[MAXN]; int cand[MAXN],nc=0; u32 mr=~0u;
  for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]==mc){ u32 r=0; for(int j=0;j<pos;j++) r=(r<<1)|(adj[v]>>perm[j]&1); rows[v]=r; if(r<mr)mr=r; }
  for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]==mc && rows[v]==mr){
    int twin=0; for(int k=0;k<nc;k++){int u=cand[k]; if((adj[u]&~(1u<<v))==(adj[v]&~(1u<<u))){twin=1;break;}}
    if(!twin) cand[nc++]=v; }
  u128 ncode=(code<<pos)|mr; int usedbits=pos*(pos+1)/2; u128 bp= best>>(T-usedbits);
  if(best!=ONES && ncode>bp) return;
  for(int k=0;k<nc;k++){ perm[pos]=cand[k]; crec(pos+1,ncode,used|1u<<cand[k]); }
}
static u128 canon(void){ T=n*(n-1)/2; refine(); best=ONES; crec(0,0,0); return best; }

// ---------- eccentricities ----------
static int ecc[MAXN];
static int eccs(void){ int D=0; for(int v=0;v<n;v++){ u32 reach=1u<<v,fr=reach; int d=0; while(1){ u32 nb=0; while(fr){int u=CTZ(fr);fr&=fr-1;nb|=adj[u];} nb&=~reach; if(!nb)break; d++; reach|=nb; fr=nb; } ecc[v]=d; if(d>D)D=d; } return D; }

// ---------- tree and maxl via subset DP ----------
static unsigned char ecnt[1<<MAXN], forest[1<<MAXN], alpha[1<<MAXN];
static void treemaxl(int*tree,int*maxl){ int N=1<<n; ecnt[0]=0; forest[0]=1; alpha[0]=0; int t=0;
  for(u32 m=1;m<(u32)N;m++){ int v=CTZ(m); u32 r=m&(m-1); int k=PC(m); int e=ecnt[r]+PC(adj[v]&r); ecnt[m]=e;
    int a1=alpha[r], a2=1+alpha[r&~adj[v]]; alpha[m]=a1>a2?a1:a2;
    int fo=0; if(e<k){ u32 x=m; while(x){int u=CTZ(x);x&=x-1; if(PC(adj[u]&m)<=1){ fo=forest[m^(1u<<u)]; break; } } } forest[m]=fo;
    if(fo && e==k-1 && k>t) t=k; }
  int ml=0; for(int v=0;v<n;v++){ int a=alpha[adj[v]]; if(a>ml)ml=a; } *tree=t; *maxl=ml; }
// maxl only (cheap prefilter): alpha of each neighbourhood by small recursion
static int alpha_set(u32 m){ if(!m) return 0; int v=CTZ(m); u32 r=m&(m-1); int a=alpha_set(r); u32 q=r&~adj[v]; if(1+PC(q)<=a) return a; int b=1+alpha_set(q); return a>b?a:b; }

static int conn(u32 m){ u32 reach=m&-m, fr=reach; while(fr){ u32 nb=0; while(fr){int v=CTZ(fr); fr&=fr-1; nb|=adj[v];} nb&=m&~reach; reach|=nb; fr=nb;} return reach==m; }
static void printg(void){ printf("n=%d edges:",n); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); }

int main(int argc,char**argv){ if(argc<4){fprintf(stderr,"usage: gen|all|chk N FILE [CAP]\n");return 1;}
  int N=atoi(argv[2]); FILE*fp=fopen(argv[3],"r"); if(!fp){perror("open");return 1;} u128 code;
  if(!strcmp(argv[1],"gen")||!strcmp(argv[1],"all")){ int filt=!strcmp(argv[1],"gen"); int K=argc>5?atoi(argv[4]):1, R=argc>5?atoi(argv[5]):0; long idx=0;
    while(readcode(fp,&code)){ if((idx++)%K!=R) continue; decode(code,N-1); u32 base[MAXN]; memcpy(base,adj,sizeof adj);
      for(u32 s=1;s<(1u<<(N-1));s++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=s; for(int j=0;j<N-1;j++) if(s>>j&1) adj[j]|=1u<<(N-1);
        if(filt && eccs()<4) continue; printcode(canon()); } } }
  else if(!strcmp(argv[1],"dfilt")){ while(readcode(fp,&code)){ decode(code,N); if(eccs()>=4) printcode(code); } }
  else if(!strcmp(argv[1],"cfilt")){ while(readcode(fp,&code)){ decode(code,N); int D=eccs(); int t,m; treemaxl(&t,&m); if(2*t<3*D-1) printcode(code); } }
  else if(!strcmp(argv[1],"cgen")){ int K=argc>5?atoi(argv[4]):1, R=argc>5?atoi(argv[5]):0; long idx=0; int B=N-1; u32 vb=1u<<B;
    while(readcode(fp,&code)){ if((idx++)%K!=R) continue; decode(code,B); int tb,mb; treemaxl(&tb,&mb); u32 base[MAXN]; memcpy(base,adj,sizeof adj);
      for(u32 s=1;s<vb;s++){ memcpy(adj,base,sizeof adj); n=N; adj[B]=s; for(int j=0;j<B;j++) if(s>>j&1) adj[j]|=vb;
        int D=eccs(); if(2*tb>=3*D-1) continue; int tbest=tb, bad=0;
        for(u32 M=1;M<vb;M++){ if(!forest[M]) continue; int k=PC(M); if(k+1<=tbest) continue; if(PC(M&s)!=k-ecnt[M]) continue;
          if(!conn(M|vb)) continue; tbest=k+1; if(2*tbest>=3*D-1){bad=1;break;} }
        if(!bad) printcode(canon()); } } }
  else if(!strcmp(argv[1],"c2filt")){ while(readcode(fp,&code)){ decode(code,N); int D=eccs(); int ml=0; for(int v=0;v<n;v++){ int a=alpha_set(adj[v]); if(a>ml)ml=a; } if(3*D+ml<=3*(ml+1)) continue; int t,m; treemaxl(&t,&m); if(3*D+m>3*t) printcode(code); } }
  else if(!strcmp(argv[1],"sfilt")){ int CAP=atoi(argv[4]); while(readcode(fp,&code)){ decode(code,N); int D=eccs(); int S=0; for(int v=0;v<n;v++) S+=ecc[v]; int j=CAP-n; if(3*(S+j*D)<=(n+j)*5) continue; int t,m; treemaxl(&t,&m); if(3*(S+j*D)>(n+j)*(2*t+1)) printcode(code); } }
  else if(!strcmp(argv[1],"sgen")){ int CAP=atoi(argv[4]); int K=argc>6?atoi(argv[5]):1, R=argc>6?atoi(argv[6]):0; long idx=0; int B=N-1; u32 vb=1u<<B; int j=CAP-N;
    while(readcode(fp,&code)){ if((idx++)%K!=R) continue; decode(code,B); int tb,mb; treemaxl(&tb,&mb); u32 base[MAXN]; memcpy(base,adj,sizeof adj);
      for(u32 s=1;s<vb;s++){ memcpy(adj,base,sizeof adj); n=N; adj[B]=s; for(int q=0;q<B;q++) if(s>>q&1) adj[q]|=vb;
        int D=eccs(); if(2*tb>=3*D-1) continue; int S=0; for(int v=0;v<N;v++) S+=ecc[v]; long L=3L*(S+(long)j*D);
        if(L<=(long)(N+j)*(2*tb+1)) continue; int tbest=tb, bad=0;
        for(u32 M=1;M<vb;M++){ if(!forest[M]) continue; int k=PC(M); if(k+1<=tbest) continue; if(PC(M&s)!=k-ecnt[M]) continue;
          if(!conn(M|vb)) continue; tbest=k+1; if(2*tbest>=3*D-1 || L<=(long)(N+j)*(2*tbest+1)){bad=1;break;} }
        if(!bad) printcode(canon()); } } }
  else if(!strcmp(argv[1],"inv72")){ while(readcode(fp,&code)){ decode(code,N); int D=eccs(); int S=0; for(int v=0;v<n;v++) S+=ecc[v]; int t,m; treemaxl(&t,&m); printf("%d %d %d %d\n",t,m,S,D); } }
  else if(!strcmp(argv[1],"chk")){ int CAP=argc>4?atoi(argv[4]):16; long cnt=0,pass=0,direct=0; long bestN=1L<<40; long hist[64]={0};
    while(readcode(fp,&code)){ decode(code,N); cnt++; int D=eccs(); int S=0; for(int v=0;v<n;v++) S+=ecc[v];
      // prefilter: any counterexample (direct or blown up) needs D + maxl/3 > tree >= max(D+1, maxl+1)
      int ml=0; for(int v=0;v<n;v++){ int a=alpha_set(adj[v]); if(a>ml)ml=a; } if(ml<4) continue; if(3*D+ml<=3*(ml+1)) continue;
      pass++; int t,m; treemaxl(&t,&m); if(m!=ml){ fprintf(stderr,"maxl mismatch\n"); return 2; }
      if(3*S+n*m>3*n*t){ direct++; printf("DIRECT COUNTEREXAMPLE: "); printg(); printf(" | tree=%d maxl=%d sumecc=%d\n",t,m,S); fflush(stdout); }
      int th=m-3*(t-D); if(th<=0) continue; long def3=3L*((long)n*D-S); long NN=def3/th+1; if(NN<n)NN=n; if(NN<64) hist[NN]++;
      if(NN<bestN) bestN=NN; if(NN<=CAP){ printf("order %ld: ",NN); printg(); printf(" | D=%d tree=%d maxl=%d sumecc=%d\n",D,t,m,S); fflush(stdout);} }
    if(bestN<(1L<<40)) fprintf(stderr,"chk n=%d: graphs %ld, passed prefilter %ld, direct counterexamples %ld, best blow-up order %ld\n",N,cnt,pass,direct,bestN);
    else fprintf(stderr,"chk n=%d: graphs %ld, passed prefilter %ld, direct counterexamples %ld, best blow-up order none\n",N,cnt,pass,direct);
    for(int i=0;i<64;i++) if(hist[i]) fprintf(stderr,"  blow-up order %d: %ld skeletons\n",i,hist[i]); }
  return 0; }
