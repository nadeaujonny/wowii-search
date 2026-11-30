// Fast checker for the 6 open WOWII conjectures as formalized in
// google-deepmind/formal-conjectures (40, 72, 84, 133, 189, 199),
// plus an isomorph-free generator of small connected graphs (own code, no nauty).
//
// Graph code: row-major lower triangle; for i=1..n-1, j=0..i-1 one bit, first pair = highest bit.
//
// Modes:
//   gen N FILE          read codes of connected (N-1)-vertex graphs, print canonical codes of
//                       connected N-vertex one-vertex extensions (with duplicates; pipe to sort -u)
//   check N FILE        check all graphs (codes) in FILE
//   ext N FILE K R      read (N-1)-vertex codes, take lines with index%K==R, extend by one vertex in
//                       all ways (each N-vertex connected graph is hit at least once), check each
//   inv N FILE          print invariants of every graph in FILE (for cross-checking)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned int u32; typedef unsigned long long u64;
#define MAXN 16
static int n; static u32 adj[MAXN];
#define PC __builtin_popcount
#define CTZ __builtin_ctz

static void decode(u64 code, int nn){ n=nn; int T=nn*(nn-1)/2, k=0; memset(adj,0,sizeof adj);
  for(int i=1;i<nn;i++) for(int j=0;j<i;j++){ if(code>>(T-1-k)&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; } }

// ---------- canonical form ----------
static u64 col[MAXN]; static u64 best; static int T;
static inline u64 mix(u64 x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return x; }
static void refine(void){ for(int v=0;v<n;v++) col[v]=mix(PC(adj[v])+1);
  for(int it=0;it<n;it++){ u64 nc[MAXN]; for(int v=0;v<n;v++){ u64 s=0,t=0; for(int u=0;u<n;u++){ if(u==v)continue; if(adj[v]>>u&1) s+=mix(col[u]^0x9e3779b97f4a7c15ULL); else t+=mix(col[u]^0x7f4a7c159e3779b9ULL);} nc[v]=mix(col[v]*31+mix(s)*17+mix(t)); } memcpy(col,nc,sizeof(u64)*n);} }
static int perm[MAXN];
static void crec(int pos,u64 code,u32 used){
  if(pos==n){ if(code<best)best=code; return; }
  u64 mc=~0ULL; for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]<mc) mc=col[v];
  u32 rows[MAXN]; int cand[MAXN],nc=0; u32 mr=~0u;
  for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]==mc){ u32 r=0; for(int j=0;j<pos;j++) r=(r<<1)|(adj[v]>>perm[j]&1); rows[v]=r; if(r<mr)mr=r; }
  for(int v=0;v<n;v++) if(!(used>>v&1) && col[v]==mc && rows[v]==mr){
    int twin=0; for(int k=0;k<nc;k++){int u=cand[k]; if((adj[u]&~(1u<<v))==(adj[v]&~(1u<<u))){twin=1;break;}}
    if(!twin) cand[nc++]=v; }
  u64 ncode=(code<<pos)|mr; int usedbits=pos*(pos+1)/2; u64 bp= best>>(T-usedbits);
  if(best!=~0ULL && ncode>bp) return;
  for(int k=0;k<nc;k++){ perm[pos]=cand[k]; crec(pos+1,ncode,used|1u<<cand[k]); }
}
static u64 canon(void){ T=n*(n-1)/2; refine(); best=~0ULL; crec(0,0,0); return best; }

// ---------- invariants ----------
#define MAXS (1<<MAXN)
static unsigned char ecnt[MAXS], forest[MAXS], alpha[MAXS];
static u32 endm[MAXS];
static int dist[MAXN][MAXN];
typedef struct { int f,b,p,tree,path,rad,kappa,maxl,suml,sumecc,maxde,sigma,delta,ham,c4; } Inv;

static int isconn(u32 m){ if(!m) return 0; u32 reach=m&-m, fr=reach; while(fr){ u32 nb=0; while(fr){int v=CTZ(fr); fr&=fr-1; nb|=adj[v];} nb&=m&~reach; reach|=nb; fr=nb;} return reach==m; }
static int isbip(u32 m){ u32 rem=m; while(rem){ u32 s=rem&-rem,A=s,B=0,fa=s;
    while(1){ u32 nb=0,t=fa; while(t){int v=CTZ(t);t&=t-1;nb|=adj[v];} nb&=m; if(nb&A) return 0; u32 nb2=nb&~B; B|=nb; if(!nb2)break;
      u32 nc=0; t=nb2; while(t){int v=CTZ(t);t&=t-1;nc|=adj[v];} nc&=m; if(nc&B) return 0; fa=nc&~A; A|=nc; if(!fa)break; }
    rem&=~(A|B);} return 1; }
// Hamiltonian path: quick DFS with budget, returns 1 found, 0 not found within budget
static long hbudget; static u32 hfull;
static int hdfs(int v,u32 vis){ if(vis==hfull) return 1; if(--hbudget<0) return 0;
  u32 c=adj[v]&~vis; // order by fewest onward options
  int order[MAXN],key[MAXN],k=0; while(c){int w=CTZ(c);c&=c-1; order[k]=w; key[k]=PC(adj[w]&~vis); k++;}
  for(int i=1;i<k;i++){int o=order[i],kk=key[i],j=i-1; while(j>=0&&key[j]>kk){order[j+1]=order[j];key[j+1]=key[j];j--;} order[j+1]=o;key[j+1]=kk;}
  for(int i=0;i<k;i++) if(hdfs(order[i],vis|1u<<order[i])) return 1; return 0; }
static void hamdp(void){ int N=1<<n; memset(endm,0,sizeof(u32)*N); for(int v=0;v<n;v++) endm[1u<<v]=1u<<v;
  for(int m=1;m<N;m++){ u32 e=endm[m]; while(e){int v=CTZ(e); e&=e-1; u32 nx=adj[v]&~m; while(nx){int w=CTZ(nx); nx&=nx-1; endm[m|1u<<w]|=1u<<w;}} } }
static int hamstate; // -1 unknown, 0 no, 1 yes ; dp computed flag
static int dpdone;
static int hampath(void){ if(hamstate>=0) return hamstate; hfull=(1u<<n)-1;
  // start from min degree vertices first
  for(int tries=0;tries<n;tries++){ int v=-1,bd=99; for(int u=0;u<n;u++){ int d=PC(adj[u]); if(d<bd && !(tries && 0)){ } }
    (void)v;(void)bd; break; }
  int ord[MAXN]; for(int i=0;i<n;i++)ord[i]=i; for(int i=1;i<n;i++){int o=ord[i],j=i-1; while(j>=0&&PC(adj[ord[j]])>PC(adj[o])){ord[j+1]=ord[j];j--;} ord[j+1]=o;}
  for(int i=0;i<n;i++){ hbudget=200; if(hdfs(ord[i],1u<<ord[i])) return hamstate=1; }
  hamdp(); dpdone=1; return hamstate=(endm[(1u<<n)-1]!=0); }
static int pathcover(void){ if(hampath()) return 1; if(!dpdone){hamdp();dpdone=1;} int N=1<<n; static unsigned char dp[MAXS]; dp[0]=0;
  for(int m=1;m<N;m++){ u32 low=m&-m, rest=m^low, sub=rest; int bestv=99; while(1){ u32 part=sub|low; if(endm[part] && dp[m^part]+1<bestv) bestv=dp[m^part]+1; if(!sub)break; sub=(sub-1)&rest; } dp[m]=bestv; }
  return dp[N-1]; }

static void compute(Inv *I, int need_p){ int N=1<<n; u32 full=N-1; hamstate=-1; dpdone=0;
  int deg[MAXN]; for(int v=0;v<n;v++) deg[v]=PC(adj[v]);
  // distances
  int sumecc=0,rad=99,maxde=0; for(int v=0;v<n;v++){ u32 reach=1u<<v,fr=reach; int d=0,de=1; dist[v][v]=0; while(1){ u32 nb=0; while(fr){int u=CTZ(fr);fr&=fr-1;nb|=adj[u];} nb&=~reach; if(!nb)break; d++; u32 t=nb; while(t){int u=CTZ(t);t&=t-1;dist[v][u]=d;} if(!(d&1)) de+=PC(nb); reach|=nb; fr=nb; } sumecc+=d; if(d<rad)rad=d; if(de>maxde)maxde=de; }
  I->sumecc=sumecc; I->rad=rad; I->maxde=maxde;
  int s1=99,s2=99; for(int v=0;v<n;v++){ if(deg[v]<s1){s2=s1;s1=deg[v];} else if(deg[v]<s2) s2=deg[v]; } I->delta=s1; I->sigma=s2;
  int c4=0; for(int u=0;u<n&&!c4;u++) for(int v=u+1;v<n;v++) if(PC(adj[u]&adj[v])>=2){c4=1;break;} I->c4=c4;
  ecnt[0]=0; forest[0]=1; alpha[0]=0; int f=0,b=0,tree=0,path=0,kappa=n-1;
  for(u32 m=1;m<(u32)N;m++){ int v=CTZ(m); u32 r=m&(m-1); int k=PC(m); int e=ecnt[r]+PC(adj[v]&r); ecnt[m]=e;
    int a1=alpha[r], a2=1+alpha[r&~adj[v]]; alpha[m]=a1>a2?a1:a2;
    int fo=0; if(e<k){ u32 t=m; while(t){int u=CTZ(t);t&=t-1; if(PC(adj[u]&m)<=1){ fo=forest[m^(1u<<u)]; break; } } } forest[m]=fo;
    if(fo){ if(k>f)f=k; if(e==k-1){ if(k>tree)tree=k; if(k>path){ int ok=1; u32 t=m; while(t){int u=CTZ(t);t&=t-1; if(PC(adj[u]&m)>2){ok=0;break;}} if(ok)path=k; } } }
    if(n-k<kappa && !isconn(m)) kappa=n-k;
  }
  // largest induced bipartite: try sizes descending from n
  b=f; for(u32 m=full;m>=1;m--){ int k=PC(m); if(k>b && isbip(m)) b=k; if(m==1)break; }
  I->f=f; I->b=b; I->tree=tree; I->path=path; I->kappa=kappa;
  int maxl=0,suml=0; for(int v=0;v<n;v++){ int a=alpha[adj[v]]; suml+=a; if(a>maxl)maxl=a; } I->maxl=maxl; I->suml=suml;
  I->ham=-1; I->p=-1;
  if(need_p){ I->p=pathcover(); I->ham=hampath(); }
}

static long cnt=0, viol[6]; static long tight[6];
static const int cid[6]={40,72,84,133,189,199};
static void printg(void){ printf("n=%d edges:",n); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); }
static void report(int k,Inv*I){ viol[k]++; printf("COUNTEREXAMPLE conj %d: ",cid[k]); printg();
  printf(" | f=%d b=%d p=%d tree=%d path=%d rad=%d kappa=%d maxl=%d suml=%d sumecc=%d maxde=%d sigma=%d delta=%d ham=%d c4=%d\n",I->f,I->b,I->p,I->tree,I->path,I->rad,I->kappa,I->maxl,I->suml,I->sumecc,I->maxde,I->sigma,I->delta,I->ham,I->c4); fflush(stdout); }
static void checkgraph(void){ Inv I; compute(&I,0); cnt++;
  // 40: violation iff p >= 2f-b
  { int t=2*I.f-I.b; if(t<=1){ I.p=pathcover(); report(0,&I);} else { int h=hampath(); if(!h){ if(t<=2){I.p=pathcover();report(0,&I);} else { int p=pathcover(); I.p=p; if(p>=t) report(0,&I); else if(p==t-1) tight[0]++; } } else if(t==2) tight[0]++; } }
  // 72: 3*sumecc + n*maxl <= 3*n*tree
  { int lhs=3*I.sumecc+n*I.maxl, rhs=3*n*I.tree; if(lhs>rhs) report(1,&I); else if(lhs+3*n>rhs) tight[1]++; }
  // 84: 2 rad <= delta*tree
  { if(2*I.rad>I.delta*I.tree) report(2,&I); else if(2*I.rad==I.delta*I.tree) tight[2]++; }
  // 133
  { int lhs,rhs=I.path*n; if(I.c4) lhs=(I.rad+1)*n; else lhs=I.rad*n+I.suml; if(lhs>rhs) report(3,&I); else if(lhs==rhs) tight[3]++; }
  // 189
  { if(I.maxde<=1+I.sigma){ tight[4]++; if(!hampath()){ I.ham=0; report(4,&I);} } }
  // 199
  { int t=I.tree-2; if(t<0)t=0; if(t<=I.kappa){ tight[5]++; if(!hampath()){ I.ham=0; report(5,&I);} } }
}


// ---------------- simulated annealing on the slack of one conjecture ----------------
static unsigned long long rs=88172645463325252ULL; static inline unsigned long long rnd(void){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }
static int gconn(void){ return isconn((1u<<n)-1); }
// returns slack scaled to integers; violation iff slack<0 (72) or <=0 handled by caller threshold
static double slack(int which,int *viol){ Inv I; compute(&I,0); *viol=0; double s=0;
  if(which==72){ int lhs=3*I.sumecc+n*I.maxl, rhs=3*n*I.tree; s=(double)(rhs-lhs)/(3.0*n); if(lhs>rhs)*viol=1; }
  else if(which==40){ int p=pathcover(); s=2*I.f-I.b-p; if(s<=0)*viol=1; s+= (p==1?0.5:0); }
  else if(which==199){ int h=hampath(); int t=I.tree-2; if(t<0)t=0; if(h){ s=50+ (t-I.kappa); } else { s=t-I.kappa; if(s<=0)*viol=1; } }
  else if(which==189){ int h=hampath(); if(h){ s=50+(I.maxde-1-I.sigma); } else { s=I.maxde-1-I.sigma; if(s<=0)*viol=1; } }
  else if(which==84){ if(I.delta!=1) s=50+I.tree-2*I.rad; else { s=I.tree-2*I.rad; if(s<0)*viol=1; } }
  return s; }
int main(int argc,char**argv){ int which=atoi(argv[1]); n=atoi(argv[2]); long iters=atol(argv[3]); rs^=atol(argv[4])*0x9E3779B97F4A7C15ULL; int restarts=atoi(argv[5]);
  double gbest=1e9; for(int rr=0;rr<restarts;rr++){
    // random start: for Hamiltonian-path conjectures start from a nontraceable graph K_{m,m+2}-like plus noise
    memset(adj,0,sizeof adj);
    if(which==199||which==189){ int m=(n-2)/2; for(int i=0;i<m;i++)for(int j=m;j<n;j++){adj[i]|=1u<<j;adj[j]|=1u<<i;} }
    else { double pr=0.15+0.6*urand(); do{ memset(adj,0,sizeof adj); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(urand()<pr){adj[i]|=1u<<j;adj[j]|=1u<<i;} }while(!gconn()); }
    int v; double cur=slack(which,&v); double T0=1.0;
    for(long it=0;it<iters;it++){ double T=T0*(1.0-(double)it/iters)+0.02; int i=rnd()%n,j=rnd()%n; if(i==j)continue; adj[i]^=1u<<j; adj[j]^=1u<<i; if(!gconn()){adj[i]^=1u<<j; adj[j]^=1u<<i; continue;}
      double s=slack(which,&v); if(v){ printf("COUNTEREXAMPLE conj %d: ",which); printg(); printf(" | slack=%g\n",s); fflush(stdout); return 0; }
      if(s<=cur || urand()<exp((cur-s)/T)){ cur=s; if(cur<gbest){ gbest=cur; printf("conj %d n=%d new best slack %.4f: ",which,n,cur); printg(); printf("\n"); fflush(stdout);} } else { adj[i]^=1u<<j; adj[j]^=1u<<i; } }
  }
  fprintf(stderr,"conj %d n=%d: no violation; best slack %.4f\n",which,n,gbest); return 0; }
