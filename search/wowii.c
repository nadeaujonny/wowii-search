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
typedef unsigned int u32; typedef unsigned long long u64;
#define MAXN 13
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


// ---- conj 84 via pendant attachment: G = G' + pendant u at w, for every w ----
static long pcnt=0,pviol=0,ptight=0;
static void pendcheck(void){ int N=1<<n; int tt[MAXN]; int tree=0; for(int v=0;v<n;v++)tt[v]=0;
  int ecc[MAXN]; for(int v=0;v<n;v++){ u32 reach=1u<<v,fr=reach; int d=0; dist[v][v]=0; while(1){u32 nb=0; while(fr){int u=CTZ(fr);fr&=fr-1;nb|=adj[u];} nb&=~reach; if(!nb)break; d++; u32 t=nb; while(t){int u=CTZ(t);t&=t-1;dist[v][u]=d;} reach|=nb; fr=nb;} ecc[v]=d; }
  ecnt[0]=0; forest[0]=1;
  for(u32 m=1;m<(u32)N;m++){ int v=CTZ(m); u32 r=m&(m-1); int k=PC(m); int e=ecnt[r]+PC(adj[v]&r); ecnt[m]=e; int fo=0;
    if(e<k){ u32 t=m; while(t){int u=CTZ(t);t&=t-1; if(PC(adj[u]&m)<=1){fo=forest[m^(1u<<u)];break;}} } forest[m]=fo;
    if(fo && e==k-1){ if(k>tree)tree=k; u32 t=m; while(t){int u=CTZ(t);t&=t-1; if(k>tt[u])tt[u]=k;} } }
  for(int w=0;w<n;w++){ pcnt++; int rad=ecc[w]+1; for(int x=0;x<n;x++){ int e=ecc[x]; if(dist[x][w]+1>e)e=dist[x][w]+1; if(e<rad)rad=e; }
    int tg=tree>tt[w]+1?tree:tt[w]+1; if(tg<2*rad){ pviol++; printf("COUNTEREXAMPLE conj 84: pendant at %d of ",w); printg(); printf(" | rad=%d tree=%d\n",rad,tg); fflush(stdout);} else if(tg==2*rad) ptight++; } }

// ---- conj 72 blow-up scan: best counterexample order obtainable by replacing one peripheral vertex by a clique ----
static long bl_best[MAXN+1]; static int bl_init=0;
static void blowcheck(void){ if(!bl_init){ for(int i=0;i<=MAXN;i++) bl_best[i]=1L<<40; bl_init=1; } Inv I; compute(&I,0); int D=0; for(int v=0;v<n;v++){ int e=0; for(int w=0;w<n;w++) if(dist[v][w]>e) e=dist[v][w]; if(e>D)D=e; }
  int th=I.maxl-3*(I.tree-D); if(th<=0) return; long def3=3L*((long)n*D-I.sumecc); long N=def3/th+1; if(N<n)N=n; // need N*th > 3*def
  if(N<bl_best[n]){ bl_best[n]=N; printf("skeleton n=%d gives counterexample order %ld (D=%d tree=%d maxl=%d sumecc=%d): ",n,N,D,I.tree,I.maxl,I.sumecc); printg(); printf("\n"); fflush(stdout);} }

// ---- conj 199 blow-up scan: skeleton H, heavy set X (each heavy vertex = large clique of true twins) ----
static long b199_cnt=0,b199_hyp=0,b199_viol=0;
static int walk_exists(u32 X){ int N=1<<n; static u32 reach[MAXS]; memset(reach,0,sizeof(u32)*N); for(int v=0;v<n;v++) reach[1u<<v]=1u<<v; u32 full=N-1;
  for(u32 m=1;m<(u32)N;m++){ u32 r=reach[m]; if(!r) continue; // closure through heavy visited vertices
    u32 hv=m&X; while(1){ u32 nb=0,t=r; while(t){int v=CTZ(t);t&=t-1;nb|=adj[v];} u32 add=nb&hv&~r; if(!add)break; r|=add; } reach[m]=r; if(m==full) return 1;
    u32 t=r; u32 nb=0; while(t){int v=CTZ(t);t&=t-1;nb|=adj[v];} nb&=~m; while(nb){int u=CTZ(nb);nb&=nb-1; reach[m|1u<<u]|=1u<<u;} }
  return reach[full]!=0; }
static void blow199(void){ int N=1<<n; u32 full=N-1; Inv I; compute(&I,0); int t=I.tree-2; if(t<0)t=0; if(I.tree<3) return;
  // list of disconnecting sets by size is implicit: for heavy set X, kappa_w = min |R|, R subset of light, H-R disconnected
  static unsigned char disc[MAXS]; for(u32 R=0;R<(u32)N;R++){ u32 rest=full&~R; disc[R]= (PC(rest)>=2 && !isconn(rest)); }
  for(u32 X=1;X<(u32)N;X++){ b199_cnt++; u32 L=full&~X; int kw=99; // enumerate subsets R of L
    u32 R=L; while(1){ if(disc[R] && PC(R)<kw) kw=PC(R); if(!R)break; R=(R-1)&L; }
    if(t>kw) continue; b199_hyp++; if(!walk_exists(X)){ b199_viol++; printf("COUNTEREXAMPLE FAMILY conj 199: skeleton "); printg(); printf(" | heavy mask=%u tree=%d kappa_w=%d\n",X,I.tree,kw); fflush(stdout);} } }

// ---- conj 189 blow-up scan: heavy vertices become cliques of size mm (mm >= n so the walk test decides traceability) ----
static long b189_cnt=0,b189_hyp=0,b189_viol=0;
static void blow189(void){ int N=1<<n; u32 full=N-1; Inv I; compute(&I,0);
  for(u32 X=1;X<(u32)N;X++){ for(int rep=0;rep<3;rep++){ int mm= rep==0? n : (rep==1? n+1 : 5*n); b189_cnt++;
      long de=0; long dmin1=1L<<40,dmin2=1L<<40; // two smallest degrees with multiplicity
      for(int v=0;v<n;v++){ long wv=(X>>v&1)?mm:1; long e=1,d=wv-1; for(int u=0;u<n;u++){ if(u==v)continue; long wu=(X>>u&1)?mm:1; if(!(dist[v][u]&1)) e+=wu; if(adj[v]>>u&1) d+=wu; }
        if(e>de)de=e; for(long c=0;c<(wv>=2?2:1);c++){ if(d<dmin1){dmin2=dmin1;dmin1=d;} else if(d<dmin2) dmin2=d; } }
      if(de>1+dmin2) continue; b189_hyp++; if(!walk_exists(X)){ b189_viol++; printf("COUNTEREXAMPLE FAMILY conj 189: skeleton "); printg(); printf(" | heavy mask=%u clique size=%d maxdisteven=%ld sigma=%ld\n",X,mm,de,dmin2); fflush(stdout);} } } }

int main(int argc,char**argv){ if(argc<4){fprintf(stderr,"usage\n");return 1;} int N=atoi(argv[2]); FILE*fp=fopen(argv[3],"r"); if(!fp){perror("open");return 1;} u64 code;
  if(!strcmp(argv[1],"gen")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N-1); u32 base[MAXN]; memcpy(base,adj,sizeof adj); for(u32 s=1;s<(1u<<(N-1));s++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=s; for(int j=0;j<N-1;j++) if(s>>j&1) adj[j]|=1u<<(N-1); printf("%llu\n",canon()); } } }
  else if(!strcmp(argv[1],"check")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); checkgraph(); } }
  else if(!strcmp(argv[1],"blow")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); blowcheck(); } }
  else if(!strcmp(argv[1],"blow199")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); blow199(); } fprintf(stderr,"blow199: patterns %ld, hypothesis holds %ld, violations %ld\n",b199_cnt,b199_hyp,b199_viol); }
  else if(!strcmp(argv[1],"blow189")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); blow189(); } fprintf(stderr,"blow189: patterns %ld, hypothesis holds %ld, violations %ld\n",b189_cnt,b189_hyp,b189_viol); }
  else if(!strcmp(argv[1],"pendlist")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); pendcheck(); } }
  else if(!strcmp(argv[1],"inv")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); Inv I; compute(&I,1); printg(); printf(" | %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\n",I.f,I.b,I.p,I.tree,I.path,I.rad,I.kappa,I.maxl,I.suml,I.sumecc,I.maxde,I.sigma,I.delta,I.ham,I.c4); } return 0; }
  else if(!strcmp(argv[1],"ext")||!strcmp(argv[1],"pend")||!strcmp(argv[1],"extcanon")||!strcmp(argv[1],"extblow")){ int blowmode=!strcmp(argv[1],"extblow"); int pendmode=!strcmp(argv[1],"pend"), canonmode=!strcmp(argv[1],"extcanon"); int K=atoi(argv[4]),R=atoi(argv[5]); long idx=0; long gen=0; while(fscanf(fp,"%llu",&code)==1){ if((idx++)%K!=R) continue; decode(code,N-1); u32 base[MAXN]; memcpy(base,adj,sizeof adj);
      for(u32 s=1;s<(1u<<(N-1));s++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=s; for(int j=0;j<N-1;j++) if(s>>j&1) adj[j]|=1u<<(N-1);
        // duplicate reduction: skip if some vertex w of smaller degree than the new vertex is non-cut
        int d=PC(s), skip=0; u32 full=(1u<<N)-1; for(int w=0;w<N-1&&!skip;w++) if(PC(adj[w])<d && isconn(full^(1u<<w))) skip=1; if(skip) continue; gen++; if(blowmode) blowcheck(); else if(pendmode) pendcheck(); else if(canonmode) printf("%llu\n",canon()); else checkgraph(); } }
    fprintf(stderr,"extended graphs checked: %ld\n",gen); }
  fprintf(stderr,"pendant graphs: %ld viol84=%ld tight=%ld\n",pcnt,pviol,ptight); fprintf(stderr,"checked %ld graphs; violations:",cnt); for(int k=0;k<6;k++) fprintf(stderr," c%d=%ld",cid[k],viol[k]); fprintf(stderr,"\n near-tight / hypothesis-active counts:"); for(int k=0;k<6;k++) fprintf(stderr," c%d=%ld",cid[k],tight[k]); fprintf(stderr,"\n"); return 0; }
