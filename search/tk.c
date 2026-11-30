// Exhaustive search for WOWII conjecture 133 on connected C4-free graphs.
// (If G contains a 4-cycle the conjecture reads path >= rad+1, which follows from the
//  Erdos-Saks-Sos theorem path >= 2 rad - 1, so only C4-free graphs matter.)
// For C4-free G:  l(v) = deg(v) - #edges inside N(v);  conjecture: path(G) >= rad(G) + avg l(v).
//
// Modes:
//   gen N FILE      read codes of connected C4-free (N-1)-vertex graphs, print canonical codes of
//                   all connected C4-free one-vertex extensions (dups; pipe to sort -u)
//   check N FILE    check graphs in FILE
//   ext N FILE K R  extend lines idx%K==R of FILE by one vertex (with duplicate reduction) and check
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned int u32; typedef unsigned long long u64; typedef unsigned __int128 u128;
#define MAXN 20
static int n; static u32 adj[MAXN];
#define PC __builtin_popcount
#define CTZ __builtin_ctz
static void decode(u128 code,int nn){ n=nn; int T=nn*(nn-1)/2,k=0; memset(adj,0,sizeof adj);
  for(int i=1;i<nn;i++)for(int j=0;j<i;j++){ if((code>>(T-1-k))&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; } }
static int readcode(FILE*fp,u128*c){ char s[64]; if(fscanf(fp,"%40s",s)!=1) return 0; u128 v=0; for(char*p=s;*p;p++){ int d=(*p>='a')?(*p-'a'+10):(*p-'0'); v=(v<<4)|d; } *c=v; return 1; }
static void printcode(u128 c){ printf("%016llx%016llx\n",(u64)(c>>64),(u64)c); }
// ----- canonical form -----
static u64 col[MAXN]; static u128 best; static int T; static int perm[MAXN];
static const u128 NONE=~(u128)0;
static inline u64 mix(u64 x){ x^=x>>33; x*=0xff51afd7ed558ccdULL; x^=x>>33; x*=0xc4ceb9fe1a85ec53ULL; x^=x>>33; return x; }
static void refine(void){ for(int v=0;v<n;v++) col[v]=mix(PC(adj[v])+1);
  for(int it=0;it<n;it++){ u64 nc[MAXN]; for(int v=0;v<n;v++){ u64 s=0,t=0; for(int u=0;u<n;u++){ if(u==v)continue; if(adj[v]>>u&1) s+=mix(col[u]^0x9e3779b97f4a7c15ULL); else t+=mix(col[u]^0x7f4a7c159e3779b9ULL);} nc[v]=mix(col[v]*31+mix(s)*17+mix(t)); } memcpy(col,nc,sizeof(u64)*n);} }
static void crec(int pos,u128 code,u32 used){ if(pos==n){ if(code<best)best=code; return; }
  u64 mc=~0ULL; for(int v=0;v<n;v++) if(!(used>>v&1)&&col[v]<mc) mc=col[v];
  u32 rows[MAXN]; int cand[MAXN],nc=0; u32 mr=~0u;
  for(int v=0;v<n;v++) if(!(used>>v&1)&&col[v]==mc){ u32 r=0; for(int j=0;j<pos;j++) r=(r<<1)|(adj[v]>>perm[j]&1); rows[v]=r; if(r<mr)mr=r; }
  for(int v=0;v<n;v++) if(!(used>>v&1)&&col[v]==mc&&rows[v]==mr){ int twin=0; for(int k=0;k<nc;k++){int u=cand[k]; if((adj[u]&~(1u<<v))==(adj[v]&~(1u<<u))){twin=1;break;}} if(!twin)cand[nc++]=v; }
  u128 ncode=(code<<pos)|mr; int ub=pos*(pos+1)/2; if(best!=NONE){ u128 bp=best>>(T-ub); if(ncode>bp) return; }
  for(int k=0;k<nc;k++){ perm[pos]=cand[k]; crec(pos+1,ncode,used|1u<<cand[k]); } }
static u128 canon(void){ T=n*(n-1)/2; refine(); best=NONE; crec(0,0,0); return best; }

// ----- class T_k: connected graphs with no induced tree on k+1 vertices (hereditary) -----
static int KT; // forbidden tree order = KT+1
static int isconn(u32 m){ if(!m)return 0; u32 reach=m&-m,fr=reach; while(fr){u32 nb=0; while(fr){int v=CTZ(fr);fr&=fr-1;nb|=adj[v];} nb&=m&~reach; reach|=nb; fr=nb;} return reach==m; }
static int edges_in(u32 m){ int e=0; u32 t=m; while(t){int v=CTZ(t);t&=t-1; e+=PC(adj[v]&m);} return e/2; }
// is there an induced tree with exactly q vertices containing vertex v (v = n-1)?
static int tree_through_last(int q){ int v=n-1; u32 lim=1u<<(n-1); if(q-1>n-1) return 0; if(q==1) return 1;
  u32 c=(1u<<(q-1))-1; while(c<lim){ u32 m=c|(1u<<v); if(edges_in(m)==q-1 && isconn(m)) return 1; u32 x=c&-c,y=c+x; c=(((c&~y)/x)>>1)|y; } return 0; }
static int radius(void){ int rad=99; for(int v=0;v<n;v++){ u32 reach=1u<<v,fr=reach; int d=0; while(1){u32 nb=0; while(fr){int u=CTZ(fr);fr&=fr-1;nb|=adj[u];} nb&=~reach; if(!nb)break; d++; reach|=nb; fr=nb;} if(d<rad)rad=d; } return rad; }
static void printg(void){ printf("n=%d edges:",n); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); }
int main(int argc,char**argv){ if(argc<5)return 1; KT=atoi(argv[2]); int N=atoi(argv[3]); FILE*fp=fopen(argv[4],"r"); if(!fp){perror("open");return 1;} u128 code; u32 base[MAXN];
  if(!strcmp(argv[1],"gen")){ while(readcode(fp,&code)){ decode(code,N-1); memcpy(base,adj,sizeof adj);
      for(u32 S=1;S<(1u<<(N-1));S++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=S; for(int j=0;j<N-1;j++) if(S>>j&1) adj[j]|=1u<<(N-1); if(!tree_through_last(KT+1)) printcode(canon()); } } return 0; }
  // pend: for each graph in class file (N-1 vertices) attach a pendant at each w; report if still in class and radius >= (KT+1)/2
  if(!strcmp(argv[1],"pend")){ long cnt=0,inclass=0,viol=0; int r=(KT+1)/2; while(readcode(fp,&code)){ decode(code,N-1); memcpy(base,adj,sizeof adj);
      for(int w=0;w<N-1;w++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=1u<<w; adj[w]|=1u<<(N-1); cnt++; if(tree_through_last(KT+1)) continue; inclass++; int rad=radius(); if(rad>=r){ viol++; printf("COUNTEREXAMPLE conj 84: "); printg(); printf(" | rad=%d tree<=%d\n",rad,KT); fflush(stdout);} } }
    fprintf(stderr,"N=%d pendant graphs %ld, in class %ld, violations %ld\n",N,cnt,inclass,viol); return 0; }
  if(!strcmp(argv[1],"clo")){ int r=(KT+1)/2; while(readcode(fp,&code)){ decode(code,N-1); memcpy(base,adj,sizeof adj);
      for(u32 S=1;S<(1u<<(N-1));S++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=S; for(int j=0;j<N-1;j++) if(S>>j&1) adj[j]|=1u<<(N-1); if(tree_through_last(KT+1)) continue; if(radius()<r) continue; printcode(canon()); } } return 0; }
  if(!strcmp(argv[1],"mindeg")){ long c=0,p=0; while(readcode(fp,&code)){ decode(code,N); c++; int md=99; for(int v=0;v<n;v++) if(PC(adj[v])<md) md=PC(adj[v]); if(md==1){ p++; printf("COUNTEREXAMPLE conj 84 (pendant, radius>=%d, no induced tree on %d vertices): ",(KT+1)/2,KT+1); printg(); printf("\n"); } } fprintf(stderr,"N=%d graphs %ld with pendant %ld\n",N,c,p); return 0; }
  if(!strcmp(argv[1],"rad")){ long c=0; int r=(KT+1)/2; while(readcode(fp,&code)){ decode(code,N); if(radius()>=r){ c++; if(argc>5){ printg(); int md=99; for(int v=0;v<n;v++) if(PC(adj[v])<md) md=PC(adj[v]); printf(" | mindeg=%d\n",md);} } } fprintf(stderr,"N=%d class graphs with radius>=%d: %ld\n",N,r,c); }
  return 0; }
