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
// ----- invariants -----
static int isconn(u32 m){ if(!m)return 0; u32 reach=m&-m,fr=reach; while(fr){u32 nb=0; while(fr){int v=CTZ(fr);fr&=fr-1;nb|=adj[v];} nb&=m&~reach; reach|=nb; fr=nb;} return reach==m; }
static int radius(void){ int rad=99; for(int v=0;v<n;v++){ u32 reach=1u<<v,fr=reach; int d=0; while(1){u32 nb=0; while(fr){int u=CTZ(fr);fr&=fr-1;nb|=adj[u];} nb&=~reach; if(!nb)break; d++; reach|=nb; fr=nb;} if(d<rad)rad=d; } return rad; }
static int K, found, bestlen; static u32 fullm;
static void pdfs(int end,u32 forb,int len){ if(len>bestlen)bestlen=len; if(len>=K){found=1;return;}
  u32 c=adj[end]&~forb; if(!c) return; u32 nf=forb|adj[end]|(1u<<end);
  while(c&&!found){ int w=CTZ(c); c&=c-1; // w becomes new end; vertices still usable later: not in nf, not w's ... bound
    int room=PC(fullm&~nf)+0; if(len+1+room<K) continue; pdfs(w,nf,len+1); } }
static int has_path(int k){ K=k; found=0; bestlen=0; fullm=(1u<<n)-1; for(int s=0;s<n&&!found;s++) pdfs(s,1u<<s,1); return found; }
static long cnt=0,viol=0,tight=0; static int minslack_num=1<<30;
static void printg(void){ printf("n=%d edges:",n); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(adj[i]>>j&1) printf(" %d-%d",i,j); }
static void checkgraph(void){ cnt++; int rad=radius(); int suml=0,m2=0; for(int v=0;v<n;v++){ int d=PC(adj[v]); m2+=d; int e=0; u32 t=adj[v]; while(t){int u=CTZ(t);t&=t-1; e+=PC(adj[u]&adj[v]);} suml+=d-e/2; }
  int need=rad*n+suml; int k=(need+n-1)/n; // smallest integer k with k*n >= need
  if(!has_path(k)){ viol++; K=99; found=0; bestlen=0; for(int s=0;s<n;s++) pdfs(s,1u<<s,1); printf("COUNTEREXAMPLE conj 133: "); printg(); printf(" | rad=%d suml=%d path=%d\n",rad,suml,bestlen); fflush(stdout); }
  else if(need==k*n){ if(!has_path(k+1)){ tight++; if(tight<=40 || n>=12){ printf("TIGHT: "); printg(); printf(" | rad=%d suml=%d path=%d\n",rad,suml,k);} } }
}
// enumerate neighbourhoods S of the new vertex: nonempty, no two members share a neighbour
static u32 base[MAXN]; static int NN; static void (*emit)(u32);
static void senum(int v,u32 S,u32 nbS){ if(v==NN-1){ if(S) emit(S); return; }
  senum(v+1,S,nbS); if(!(base[v]&nbS)) senum(v+1,S|1u<<v,nbS|base[v]); }
static void emit_gen(u32 S){ memcpy(adj,base,sizeof adj); n=NN; adj[NN-1]=S; for(int j=0;j<NN-1;j++) if(S>>j&1) adj[j]|=1u<<(NN-1); printcode(canon()); }
static void emit_ext(u32 S){ memcpy(adj,base,sizeof adj); n=NN; adj[NN-1]=S; for(int j=0;j<NN-1;j++) if(S>>j&1) adj[j]|=1u<<(NN-1);
  int d=PC(S); u32 full=(1u<<NN)-1; for(int w=0;w<NN-1;w++) if(PC(adj[w])<d && isconn(full^(1u<<w))) return; checkgraph(); }
int main(int argc,char**argv){ if(argc<4)return 1; int N=atoi(argv[2]); FILE*fp=fopen(argv[3],"r"); if(!fp){perror("open");return 1;} u128 code; NN=N;
  if(!strcmp(argv[1],"gen")){ emit=emit_gen; while(readcode(fp,&code)){ decode(code,N-1); memcpy(base,adj,sizeof adj); senum(0,0,0); } return 0; }
  if(!strcmp(argv[1],"check")){ while(readcode(fp,&code)){ decode(code,N); checkgraph(); } }
  if(!strcmp(argv[1],"ext")){ int Km=atoi(argv[4]),R=atoi(argv[5]); long idx=0; emit=emit_ext; while(readcode(fp,&code)){ if((idx++)%Km!=R)continue; decode(code,N-1); memcpy(base,adj,sizeof adj); senum(0,0,0); } }
  fprintf(stderr,"N=%d checked %ld graphs, violations %ld, tight %ld\n",N,cnt,viol,tight); return 0; }
