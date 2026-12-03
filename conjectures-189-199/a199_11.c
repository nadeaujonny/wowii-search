// WOWII 199, n = 11, tree = 6 case.
// A counterexample with tree t has kappa >= t-2 and alpha >= t (Chvatal-Erdos). For n = 11, t = 6:
// an independent 6-set I = {0..5}; every vertex of I has degree >= kappa >= 4 into R = {6..10}.
// Enumerate R's graph (2^10) and the I->R neighbourhoods (subsets of R of size >= 4, as a sorted multiset).
// Checks every such graph exactly (any tree value), reporting counterexamples to 199.
#define main tk_main
#include "../search/tk.c"
#undef main
static int maxtree(void){ int best=1; u32 N=1u<<n; for(u32 m=1;m<N;m++){ int c=PC(m); if(c<=best) continue; if(edges_in(m)==c-1 && isconn(m)) best=c; } return best; }
static int alpha_rec(u32 cand){ if(!cand) return 0; int bv=CTZ(cand),bd=-1; u32 t=cand; while(t){int u=CTZ(t);t&=t-1; int d=PC(adj[u]&cand); if(d>bd){bd=d;bv=u;}}
  if(bd==0) return PC(cand); int a=1+alpha_rec(cand&~adj[bv]&~(1u<<bv)); int b=alpha_rec(cand&~(1u<<bv)); return a>b?a:b; }
static int has_cut_below(int s){ u32 full=(1u<<n)-1; for(int k=0;k<s && k<=n-2;k++){ if(k==0){ if(!isconn(full)) return 1; continue; } unsigned long long c=(1ull<<k)-1, lim=1ull<<n; while(c<lim){ if(!isconn(full&~(u32)c)) return 1; unsigned long long x=c&-c,y=c+x; c=(((c&~y)/x)>>1)|y; } } return 0; }
static u32 dp[1<<11];
static int hampath(void){ u32 N=1u<<n; memset(dp,0,sizeof(u32)*N); for(int v=0;v<n;v++) dp[1u<<v]=1u<<v;
  for(u32 m=1;m<N;m++){ u32 e=dp[m]; if(!e) continue; u32 nb=0; while(e){int v=CTZ(e);e&=e-1; nb|=adj[v];} nb&=~m; while(nb){int u=CTZ(nb);nb&=nb-1; dp[m|1u<<u]|=1u<<u;} }
  return dp[N-1]!=0; }
int main(void){ int opts[6],no=0; for(u32 s=0;s<32;s++) if(PC(s)>=4) opts[no++]=s; // subsets of R (bits 0..4 -> vertices 6..10)
  long tot=0,nontr=0,hyp=0,viol=0; int c[6];
  for(c[0]=0;c[0]<no;c[0]++)for(c[1]=c[0];c[1]<no;c[1]++)for(c[2]=c[1];c[2]<no;c[2]++)for(c[3]=c[2];c[3]<no;c[3]++)for(c[4]=c[3];c[4]<no;c[4]++)for(c[5]=c[4];c[5]<no;c[5]++)
  for(u32 rg=0;rg<1024;rg++){ n=11; memset(adj,0,sizeof adj); int k=0;
    for(int i=6;i<11;i++)for(int j=i+1;j<11;j++){ if(rg>>k&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} k++; }
    for(int i=0;i<6;i++){ u32 s=opts[c[i]]; for(int b=0;b<5;b++) if(s>>b&1){ adj[i]|=1u<<(6+b); adj[6+b]|=1u<<i; } }
    tot++; if(!isconn((1u<<n)-1)) continue; if(hampath()) continue; nontr++;
    int t=maxtree(); if(has_cut_below(t-2)) continue; hyp++;
    viol++; printf("COUNTEREXAMPLE conj 199: "); printg(); printf(" | tree=%d alpha=%d\n",t,alpha_rec((1u<<n)-1)); fflush(stdout); }
  fprintf(stderr,"n=11 alpha>=6 structure: graphs %ld, non-traceable %ld, of which satisfy hypothesis %ld, violations %ld\n",tot,nontr,hyp,viol); return 0; }
