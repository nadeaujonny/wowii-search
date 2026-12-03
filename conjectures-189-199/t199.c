// WOWII 199 check on class T_k files produced by tk.c ("gen" mode).
// Conjecture 199: G connected, n>1, tree(G)-2 <= kappa(G)  =>  G has a Hamiltonian path.
// Chvatal-Erdos: alpha <= kappa+1 => Hamiltonian path. So a counterexample needs
//   kappa >= tree-2 and alpha >= kappa+2 >= tree.
// Usage: t199 N FILE   (FILE = canonical codes of N-vertex graphs, any class)
// Prints counts and any counterexample; also stats on how close graphs get.
#define main tk_main
#include "../search/tk.c"
#undef main

static int maxtree(void){ // largest induced tree, exact
  int best=1; u32 N=1u<<n;
  for(u32 m=1;m<N;m++){ int c=PC(m); if(c<=best) continue; if(edges_in(m)==c-1 && isconn(m)) best=c; }
  return best; }
static int alpha_rec(u32 cand){ if(!cand) return 0; int v=CTZ(cand); // branch on max-degree vertex in cand
  int bv=v,bd=-1; u32 t=cand; while(t){int u=CTZ(t);t&=t-1; int d=PC(adj[u]&cand); if(d>bd){bd=d;bv=u;}}
  if(bd==0) return PC(cand);
  int a=1+alpha_rec(cand&~adj[bv]&~(1u<<bv)); int b=alpha_rec(cand&~(1u<<bv)); return a>b?a:b; }
// is there a vertex cut of size < s ?
static int has_cut_below(int s){ u32 full=(1u<<n)-1;
  for(int k=0;k<s && k<=n-2;k++){ if(k==0){ if(!isconn(full)) return 1; continue; }
    unsigned long long c=(1ull<<k)-1, lim=1ull<<n; while(c<lim){ if(!isconn(full&~(u32)c)) return 1; unsigned long long x=c&-c,y=c+x; c=(((c&~y)/x)>>1)|y; } }
  return 0; }
static u32 *dp;
static int hampath(void){ u32 N=1u<<n; for(u32 m=0;m<N;m++) dp[m]=0; for(int v=0;v<n;v++) dp[1u<<v]=1u<<v;
  for(u32 m=1;m<N;m++){ u32 e=dp[m]; if(!e) continue; u32 nb=0; while(e){int v=CTZ(e);e&=e-1; nb|=adj[v];} nb&=~m;
    while(nb){int u=CTZ(nb);nb&=nb-1; dp[m|1u<<u]|=1u<<u;} }
  return dp[N-1]!=0; }
int main(int argc,char**argv){ if(argc<3) return 1; int N=atoi(argv[1]); FILE*fp=fopen(argv[2],"r"); if(!fp){perror("open");return 1;}
  dp=malloc(sizeof(u32)<<N); u128 code; long tot=0,hk=0,ha=0,viol=0; long bytree[21]={0};
  while(readcode(fp,&code)){ decode(code,N); tot++; int t=maxtree(); bytree[t]++;
    if(t<3) continue;                       // t<=2: complete graph, traceable
    // min degree >= kappa >= t-2 quick filter
    int md=99; for(int v=0;v<n;v++) if(PC(adj[v])<md) md=PC(adj[v]); if(md<t-2) continue;
    if(has_cut_below(t-2)) continue; hk++;  // hypothesis tree-2<=kappa holds
    int a=alpha_rec((1u<<n)-1); if(a<t) continue; ha++; // needed: alpha >= kappa+2 >= t
    if(!hampath()){ viol++; printf("COUNTEREXAMPLE conj 199: "); printg(); printf(" | tree=%d alpha=%d\n",t,a); fflush(stdout);} }
  fprintf(stderr,"N=%d graphs %ld; hypothesis holds %ld; also alpha>=tree %ld; violations %ld; tree dist:",N,tot,hk,ha,viol);
  for(int i=1;i<=N;i++) if(bytree[i]) fprintf(stderr," %d:%ld",i,bytree[i]); fprintf(stderr,"\n"); return 0; }
