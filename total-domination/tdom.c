// WOWII total-domination conjectures (lower bounds 232-271, upper bounds 290-305) that are
// open on DeLaVina's page and NOT in Formal Conjectures. Checks every graph read from a code list
// (mode check) or every one-vertex extension of a list (mode ext, like wowii.c).
// Definitions follow Formal Conjectures where it defines the invariant:
//   B = vertices of maximum eccentricity, ecc(B) = max_v dist(v,B)   (eccSet / maxEccentricityVertices)
//   distavg(S,V) = average over all v of dist(v,S)                      (distavg)
//   distavg(S)   = average distance over ordered pairs of distinct S   (distAvgSet)
//   distmax(S)   = max distance between two vertices of S              (distMaxSet)
//   Havel-Hakimi k = first step with a 0 in the reduced sequence       (havelHakimiZeroStep)
// Ambiguous notation is tested in two readings: N(e) over edges of G with G-neighbourhoods ("G"),
// and over edges of the complement with complement-neighbourhoods ("c", as Formal Conjectures 309).
#define main wowii_main
#include "../search/wowii.c"
#undef main
#include <math.h>

#define NC 40
static int dumpmode=0;
static const char *cname[NC]; static long cviol[NC], ctight[NC], cactive[NC]; static double cmin[NC]; static int nconj=0;
static int reg(const char*s){ cname[nconj]=s; cmin[nconj]=1e18; return nconj++; }
static int C300c,C302c,C304cc,C281c,C300e,C302e,C232,C233,C235,C247,C252,C253,C255g,C255c,C256g,C256c,C267,C268a,C268b,C269a,C269b,C271,C290,C300,C302,C304g,C304c,C305g,C305c,C241a,C241b,C242;
static int printed[NC];
// slack: >= 0 means the conjecture holds on this graph; 0 = tight
static void rec(int c, double slack){ cactive[c]++; if(slack<cmin[c]) cmin[c]=slack; if(fabs(slack)<1e-9) ctight[c]++;
  if(slack< -1e-9){ cviol[c]++; if(printed[c]<3){ printed[c]++; printf("COUNTEREXAMPLE %s: ",cname[c]); printg(); printf(" | slack %.4f\n",slack); fflush(stdout);} } }

static int dst[MAXN][MAXN];
static void apsp(void){ for(int s=0;s<n;s++){ for(int v=0;v<n;v++) dst[s][v]=-1; dst[s][s]=0; u32 fr=1u<<s, seen=fr; int d=0;
  while(fr){ d++; u32 nb=0; u32 t=fr; while(t){int v=CTZ(t);t&=t-1; nb|=adj[v];} nb&=~seen; seen|=nb; t=nb; while(t){int v=CTZ(t);t&=t-1; dst[s][v]=d;} fr=nb; } } }
static int distToSet(int v,u32 S){ int m=1<<20; u32 t=S; while(t){int u=CTZ(t);t&=t-1; if(dst[v][u]<m) m=dst[v][u];} return m; }
static int gammat(void){ u32 full=(1u<<n)-1; int best=n; for(u32 D=1; D<=full; D++){ int c=PC(D); if(c>=best) continue; u32 cov=0,t=D; while(t){int v=CTZ(t);t&=t-1; cov|=adj[v];} if(cov==full) best=c; } return best; }
// eigenvalues of adjacency matrix by cyclic Jacobi
static void eig(double *ev){ double a[MAXN][MAXN]; for(int i=0;i<n;i++)for(int j=0;j<n;j++) a[i][j]=(adj[i]>>j&1)?1:0;
  for(int sweep=0;sweep<100;sweep++){ double off=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) off+=a[i][j]*a[i][j]; if(off<1e-22) break;
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){ if(fabs(a[p][q])<1e-300) continue; double th=(a[q][q]-a[p][p])/(2*a[p][q]); double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)); double c=1/sqrt(t*t+1), s=t*c;
      for(int k=0;k<n;k++){ double akp=a[k][p], akq=a[k][q]; a[k][p]=c*akp-s*akq; a[k][q]=s*akp+c*akq; }
      for(int k=0;k<n;k++){ double apk=a[p][k], aqk=a[q][k]; a[p][k]=c*apk-s*aqk; a[q][k]=s*apk+c*aqk; } } }
  for(int i=0;i<n;i++) ev[i]=a[i][i]; }
static int hhk(void){ int s[MAXN],len=n; for(int i=0;i<n;i++) s[i]=PC(adj[i]);
  for(int step=0;;step++){ // sort desc
    for(int i=0;i<len;i++)for(int j=i+1;j<len;j++) if(s[j]>s[i]){int t=s[i];s[i]=s[j];s[j]=t;}
    if(len==0) return step; for(int i=0;i<len;i++) if(s[i]==0) return step;
    int d=s[0]; for(int i=0;i<len-1;i++) s[i]=s[i+1]; len--; if(d>len) return step+1000; // not graphic (cannot happen)
    for(int i=0;i<d;i++) s[i]--; } }
static int alphaset(u32 c){ if(!c) return 0; int v=CTZ(c); u32 nb=adj[v]&c; if(!nb) return 1+alphaset(c&~(1u<<v)); int a=1+alphaset(c&~nb&~(1u<<v)); int b=alphaset(c&~(1u<<v)); return a>b?a:b; }
static int cliqueset(u32 c){ if(!c) return 0; int v=CTZ(c); u32 non=c&~adj[v]&~(1u<<v); int a=1+cliqueset(c&adj[v]); int b=cliqueset(c&~(1u<<v)); (void)non; return a>b?a:b; }
static int matching(void){ static int memo[1<<MAXN]; static int stamp[1<<MAXN]; static int cur=0; cur++; // max matching by DP over vertex subsets
  int N=1<<n; int *dp=memo; for(int m=0;m<N;m++){ if(!m){dp[0]=0;continue;} int v=CTZ(m); int best=dp[m&~(1u<<v)]; u32 t=adj[v]&m&~(1u<<v); while(t){int u=CTZ(t);t&=t-1; int c=1+dp[m&~(1u<<v)&~(1u<<u)]; if(c>best)best=c;} dp[m]=best; } (void)stamp; return dp[N-1]; }
static int ncomp(u32 m){ int c=0; while(m){ u32 r=m&-m, fr=r; while(fr){u32 nb=0,t=fr; while(t){int v=CTZ(t);t&=t-1; nb|=adj[v];} nb&=m&~r; r|=nb; fr=nb;} m&=~r; c++; } return c; }

static void tcheck(void){ u32 full=(1u<<n)-1; if(n<2||!isconn(full)) return; apsp();
  int gt=gammat(); int deg[MAXN],dmin=99,dmax=0; for(int v=0;v<n;v++){deg[v]=PC(adj[v]); if(deg[v]<dmin)dmin=deg[v]; if(deg[v]>dmax)dmax=deg[v];}
  int ecc[MAXN],rad=99,diam=0; for(int v=0;v<n;v++){ int e=0; for(int w=0;w<n;w++) if(dst[v][w]>e)e=dst[v][w]; ecc[v]=e; if(e<rad)rad=e; if(e>diam)diam=e; }
  u32 Cc=0,Bp=0,A=0,M=0,S2=0; for(int v=0;v<n;v++){ if(ecc[v]==rad)Cc|=1u<<v; if(ecc[v]==diam)Bp|=1u<<v; if(deg[v]==dmin)A|=1u<<v; if(deg[v]==dmax)M|=1u<<v; if(deg[v]==2)S2|=1u<<v; }
  int eccB=0; for(int v=0;v<n;v++){ int d=distToSet(v,Bp); if(d>eccB)eccB=d; }
  int bip=isbip(full);
  // triangles, C4
  int tri=0,c4=0; for(int i=0;i<n&&!tri;i++)for(int j=i+1;j<n;j++) if((adj[i]>>j&1) && (adj[i]&adj[j])){tri=1;break;}
  for(int i=0;i<n&&!c4;i++)for(int j=i+1;j<n;j++) if(PC(adj[i]&adj[j])>=2){c4=1;break;}
  int girth5 = !tri && !c4;
  // modemin
  int cnt[MAXN+1]={0}; for(int v=0;v<n;v++) cnt[deg[v]]++; int mf=0; for(int d=0;d<=n;d++) if(cnt[d]>mf)mf=cnt[d]; int modemin=0; for(int d=0;d<=n;d++) if(cnt[d]==mf){modemin=d;break;}
  // N(e)
  int maxNeG=0,maxNec=-1; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ if(adj[i]>>j&1){ int s=PC(adj[i]|adj[j]); if(s>maxNeG)maxNeG=s; } else { u32 ci=full&~adj[i]&~(1u<<i), cj=full&~adj[j]&~(1u<<j); int s=PC(ci|cj); if(s>maxNec)maxNec=s; } }
  u32 NA=0; { u32 t=A; while(t){int v=CTZ(t);t&=t-1; NA|=adj[v];} }
  long sumA=0; for(int v=0;v<n;v++) sumA+=distToSet(v,A);
  long sumC=0; for(int v=0;v<n;v++) sumC+=distToSet(v,Cc);
  double davgCpairs=0; { int c=PC(Cc); if(c>=2){ long s=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(i!=j&&(Cc>>i&1)&&(Cc>>j&1)) s+=dst[i][j]; davgCpairs=(double)s/(c*(c-1)); } }
  double davgCV=(double)sumC/n;
  int dmaxM=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++) if((M>>i&1)&&(M>>j&1)&&dst[i][j]>dmaxM) dmaxM=dst[i][j];
  // lower bounds
  rec(C232, 2*gt-(rad+eccB));
  rec(C233, 3*gt-2*(1+eccB));
  rec(C235, 3*gt-2*eccB-3*bip);
  if(dmin==dmax){ rec(C247, gt-2*pathcover()); }
  if(!c4) rec(C252, gt-modemin);
  if(girth5) rec(C253, gt-1-modemin);
  rec(C255g, (double)gt - 2.0*PC(Cc)/maxNeG); if(maxNec>0) rec(C255c, (double)gt - 2.0*PC(Cc)/maxNec);
  rec(C256g, (double)gt - 2.0*PC(NA)/maxNeG); if(maxNec>0) rec(C256c, (double)gt - 2.0*PC(NA)/maxNec);
  if(girth5) rec(C267, gt-(int)((sumA+n-1)/n));
  rec(C268a, gt-floor(1+davgCpairs+1e-12)); rec(C268b, gt-floor(1+davgCV+1e-12));
  if(!c4){ rec(C269a, gt-ceil(1+davgCpairs-1e-12)); rec(C269b, gt-ceil(1+davgCV-1e-12)); }
  rec(C271, gt-ceil(sqrt(2.0*dmaxM)-1e-12));
  // upper bounds
  int k=hhk(); rec(C290, (double)k*dmax-gt);
  // lambda = local independence l(v) = alpha(<N(v)>), as Formal Conjectures reads Graffiti's lambda (conj 145)
  int lv[MAXN],lmn=99,lmx=-1; for(int v=0;v<n;v++){ lv[v]=alphaset(adj[v]); if(lv[v]<lmn)lmn=lv[v]; if(lv[v]>lmx)lmx=lv[v]; }
  int mmin=0,mmax=0; for(int v=0;v<n;v++){ if(lv[v]==lmn)mmin++; if(lv[v]==lmx)mmax++; }
  double ev[MAXN]; eig(ev); double emin=1e9,emax=-1e9; for(int i=0;i<n;i++){ if(ev[i]<emin)emin=ev[i]; if(ev[i]>emax)emax=ev[i]; }
  int emmin=0,emmax=0; for(int i=0;i<n;i++){ if(fabs(ev[i]-emin)<1e-6)emmin++; if(fabs(ev[i]-emax)<1e-6)emmax++; }
  rec(C300e, (n+emmin)/2.0-gt); rec(C302e, 0); 
  rec(C300, (n+mmin)/2.0-gt);
  int de=99; for(int v=0;v<n;v++){ int c=0; for(int w=0;w<n;w++) if(dst[v][w]%2==0) c++; if(c<de)de=c; }
  rec(C302, de+mmax-gt);
  { int lc[MAXN],cmn=99,cmx=-1; for(int v=0;v<n;v++){ u32 nonnb=full&~adj[v]&~(1u<<v); lc[v]=cliqueset(nonnb); if(lc[v]<cmn)cmn=lc[v]; if(lc[v]>cmx)cmx=lc[v]; }
    int fcmn=0,fcmx=0; for(int v=0;v<n;v++){ if(lc[v]==cmn)fcmn++; if(lc[v]==cmx)fcmx++; }
    if(dumpmode){ printf("D %d %d %d %d %d\n",gt,de,fcmn,fcmx,matching()); }
    if(n>2){ rec(C300c, (n+fcmn)/2.0-gt); rec(C302c, de+fcmx-gt); if(maxNec>=0){ rec(C304cc, (fcmx+maxNec)/2.0-gt); } rec(C281c, matching()+fcmn-gt); } }
  rec(C304g, (mmax+maxNeG)/2.0-gt); if(maxNec>=0) rec(C304c, (mmax+maxNec)/2.0-gt);
  rec(C305g, ceil(2.0*maxNeG/3-1e-12)-gt); if(maxNec>=0) rec(C305c, ceil(2.0*maxNec/3-1e-12)-gt);
  // trees
  if(__builtin_popcount(0)==0){ int edges=0; for(int v=0;v<n;v++) edges+=deg[v]; edges/=2;
    if(edges==n-1){ u32 NS=S2; { u32 t=S2; while(t){int v=CTZ(t);t&=t-1; NS|=adj[v];} } int comp=NS?ncomp(NS):0;
      rec(C241a, gt-floor(comp+davgCpairs+1e-12)); rec(C241b, gt-floor(comp+davgCV+1e-12));
      double eccavg=0; for(int v=0;v<n;v++) eccavg+=ecc[v]; eccavg/=n; rec(C242, gt-0.5*(comp+eccavg)); } }
}

static void setup(void){
  C232=reg("232 gt>=(rad+ecc(B))/2"); C233=reg("233 gt>=(2/3)(1+ecc(B))"); C235=reg("235 gt>=(2/3)ecc(B)+cbip");
  C247=reg("247 regular: gt>=2p"); C252=reg("252 C4-free: gt>=modemin"); C253=reg("253 girth>=5: gt>=1+modemin");
  C255g=reg("255 gt>=2|C|/maxN(e) [G]"); C255c=reg("255 gt>=2|C|/maxN(e) [complement]");
  C256g=reg("256 gt>=2|N(A)|/maxN(e) [G]"); C256c=reg("256 gt>=2|N(A)|/maxN(e) [complement]");
  C267=reg("267 girth>=5: gt>=ceil(distavg(A,V))"); C268a=reg("268 gt>=floor(1+distavg(C)) [pairs]"); C268b=reg("268 gt>=floor(1+distavg(C)) [C,V]");
  C269a=reg("269 C4-free: gt>=ceil(1+distavg(C)) [pairs]"); C269b=reg("269 C4-free: gt>=ceil(1+distavg(C)) [C,V]");
  C271=reg("271 gt>=ceil(sqrt(2 distmax(M)))"); C290=reg("290 gt<=k*Delta"); C300=reg("300 gt<=(n+freq lambda_min)/2"); C300e=reg("300 [eigenvalue reading, rejected]");
  C302=reg("302 gt<=min disteven+freq lambda_max"); C302e=reg("(unused)"); C304g=reg("304 gt<=(freq lambda_max+maxN(e))/2 [G]"); C304c=reg("304 gt<=(freq lambda_max+maxN(e))/2 [complement]");
  C305g=reg("305 gt<=ceil(2/3 maxN(e)) [G]"); C305c=reg("305 gt<=ceil(2/3 maxN(e)) [complement]");
  C300c=reg("300 [lambda in complement] gt<=(n+freq)/2"); C302c=reg("302 [lambda in complement] gt<=min disteven+freq"); C304cc=reg("304 [lambda, N(e) in complement]"); C281c=reg("281 [lambda in complement] gt<=matching+freq lambda_min"); C241a=reg("241 trees: gt>=floor(comp<N[S]>+distavg(C)) [pairs]"); C241b=reg("241 trees: gt>=floor(comp<N[S]>+distavg(C)) [C,V]"); C242=reg("242 trees: gt>=(comp<N[S]>+eccavg)/2"); }
static void summary(long g){ fprintf(stderr,"graphs %ld\n",g); for(int c=0;c<nconj;c++) fprintf(stderr,"%-52s active %9ld  tight %8ld  min slack %8.4f  VIOLATIONS %ld\n",cname[c],cactive[c],ctight[c],cmin[c]>1e17?NAN:cmin[c],cviol[c]); }
int main(int argc,char**argv){ setup(); int N=atoi(argv[2]); FILE*fp=fopen(argv[3],"r"); u64 code; long g=0;
  if(!strcmp(argv[1],"dump")){ dumpmode=1; while(fscanf(fp,"%llu",&code)==1){ decode(code,N); printf("G %llu\n",code); tcheck(); } } else if(!strcmp(argv[1],"check")){ while(fscanf(fp,"%llu",&code)==1){ decode(code,N); g++; tcheck(); } }
  else if(!strcmp(argv[1],"ext")){ int K=atoi(argv[4]),R=atoi(argv[5]); long idx=0; while(fscanf(fp,"%llu",&code)==1){ if((idx++)%K!=R) continue; decode(code,N-1); u32 base[MAXN]; memcpy(base,adj,sizeof adj);
      for(u32 s=1;s<(1u<<(N-1));s++){ memcpy(adj,base,sizeof adj); n=N; adj[N-1]=s; for(int j=0;j<N-1;j++) if(s>>j&1) adj[j]|=1u<<(N-1);
        int d=PC(s), skip=0; u32 full=(1u<<N)-1; for(int w=0;w<N-1&&!skip;w++) if(PC(adj[w])<d && isconn(full^(1u<<w))) skip=1; if(skip) continue; g++; tcheck(); } } }
  summary(g); return 0; }
