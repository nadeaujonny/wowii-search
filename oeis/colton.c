// A111291 Colton's conjecture as formalized: for all n, pi(n) <= 2 * #{refactorable m <= n}
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){ long N=atol(argv[1]); unsigned short*d=calloc(N+1,2); for(long i=1;i<=N;i++) for(long j=i;j<=N;j+=i) d[j]++;
  long pi=0,R=0,minslack=1L<<60,argmin=0; double minratio=1e9; long argr=0; long next=10;
  for(long n=1;n<=N;n++){ if(d[n]==2)pi++; if(n%d[n]==0)R++; long s=2*R-pi; if(s<0){printf("COUNTEREXAMPLE n=%ld pi=%ld R=%ld\n",n,pi,R);return 0;}
    if(n>=100){ double r=2.0*R/pi; if(r<minratio){minratio=r;argr=n;} }
    if(n==next){ printf("n=%ld pi=%ld R=%ld 2R/pi=%.4f (min ratio so far %.4f at %ld)\n",n,pi,R,2.0*R/pi,minratio,argr); next*=10; } }
  printf("no counterexample up to %ld; min 2R/pi = %.4f at n=%ld\n",N,minratio,argr); return 0; }
