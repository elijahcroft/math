// Sun, OEIS A210479: sandwiches.
// first kind: primes p with p-1, p+1 practical; claim a(n+1) < a(n)^{1+1/n} for n>=9
// second kind: practical q with q-1, q+1 prime; claim b(n+1) < b(n)^{1+1/n} for n>=1
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef uint32_t u32; typedef unsigned __int128 u128;
typedef struct{u64 last,n; double best; u64 bn,bq; const char*nm; u64 from;} Fam;
static void hit(Fam*f,u64 q){ u64 n=f->n; if(n>=1){u64 p=f->last; long double l=(long double)n*log1pl((long double)(q-p)/p), r=logl((long double)p); double rat=(double)(l/r);
  if(n>=f->from){ if(rat>f->best){f->best=rat;f->bn=n;f->bq=p;}
   if(l>=r){printf("VIOLATION %s n=%llu a(n)=%llu a(n+1)=%llu ratio=%.10f\n",f->nm,(unsigned long long)n,(unsigned long long)p,(unsigned long long)q,rat);fflush(stdout);} }
  else if(l>=r) printf("(allowed early exception %s n=%llu)\n",f->nm,(unsigned long long)n); }
  f->last=q; f->n=n+1; }
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10); int verbose=argc>2;
  u64 S=(u64)sqrtl((long double)(X+2))+2; char*sm=calloc(S+1,1); u32*pr=malloc(4*(S/2+10)); u64 np=0;
  for(u64 i=2;i<=S;i++) if(!sm[i]){pr[np++]=i; for(u64 j=i*i;j<=S;j+=i)sm[j]=1;}
  const u64 L=1<<20; u64 W=L+2; // window [lo-1, lo+L] -> index i = N-(lo-1)
  u64*rem=malloc(8*W); u64*sig=malloc(8*W); unsigned char*prac=malloc(W),*ok=malloc(W),*isp=malloc(W);
  Fam f1={0,0,0,0,0,"first",9}, f2={0,0,0,0,0,"second",1};
  for(u64 lo=2; lo<=X; lo+=L){
    u64 base=lo-1; u64 top=lo+L; if(top>X+1) top=X+1; u64 w=top-base+1;
    for(u64 i=0;i<w;i++){u64 N=base+i; rem[i]=N; sig[i]=1; ok[i]=(N%2==0)||N==1; isp[i]=(N>=2);}
    for(u64 k=0;k<np;k++){ u64 q=pr[k]; u64 s=(base+q-1)/q*q;
      for(u64 x=s;x<=top;x+=q){ u64 i=x-base; if(x!=q) isp[i]=0;
        if(ok[i]){ if(q>sig[i]+1) ok[i]=0; else { u64 pp=1; do{rem[i]/=q; pp*=q;}while(rem[i]%q==0); sig[i]*= (pp*q-1)/(q-1); } } } }
    for(u64 i=0;i<w;i++){ u64 N=base+i; if(ok[i] && rem[i]>1){ if(rem[i]>sig[i]+1) ok[i]=0; } prac[i]=ok[i]&&N>=1; }
    // process N in [lo, top-1] so that N-1 and N+1 are in window
    for(u64 N=lo; N<top && N<=X; N++){ u64 i=N-base;
      if(isp[i] && prac[i-1] && prac[i+1]) { if(verbose&&f1.n<20) printf("first: %llu\n",(unsigned long long)N); hit(&f1,N); }
      if(prac[i] && isp[i-1] && isp[i+1]) { if(verbose&&f2.n<20) printf("second: %llu\n",(unsigned long long)N); hit(&f2,N); }
    }
    lo = top - L; // next lo = top (loop adds L)
    if(top>X) break;
  }
  printf("X=%llu first: count=%llu closest(n>=9)=%.9f at n=%llu a=%llu | second: count=%llu closest=%.9f at n=%llu b=%llu\n",(unsigned long long)X,
    (unsigned long long)f1.n,f1.best,(unsigned long long)f1.bn,(unsigned long long)f1.bq,(unsigned long long)f2.n,f2.best,(unsigned long long)f2.bn,(unsigned long long)f2.bq);
}
