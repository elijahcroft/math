// Sun, arXiv:1211.1588 Conj 4.30(iii), m=1:  R2(n) < R1(n) < 1, where
//   R_m(n) = (p^{(m)}_{n+1})^{1/(n+1)} / (p^{(m)}_n)^{1/n},  p^{(1)}_n = p_n, p^{(2)}_n = p_{p_n}.
// In log form (multiply by n(n+1)):  F_m(n) = n*ln(a_{n+1}/a_n) - ln a_n ;  claim F2(n) < F1(n) < 0.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64;
static u64 *pr; static u64 np;
int main(int argc,char**argv){
  u64 Q=strtoull(argv[1],0,10);
  u64 S=(u64)sqrtl((long double)Q)+2; char*sm=calloc(S+1,1); pr=malloc(8*(S/2+10));
  for(u64 i=2;i<=S;i++) if(!sm[i]){pr[np++]=i; for(u64 j=i*i;j<=S;j+=i)sm[j]=1;}
  // index primality table up to I = pi(Q) upper bound
  u64 I=(u64)(1.26*(double)Q/log((double)Q))+100; unsigned char*ic=calloc(I/8+2,1); // bit=1 composite
  ic[0]|=3; for(u64 i=2;i*i<=I;i++) if(!((ic[i>>3]>>(i&7))&1)) for(u64 j=i*i;j<=I;j+=i) ic[j>>3]|=1<<(j&7);
  #define ISP(x) (!((ic[(x)>>3]>>((x)&7))&1))
  const u64 L=1<<22; unsigned char*seg=malloc(L); u64*nx=malloc(8*np); for(u64 i=1;i<np;i++) nx[i]=pr[i]*pr[i];
  u64 m=1; // index of prime 2
  // state for super-prime sequence: n, p_n (=index m), q_n (=P_m)
  u64 n=0, pn=0, qn=0; double worstA=-1e9, worstB=-1e9; u64 wAn=0,wBn=0; u64 viol=0;
  // handle prime 2 (m=1, not prime index)
  for(u64 lo=3; lo<=Q; lo+=2*L){
    u64 hi=lo+2*(L-1); if(hi>Q) hi=(Q%2)?Q:Q-1; u64 len=(hi-lo)/2+1; memset(seg,1,len);
    for(u64 i=1;i<np;i++){u64 p=pr[i]; if(p*p>hi)break; u64 x=nx[i]; if(x<lo){u64 k=(lo-x+2*p-1)/(2*p); x+=k*2*p;} for(;x<=hi;x+=2*p) seg[(x-lo)>>1]=0; nx[i]=x;}
    for(u64 j=0;j<len;j++) if(seg[j]){ u64 P=lo+2*j; m++;
      if(m>I){fprintf(stderr,"index table too small\n");return 1;}
      if(ISP(m)){ // P = p_{p_{n+1}} with p_{n+1} = m
        if(n>=1){ u64 pn1=m, qn1=P;
          long double F1=(long double)n*log1pl((long double)(pn1-pn)/pn) - logl((long double)pn);
          long double F2=(long double)n*log1pl((long double)(qn1-qn)/qn) - logl((long double)qn);
          double a=(double)(F2-F1), b=(double)F2;
          if(a>worstA){worstA=a;wAn=n;} if(b>worstB){worstB=b;wBn=n;}
          if(F2>=F1 || F2>=0 || F1>=0){ viol++; if(viol<=40) printf("VIOLATION n=%llu p_n=%llu p_n+1=%llu q_n=%llu q_n+1=%llu F1=%.6Lf F2=%.6Lf (F2-F1=%.6Lf)\n",(unsigned long long)n,(unsigned long long)pn,(unsigned long long)pn1,(unsigned long long)qn,(unsigned long long)qn1,F1,F2,F2-F1); fflush(stdout);} }
        n++; pn=m; qn=P; }
    }
  }
  printf("Q=%llu: n reached %llu (p_n=%llu, q_n=%llu); violations=%llu; max(F2-F1)=%.6f at n=%llu; max F2=%.6f at n=%llu\n",(unsigned long long)Q,(unsigned long long)n,(unsigned long long)pn,(unsigned long long)qn,(unsigned long long)viol,worstA,(unsigned long long)wAn,worstB,(unsigned long long)wBn);
}
