// Program 2: exact finite-N chain. two groups of n (N=2n), Erlang-2 (or m=1), gamma=1.
// quasi-stationary distribution q by symmetric Gauss-Seidel on q Q_C = -alpha q ; tau=1/alpha.
// usage: node qsd.js m beta lam1 lam2 n1,n2,... [maxsec]
const [m,beta,l1,l2]=process.argv.slice(2,6).map(Number); const ns=process.argv[6].split(',').map(Number); const maxsec=Number(process.argv[7]||100);
const T00=Date.now();
function enumS(n){const S=[],id=new Map(); if(m===2){for(let s=0;s<=n;s++)for(let a2=0;a2<=s;a2++){id.set((s-a2)*1000+a2,S.length);S.push([s-a2,a2]);}} else for(let s=0;s<=n;s++){id.set(s*1000,S.length);S.push([s,0]);} return [S,id];}
for(const n of ns){
 const N=2*n,[S,id]=enumS(n),T=S.length;
 const g=(a,b)=>(a<0||b<0||a+b>n)?-1:id.get(a*1000+b);
 const inf=new Int32Array(T),stg=new Int32Array(T),rec=new Int32Array(T),tot=new Int32Array(T),A1=new Int32Array(T),A2=new Int32Array(T);
 for(let i=0;i<T;i++){const[a,b]=S[i];tot[i]=a+b;A1[i]=a;A2[i]=b;inf[i]=a>0?g(a-1,b):-1;
  if(m===2){stg[i]=b>0?g(a+1,b-1):-1;rec[i]=g(a,b+1);}else{stg[i]=-1;rec[i]=g(a+1,0);}}
 const q=new Float64Array(T*T); const c1=beta*l1/N,c2=beta*l2/N;
 // start: product-ish bump at the endemic point
 const p=1-1/beta; let tot0=0;
 for(let i=0;i<T;i++)for(let j=0;j<T;j++){const e=n*p/m; const d=(x)=>x*x/(2*n*0.3); let w=d(A1[i]-e)+d(A1[j]-e)+(m===2?d(A2[i]-e)+d(A2[j]-e):0); q[i*T+j]=Math.exp(-Math.min(w,600));}
 q[0]=0; let alpha=0,last=0,sweeps=0,t0=Date.now(),ok=false;
 const recRate=(m===2)?2:1;
 function upd(i,j){ if(i===0&&j===0)return; const ti=tot[i],tj=tot[j],F=c1*ti+c2*tj; let s=0; const k=i*T+j;
   // inflow
   let r=inf[i]; if(r>=0) s+=q[r*T+j]*(F-c1)*(n-ti+1);
   r=inf[j]; if(r>=0) s+=q[i*T+r]*(F-c2)*(n-tj+1);
   if(m===2){ r=stg[i]; if(r>=0) s+=q[r*T+j]*2*(A1[i]+1); r=stg[j]; if(r>=0) s+=q[i*T+r]*2*(A1[j]+1);
     r=rec[i]; if(r>=0) s+=q[r*T+j]*2*(A2[i]+1); r=rec[j]; if(r>=0) s+=q[i*T+r]*2*(A2[j]+1); }
   else { r=rec[i]; if(r>=0) s+=q[r*T+j]*(A1[i]+1); r=rec[j]; if(r>=0) s+=q[i*T+r]*(A1[j]+1); }
   const R=F*(2*n-ti-tj)+m*(ti+tj)-alpha; q[k]=s/R; }
 while((Date.now()-T00)/1000<maxsec){
   for(let i=0;i<T;i++)for(let j=0;j<T;j++)upd(i,j);
   for(let i=T-1;i>=0;i--)for(let j=T-1;j>=0;j--)upd(i,j);
   sweeps+=2;
   if(sweeps%10===0){ let sum=0;for(let k=0;k<T*T;k++)sum+=q[k]; for(let k=0;k<T*T;k++)q[k]/=sum;
     const one=(m===2)?g(0,1):g(1,0); alpha=recRate*(q[one*T]+q[one]);
     if(Math.abs(alpha/last-1)<2e-13){ok=true;break;} last=alpha; }
 }
 console.log(JSON.stringify({m,beta,l1,l2,N,states:T*T-1,sweeps,sec:(Date.now()-t0)/1000,converged:ok,lnTau:-Math.log(alpha)}));
}
