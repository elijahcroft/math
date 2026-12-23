// Second program for the average-cost example (written separately from certC.py). BigInt for every claim.
// lam=24, mu1=mu2=1, c(n)=2(n-39)^+ +(n-50)^+, ce=4.0402, cut at M=70 (reject at |x|=M), then edge conditions.
// Idea: take the threshold table T below as a POLICY (not taken from any computation here). Bracket its exact relative values h (h(z)=0, z=(24,24))
// by a rational guess W and a rational majorant f of the mean time to reach z:  |L W + c - G| <= eps everywhere  => |h-W+W(z)| <= 2 eps f.
// Then test the optimality equation for h itself: D1h<ce exactly where the policy accepts, >ce where it rejects.
const M=70,LAM=24,z=[24,24];
const T=[50,48,47,46,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,25,24,23,22,21,21,20,19,19,18,17,16,16,15,14,14,13,13,12,11,11,10,10,9,8,8,7,7,6,6,5,4,4,3,3,2,2,1,1];
const acc=(x,y)=>x<(T[y]||0);const w=M+2,k=(x,y)=>x*w+y;const c=n=>2*Math.max(0,n-39)+Math.max(0,n-50),CEf=4.0402;
// Gauss-Seidel for linear systems  r(x) + sum q (F(next)-F(x)) = 0 with F(z)=0
function gs(rhs,tol){const F=new Float64Array(w*w);for(let it=0;it<200000;it++){let d=0;for(let L=0;L<=M;L++)for(let y=0;y<=L;y++){const x=L-y;if(x===z[0]&&y===z[1])continue;let num=rhs(x,y),den=x+y;if(x)num+=x*F[k(x-1,y+1)];if(y)num+=y*F[k(x,y-1)];if(acc(x,y)){num+=LAM*F[k(x+1,y)];den+=LAM;}if(den===0)continue;const v=num/den;d=Math.max(d,Math.abs(v-F[k(x,y)]));F[k(x,y)]=v;}if(d<tol)break;}return F;}
const cp=(x,y)=>c(x+y)+(acc(x,y)?0:LAM*CEf);
const f=gs(()=>1,1e-12); // mean hitting times
const a1=gs(cp,1e-13),z0=k(...z); // cost until z ; gain from renewal at z
const out=(F,x,y)=>{let r=0;if(x)r+=x*(F[k(x-1,y+1)]-F[k(x,y)]);if(y)r+=y*(F[k(x,y-1)]-F[k(x,y)]);if(acc(x,y))r+=LAM*(F[k(x+1,y)]-F[k(x,y)]);return r;};
const gain=(cp(...z)+out(a1,...z))/(1+out(f,...z));
const h=new Float64Array(w*w);for(let i=0;i<w*w;i++)h[i]=a1[i]-gain*f[i];
// ---- exact part : unit 1/U, U=5000*2^48
const TW=1n<<48n,U=5000n*TW;const big=v=>BigInt(Math.round(v*2**44))*5000n*16n; const H=Array.from(h,big),Fb=Array.from(f,v=>big(v*1.001)),G=big(gain),CE=20201n*TW;Fb[z0]=0n;
const outB=(F,x,y)=>{let r=0n;if(x)r+=BigInt(x)*(F[k(x-1,y+1)]-F[k(x,y)]);if(y)r+=BigInt(y)*(F[k(x,y-1)]-F[k(x,y)]);if(acc(x,y))r+=24n*(F[k(x+1,y)]-F[k(x,y)]);return r;};
let eps=0n,fok=true,fmax=0n;for(let x=0;x<=M;x++)for(let y=0;x+y<=M;y++){let r=BigInt(c(x+y))*U+(acc(x,y)?0n:24n*CE)-G+outB(H,x,y);if(r<0n)r=-r;if(r>eps)eps=r;const F=Fb[k(x,y)];if(F<0n)fok=false;if(F>fmax)fmax=F;if(!(x===z[0]&&y===z[1])&&outB(Fb,x,y)>-U)fok=false;}
const err=4n*eps*fmax/U+1n;const fl=v=>Number(v*(10n**15n)/U)/1e15;
console.log('gain',gain,'eps',fl(eps),'hitting-time majorant ok',fok,'max',fl(fmax),'error of D1h',fl(err));
let ok=true,mm=null;for(let x=0;x<M;x++)for(let y=0;x+y<M;y++){const u=H[k(x+1,y)]-H[k(x,y)]-CE;if(acc(x,y)?!(u<-err):!(u>err))ok=false;const m=u<0n?-u:u;if(mm===null||m<mm)mm=m;}
console.log('policy table satisfies the optimality equation strictly in all states:',ok,' smallest |D1h-ce|:',fl(mm));
let edge=true;const wm=CE-3n*U;for(let x=0;x<M;x++){const y=M-1-x;if(H[k(x+1,y)]-H[k(x,y)]-err<CE||H[k(x,y+1)]-H[k(x,y)]-err<wm)edge=false;}
console.log('edge conditions:',edge&&3n*U>=wm);
const A=H[k(50,0)]-H[k(49,0)],B=H[k(49,1)]-H[k(48,1)];console.log('D1h(49,0)-ce',fl(A-CE),' D1h(48,1)-ce',fl(B-CE),' proved D1h(49,0)<ce<D1h(48,1):',A+err<CE&&B-err>CE);
