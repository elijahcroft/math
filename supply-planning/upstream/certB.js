// Second, separately written check. BigInt only for every claim. Method: sub- and super-solutions.
// Uniformised operator (T W)(x) with total rate R = lam + M + al (integers after scaling) is monotone; if TL>=L and TU<=U then L<=V_M<=U.
// lam=24, al=1/5, mu1=mu2=1, c(n)=4(n-39)^+ +(n-47)^+, ce=6.1602. All data multiplied by 10000*S.  Times 5 to clear al.
const M=70, S=1n<<70n, CE=61602n*S/1n, UNIT=10000n*S; // value v means v/UNIT
const cost=n=>UNIT*BigInt(4*Math.max(0,n-39)+Math.max(0,n-47));
const key=(x,y)=>x*(M+2)+y;
// floating guess by policy evaluation sweeps (Gauss-Seidel over levels), quite different from program A
const F=new Float64Array((M+2)*(M+2));const cf=n=>4*Math.max(0,n-39)+Math.max(0,n-47);
for(let it=0;it<20000;it++){let d=0;for(let L=0;L<=M;L++)for(let y=0;y<=L;y++){const x=L-y;let num=cf(L),den=0.2;if(x){num+=x*F[key(x-1,y+1)];den+=x;}if(y){num+=y*F[key(x,y-1)];den+=y;}
  const rej=(num+24*6.1602)/den, acc=L<M?(num+24*F[key(x+1,y)])/(den+24):Infinity;
  // the equation v = (num+24 min(ce+v, up))/(den+24): solution is min(rej,acc) as both are fixed points of monotone maps
  const v=Math.min(rej,acc);d=Math.max(d,Math.abs(v-F[key(x,y)]));F[key(x,y)]=v;}if(d<1e-13)break;}
const toBig=v=>{const k=2**44;return BigInt(Math.round(v*k))*(UNIT/(1n<<44n));};
const G=5n*24n+5n*BigInt(M)+1n; // 5*(lam+M+al)
function T5(W,x,y){ // returns 5*R*(T W)(x) exactly
  const L=x+y,w=W[key(x,y)];let r=5n*cost(L);let stay=BigInt(M-L)*5n; // mu=1: unused service capacity
  const reject=CE+w;const a=L<M&&W[key(x+1,y)]<reject?W[key(x+1,y)]:reject;r+=120n*a;
  if(x)r+=5n*BigInt(x)*W[key(x-1,y+1)];if(y)r+=5n*BigInt(y)*W[key(x,y-1)];r+=stay*w;return r;}
function tryEps(e){const E=BigInt(Math.round(e*1e18))*(UNIT/1000000000000000000n);const Lo=[],Up=[];for(let x=0;x<=M;x++)for(let y=0;x+y<=M;y++){const b=toBig(F[key(x,y)]);Lo[key(x,y)]=b-E;Up[key(x,y)]=b+E;}
  for(let x=0;x<=M;x++)for(let y=0;x+y<=M;y++){const k=key(x,y);if(T5(Lo,x,y)<G*Lo[k])return null;if(T5(Up,x,y)>G*Up[k])return null;}return {Lo,Up};}
let e=1e-13,r=null;while(!(r=tryEps(e))&&e<1e-6)e*=2;
const {Lo,Up}=r;console.log('bracket half-width',e,'on',Lo.filter(z=>z!==undefined).length,'states');
const lo=(p,q)=>Lo[key(...p)]-Up[key(...q)],up=(p,q)=>Up[key(...p)]-Lo[key(...q)];const fl=z=>Number(z*1000000000000n/UNIT)/1e12;
console.log('D1V(46,0) in',fl(lo([47,0],[46,0])),fl(up([47,0],[46,0])),' D1V(45,1) in',fl(lo([46,1],[45,1])),fl(up([46,1],[45,1])),' ce',fl(CE));
console.log('D1V(46,0)<ce<D1V(45,1) proved:',up([47,0],[46,0])<CE&&lo([46,1],[45,1])>CE);
// edge: every state of level M-1 : D1V>=ce, D2V>=1.2*ce-5
let ok=true;const wm=12n*CE/10n-5n*UNIT;for(let x=0;x<M;x++){const y=M-1-x;if(lo([x+1,y],[x,y])<CE)ok=false;if(lo([x,y+1],[x,y])<wm)ok=false;}
console.log('edge conditions (unlimited model = cut model):',ok, '; 5>=1.2*wm:',5n*UNIT*10n>=12n*wm);
const Th=[];let strict=true;for(let y=0;y<M;y++){let t=0;for(let x=0;x+y<M;x++){const A=up([x+1,y],[x,y])<CE,R=lo([x+1,y],[x,y])>CE;if(!A&&!R)strict=false;if(A)t=x+1;}Th.push(t);}
console.log('thresholds',Th.slice(0,20).join(' '),'... strict decisions everywhere:',strict);
