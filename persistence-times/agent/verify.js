// CERTIFICATE, program B (node, BigInt). Independent of cert.py: all rationals kept as BigInt fractions,
// ln computed by Newton-free method: ln(q) via q = 2^k * r, then 6 successive square roots (integer sqrt, directed rounding) and an alternating/geometric series.
// Every number is an interval [lo,hi] of integers in units of 10^-50. Also a crude midpoint quadrature of the running cost as a sanity check.
const fs=require('fs'); const U=10n**50n;
const d=JSON.parse(fs.readFileSync(process.argv[2]));
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
class Q{constructor(n,e=1n){if(e<0n){n=-n;e=-e;}const g=gcd(n,e)||1n;this.n=n/g;this.d=e/g;}
 static p(s){const[a,b]=s.split('/');return new Q(BigInt(a),BigInt(b||1));}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d);} sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d);}
 mul(o){return new Q(this.n*o.n,this.d*o.d);} div(o){return new Q(this.n*o.d,this.d*o.n);} pos(){return this.n>0n;} zero(){return this.n===0n;} num(){return Number(this.n*10n**25n/this.d)/1e25;}}
const fl=(a,b)=>{let q=a/b;if((a%b!==0n)&&((a<0n)!==(b<0n)))q-=1n;return q;}; const ce=(a,b)=>-fl(-a,b);
const iv=q=>[fl(q.n*U,q.d),ce(q.n*U,q.d)];
const ad=(a,b)=>[a[0]+b[0],a[1]+b[1]], ng=a=>[-a[1],-a[0]];
const mq=(q,a)=>{const x=[a[0]*q.n,a[1]*q.n]; const lo=q.n>=0n?x[0]:x[1],hi=q.n>=0n?x[1]:x[0];return[fl(lo,q.d),ce(hi,q.d)];};
const isq=n=>{if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
function lnfix(lo,hi){ // ln of interval in units U, 1<=.. <=2 : take 6 square roots, x=1+t, t<0.011 ; ln(1+t)=sum (-1)^{j+1}t^j/j, alternating
 for(let i=0;i<6;i++){lo=isq(lo*U);hi=isq(hi*U)+1n;}
 const f=(t,up)=>{ // bounds of ln(1+t), t>=0
   let s=0n,pl=t,ph=t; const J=30; for(let j=1;j<=J;j++){const J_=BigInt(j); if(j%2){s+=up?ce(ph,J_):fl(pl,J_);}else{s-=up?fl(pl,J_):ce(ph,J_);} pl=fl(pl*t,U);ph=ce(ph*t,U);} 
   return up?s+ph:s-ph; }; // remainder smaller than first omitted term
 return [64n*f(lo-U,false),64n*f(hi-U,true)];}
let LN2=null; function ln2(){return LN2||(LN2=lnfix(2n*U,2n*U));}
const cache=new Map();
function ln(q){ if(!q.pos())throw 'ln<=0'; const key=q.n+'/'+q.d; if(cache.has(key))return cache.get(key); let k=0n,n=q.n,e=q.d; while(n>=2n*e){e*=2n;k++;} while(n<e){n*=2n;k--;}
 let r=lnfix(fl(n*U,e),ce(n*U,e)); const l=ln2(); r=k>=0n?ad(r,[k*l[0],k*l[1]]):ad(r,[k*l[1],k*l[0]]); cache.set(key,r); return r;}
// integral_0^1 ln(p+(q-p)t) dt = [G(q)-G(p)]/(q-p), G(x)=x ln x - x
const G=x=>x.zero()?[0n,0n]:ad(mq(x,ln(x)),ng(iv(x)));
const mean=(p,q)=>{const D=q.sub(p); return D.zero()?ln(p):mq(new Q(1n).div(D),ad(G(q),ng(G(p))));};
const beta=Q.p(d.beta),f=d.f.map(Q.p),lam=d.lam.map(Q.p),m=d.m,h=d.h.map(Q.p),Y=d.Y.map(y=>y.map(g=>g.map(Q.p))),a0=d.a0.map(r=>r.map(Q.p)); const one=new Q(1n),two=new Q(2n),six=new Q(6n),M=new Q(BigInt(m));
const sum=a=>a.reduce((x,y)=>x.add(y),new Q(0n));
const chk=(c,s)=>{if(!c)throw new Error('FAILED '+s);};
chk(sum(f).sub(one).zero(),'sum f');chk(sum(f.map((x,i)=>x.mul(lam[i]))).sub(one).zero(),'mean lambda');
for(const i of [0,1])for(let v=0;v<m;v++){chk(Y[0][i][v].sub(f[i].mul(one.sub(one.div(beta))).div(M)).zero(),'start');chk(Y[h.length][i][v].zero(),'end');}
let T=[0n,0n],crude=0;
const term=(a,meanlnW,intW)=>ad(mq(a,ad(ln(a),ng(meanlnW))),ad(ng(iv(a)),iv(intW)));
for(let j=0;j<h.length;j++){const A=Y[j],B=Y[j+1],F=X=>beta.mul(sum(lam.map((l,i)=>l.mul(sum(X[i]))))),F0=F(A),F1=F(B);chk(h[j].pos(),'h');
 let s=[0n,0n]; const nums=[];
 for(let i=0;i<2;i++){const s0=f[i].sub(sum(A[i])),s1=f[i].sub(sum(B[i]));chk(s0.pos()&&s1.pos(),'s');A[i].forEach(y=>chk(y.pos(),'y'));
  let a=a0[j][i];chk(a.pos(),'a');
  const intW=F0.mul(s0).add(F1.mul(s1)).div(two).sub(F1.sub(F0).mul(s1.sub(s0)).div(six)); // int of product of two linear functions
  s=ad(s,term(a,ad(mean(F0,F1),mean(s0,s1)),intW)); nums.push([a.num(),t=>(F0.num()*(1-t)+F1.num()*t)*(s0.num()*(1-t)+s1.num()*t)]);
  for(let v=0;v<m;v++){a=a.sub(B[i][v].sub(A[i][v]).div(h[j]));chk(a.pos(),'flux');
   s=ad(s,term(a,ad(ln(M),mean(A[i][v],B[i][v])),M.mul(A[i][v].add(B[i][v])).div(two))); const p=A[i][v].num(),q=B[i][v].num(); nums.push([a.num(),t=>m*(p*(1-t)+q*t)]);}}
 T=ad(T,mq(h[j],s));
 const K=2000;for(const[a,W]of nums)for(let r=0;r<K;r++){const w=W((r+.5)/K);crude+=h[j].num()/K*(a*Math.log(a/w)-a+w);} }
let AL=ng(iv(Q.p(d.D).div(beta))); f.forEach((x,i)=>{AL=ad(AL,mq(x,ln(one.add(lam[i].mul(Q.p(d.D))))));});
const s50=x=>{const n=x<0n;const s=(n?-x:x).toString().padStart(51,'0');return(n?'-':'')+s.slice(0,-50)+'.'+s.slice(-50,-26);};
console.log(process.argv[2],'beta',d.beta,'segments',h.length);
console.log(' cost   in [',s50(T[0]),',',s50(T[1]),']  crude quadrature',crude.toFixed(9));
console.log(' formula A >=',s50(AL[0])); console.log(' cost < A certified:',T[1]<AL[0],' margin >=',s50(AL[0]-T[1]));
