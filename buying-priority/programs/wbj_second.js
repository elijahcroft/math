// second program (separate): (1) delays from a truncated Markov chain with a tagged job, floating point;
// (2) certificate over ALL weight ratios with rational interval arithmetic (BigInt)
// alpha=1/2, loads 3/10 and 3/100, cost rates 2 : 1
const lam=[0.3,0.03],M1=26,M2=12;
function tagged(t,b){ // mean delay of a job of weight t: solve E h(n1,n2) by Gauss-Seidel; start law = stationary law
  const N=(M1+1)*(M2+1),id=(i,j)=>i*(M2+1)+j;let h=new Float64Array(N).fill(1),pi=new Float64Array(N).fill(1);
  for(let it=0;it<4000;it++){let d=0;for(let i=M1;i>=0;i--)for(let j=M2;j>=0;j--){const T=i*b[0]+j*b[1]+t;let r=1,s=1;
      if(i<M1){r+=lam[0];s+=lam[0]*h[id(i+1,j)];} if(j<M2){r+=lam[1];s+=lam[1]*h[id(i,j+1)];}
      if(i)s+=i*b[0]/T*h[id(i-1,j)]; if(j)s+=j*b[1]/T*h[id(i,j-1)];
      const v=s/(r); d=Math.max(d,Math.abs(v-h[id(i,j)]));h[id(i,j)]=v;} if(d<1e-14)break;}
  for(let it=0;it<20000;it++){let d=0;for(let i=0;i<=M1;i++)for(let j=0;j<=M2;j++){const T=i*b[0]+j*b[1];let r=(i<M1?lam[0]:0)+(j<M2?lam[1]:0)+(T>0?1:0),s=0;
      if(i)s+=lam[0]*pi[id(i-1,j)]; if(j)s+=lam[1]*pi[id(i,j-1)];
      if(i<M1)s+=(i+1)*b[0]/((i+1)*b[0]+j*b[1])*pi[id(i+1,j)]; if(j<M2)s+=(j+1)*b[1]/(i*b[0]+(j+1)*b[1])*pi[id(i,j+1)];
      const v=s/r;d=Math.max(d,Math.abs(v-pi[id(i,j)]));pi[id(i,j)]=v;} if(d<1e-15)break;}
  let S=0,E=0;for(let k=0;k<N;k++){S+=pi[k];E+=pi[k]*h[k];}return E/S;}
const x0=0.027533017,b=[1,x0];
const W2=tagged(x0,b),W1=tagged(1,b),V0=tagged(1e-9,b),e=1e-3;
const D2=-(tagged(x0*(1+e),b)-tagged(x0*(1-e),b))/(2*e),D1=-(tagged(1+e,b)-tagged(1-e,b))/(2*e);
console.log('chain: W1',W1,'W2',W2,'V(0)',V0,' 1/(1-.33)^2=',1/.67**2);
console.log('first-order conditions: sqrt(b2/b1) =',Math.sqrt(x0),' D2/(2 D1) =',D2/(2*D1));
console.log('class 2: change of cost per unit waiting cost when moving to weight 0+:',V0-W2-2*D2);
// ---- interval part
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
class Q{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}const k=g(n,d)||1n;this.n=n/k;this.d=d/k;}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d);} sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d);} mul(o){return new Q(this.n*o.n,this.d*o.d);} div(o){return new Q(this.n*o.d,this.d*o.n);}
 lt(o){return this.n*o.d<o.n*this.d;} num(){return Number(this.n*(10n**15n)/this.d)/1e15;}}
const S=10n**24n; const dn=q=>{let v=q.n*S/q.d;if(q.n<0n&&v*q.d!==q.n*S)v-=1n;return new Q(v,S);},up=q=>{let v=q.n*S/q.d;if(q.n>0n&&v*q.d!==q.n*S)v+=1n;return new Q(v,S);};
class I{constructor(a,b){this.a=dn(a);this.b=up(b===undefined?a:b);}
 add(o){return new I(this.a.add(o.a),this.b.add(o.b));} sub(o){return new I(this.a.sub(o.b),this.b.sub(o.a));}
 mul(o){const p=[this.a.mul(o.a),this.a.mul(o.b),this.b.mul(o.a),this.b.mul(o.b)];let l=p[0],h=p[0];for(const q of p){if(q.lt(l))l=q;if(h.lt(q))h=q;}return new I(l,h);}
 div(o){if(o.a.n<=0n&&o.b.n>=0n)throw 'div0';return this.mul(new I(new Q(1n).div(o.b),new Q(1n).div(o.a)));}}
const c=(n,d=1)=>new I(new Q(BigInt(n),BigInt(d))),r1=c(3,10),r2=c(3,100),one=c(1);
const frac=(num,den)=>num.div(den);
// share(u,v)=u/(u+v)=1/(1+v/u) keeps intervals tight
function pieces(yI){const x=yI.mul(yI); // b1=1,b2=x
  const p=one.div(one.add(x)),q=one.sub(p); // 1/(1+x), x/(1+x)
  // W1(1-r1/2-r2 q) - r1/2 W1 - r2 q W2 = 1 ; W2(1-r2/2-r1 p)- r2/2 W2 - r1 p W1 = 1
  const a11=one.sub(r1).sub(r2.mul(q)),a12=r2.mul(q),a21=r1.mul(p),a22=one.sub(r2).sub(r1.mul(p));
  const det=a11.mul(a22).sub(a12.mul(a21)),w1=a22.add(a12).div(det),w2=a11.add(a21).div(det);
  const half=c(1,2),qu=c(1,4),pq=p.mul(q);
  const f=(A,B)=>one.add(r1.mul(w1).mul(A)).add(r2.mul(w2).mul(B)),G=(A,B)=>one.sub(r1.mul(A)).sub(r2.mul(B));
  // at t=b1: shares (1/2,q), derivative weights (1/4,pq); at t=b2: shares (p,1/2), weights (pq,1/4)
  const D=(A,B,a,b)=>{const F=f(A,B),g_=G(A,B);return r1.mul(w1).mul(a).add(r2.mul(w2).mul(b)).div(g_).add(F.mul(r1.mul(a).add(r2.mul(b))).div(g_.mul(g_)));};
  return {D1:D(half,q,qu,pq),D2:D(p,half,pq,qu),w1,w2};}
const V00=one.div(c(67,100).mul(c(67,100)));
let n1=0,n2=0,deep=0,lo2=null,hi2=null;
function cert(a,b,dep){deep=Math.max(deep,dep);if(dep>60)throw 'no certificate near '+a.num();
  const y=new I(a,b);const {D1,D2,w2}=pieces(y);
  const F=y.mul(c(2)).mul(D1).sub(D2); // zero iff both first-order conditions hold
  if(F.a.n>0n||F.b.n<0n){n1++;return;}
  const R=V00.sub(w2).sub(c(2).mul(D2)); // class 2 to weight 0+
  if(R.b.n<0n){n2++;if(!lo2||a.lt(lo2))lo2=a;if(!hi2||hi2.lt(b))hi2=b;return;}
  const m=a.add(b).mul(new Q(1n,2n));cert(a,m,dep+1);cert(m,b,dep+1);}
cert(new Q(0n),new Q(1n),0);
console.log('ratio y in [0,1]: pieces with no first-order solution',n1,', pieces where class 2 gains by going to 0+',n2,', these lie in y=[',lo2.num(),hi2.num(),'], depth',deep);
// y>1: use u=1/y in (0,1): same formulas with roles exchanged
function pieces2(u){const X=u.mul(u);const q=one.div(one.add(X)),p=one.sub(q);
  const a11=one.sub(r1).sub(r2.mul(q)),a12=r2.mul(q),a21=r1.mul(p),a22=one.sub(r2).sub(r1.mul(p));
  const det=a11.mul(a22).sub(a12.mul(a21)),w1=a22.add(a12).div(det),w2=a11.add(a21).div(det);
  const half=c(1,2),qu=c(1,4),pq=p.mul(q);
  const f=(A,B)=>one.add(r1.mul(w1).mul(A)).add(r2.mul(w2).mul(B)),G=(A,B)=>one.sub(r1.mul(A)).sub(r2.mul(B));
  const D=(A,B,a,b)=>{const F=f(A,B),g_=G(A,B);return r1.mul(w1).mul(a).add(r2.mul(w2).mul(b)).div(g_).add(F.mul(r1.mul(a).add(r2.mul(b))).div(g_.mul(g_)));};
  return {D1:D(half,q,qu,pq),D2:D(p,half,pq,qu)};}
let n3=0;function cert2(a,b,dep){if(dep>60)throw 'no certificate (y>1)';const {D1,D2}=pieces2(new I(a,b));const F=c(2).mul(D1).sub(new I(a,b).mul(D2));
  if(F.a.n>0n){n3++;return;}const m=a.add(b).mul(new Q(1n,2n));cert2(a,m,dep+1);cert2(m,b,dep+1);}
cert2(new Q(0n),new Q(1n),0);console.log('ratio y>1: no first-order solution,',n3,'pieces');
