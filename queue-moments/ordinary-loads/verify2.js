// Second, independent check of a point certificate. BigInt rationals only. R=L h+v-c is evaluated from its definition at the
// lattice points of the two triangles xi+eta<=1, xi+eta>=1 of every unit cell (R is a polynomial of total degree <=8 there),
// converted to triangle Bernstein coefficients, whose min/max bound R on the closed triangle.
const fs=require('fs');
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}, lcm=(a,b)=>a/gcd(a,b)*b;
class R_{constructor(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g;} add(o){return new R_(this.n*o.d+o.n*this.d,this.d*o.d);} sub(o){return new R_(this.n*o.d-o.n*this.d,this.d*o.d);} mul(o){return new R_(this.n*o.n,this.d*o.d);} div(o){return new R_(this.n*o.d,this.d*o.n);} num(){ const k=10n**15n; return Number(this.n*k/this.d)/1e15; }}
const q=(a,b=1)=>new R_(BigInt(a),BigInt(b)), Z=q(0), ONE=q(1);
// optional 3rd argument r='num/den' (>1): uses P(v>=M) <= r^(-2M), valid if lam*m1<1 and lam*(sum w r^a - 1) <= 2(r-1)/(r+1) <= log r
function check(file,rs){
  const c=JSON.parse(fs.readFileSync(file)),P=c.P,N=2*P,M=c.M,at=c.at,B=Math.max(...at),w=c.w.map(x=>q(...x)),lam=q(...c.lam),nodes=c.nodes.map(x=>q(...x));
  if(w.reduce((a,b)=>a.add(b)).sub(ONE).n!==0n) throw 'weights';
  const m1=at.reduce((s,a,i)=>s.add(q(a).mul(w[i])),Z), A=ONE.div(q(2).sub(lam.mul(m1))); if(A.n<=0n) throw 'unstable';
  const H=c.H.map(r=>r.map(BigInt)), be=c.beta.map(BigInt), two=1n<<BigInt(c.bits);
  // Lagrange values and derivatives at t/N, common denominator LD
  const lag=t=>nodes.map((x,a)=>nodes.reduce((p,y,b)=>b===a?p:p.mul(t.sub(y)).div(x.sub(y)),ONE));
  const dlag=t=>nodes.map((x,a)=>{let s=Z;nodes.forEach((y,b)=>{if(b===a)return;let p=ONE.div(x.sub(y));nodes.forEach((z,e)=>{if(e!==a&&e!==b)p=p.mul(t.sub(z)).div(x.sub(z));});s=s.add(p);});return s;});
  const LL=[],DLg=[];for(let t=0;t<=N;t++){LL.push(lag(q(t,N)));DLg.push(dlag(q(t,N)));} let LD=1n;for(const r of [...LL,...DLg])for(const x of r)LD=lcm(LD,x.d);
  const L=LL.map(r=>r.map(x=>x.n*(LD/x.d))),dL=DLg.map(r=>r.map(x=>x.n*(LD/x.d)));
  // everything scaled by SC = two*LD^2*A.d*N^2 ; coordinates are integers in units 1/N
  const SC=two*LD*LD*A.d*BigInt(N*N), sA=SC/A.d*A.n, u=BigInt(N), f=A.d*u*u;
  const betaAt=t=>{let s=0n;for(let b=0;b<=P;b++)s+=L[t][b]*be[Math.min(b,P-b)];return s;}; // *two*LD
  function cellval(i,j,x,y,Lx){let s=0n;for(let a=0;a<=P;a++){let r=0n;const row=H[i*P+a];for(let b=0;b<=P;b++)r+=L[y][b]*row[j*P+b];s+=Lx[x][a]*r;}return s*f;}
  const memo=new Map();
  function h(v,d){ // v,d integers in units 1/N, v>=0, 0<=d<=B*N ; returns h*SC
    const key=v*4096+d; if(memo.has(key))return memo.get(key); let r; let j=Math.min(Math.floor(d/N),B-1),y=d-j*N;
    if(v<=M*N){let i=Math.min(Math.floor(v/N),M-1);r=cellval(i,j,v-i*N,y,L);}
    else{const V=BigInt(v),MM=BigInt(M*N);r=h(M*N,d)+sA*(V*V-MM*MM)/(u*u)+sA*BigInt(d)*(V-MM)/(u*u)+betaAt(y)*LD*A.d*u*(V-MM);} memo.set(key,r);return r;}
  function hv(i,v,d){ // one-sided v-derivative taken in cell i
    const j=Math.min(Math.floor(d/N),B-1),y=d-j*N; if(i<M)return cellval(i,j,v-i*N,y,dL); return 2n*sA*BigInt(v)/u+sA*BigInt(d)/u+betaAt(y)*LD*A.d*u*u; }
  let WD=lam.d;for(const x of w)WD=lcm(WD,x.d*lam.d);const lw=w.map(x=>{const y=x.mul(lam);return y.n*(WD/y.d);}),lm=lam.n*(WD/lam.d),cS=BigInt(c.c)*(SC/two);
  const jump=(v,d)=>{let s=0n;at.forEach((a,k)=>{const S=a*N;s+=lw[k]*(S<=d?h(v+S,d-S):h(v+d,S-d));});return s-lm*h(v,d);};
  // triangle Bernstein degree N: matrix from lattice values to coefficients
  const idx=[];for(let a=0;a<=N;a++)for(let b=0;a+b<=N;b++)idx.push([a,b]); const F=[1n];for(let k=1;k<=N;k++)F.push(F[k-1]*BigInt(k));
  const n=idx.length,pw=(x,e)=>BigInt(x)**BigInt(e); let Mx=idx.map(([a,b],r)=>[...idx.map(([s,t])=>new R_(F[N]/(F[s]*F[t]*F[N-s-t])*pw(a,s)*pw(b,t)*pw(N-a-b,N-s-t),u**BigInt(N))),...idx.map((_,k)=>k===r?ONE:Z)]);
  for(let k=0;k<n;k++){let p=k;while(Mx[p][k].n===0n)p++;[Mx[k],Mx[p]]=[Mx[p],Mx[k]];const g=Mx[k][k];Mx[k]=Mx[k].map(x=>x.n===0n?x:x.div(g));for(let r=0;r<n;r++)if(r!==k&&Mx[r][k].n!==0n){const e=Mx[r][k];Mx[r]=Mx[r].map((x,z)=>Mx[k][z].n===0n?x:x.sub(e.mul(Mx[k][z])));}}
  Mx=Mx.map(r=>r.slice(n)); let BD=1n;for(const r of Mx)for(const x of r)BD=lcm(BD,x.d); const BI=Mx.map(r=>r.map(x=>x.n*(BD/x.d)));
  const T=SC*WD; let lo=null,hi=null; const rep={},core={lo:null,hi:null},tail={lo:null,hi:null},far={}; let cur=0; const put=(num,den,tag)=>{const x=new R_(num,den);const lt=(a,b)=>a.n*b.d<b.n*a.d; if(lo===null||lt(x,lo))lo=x;if(hi===null||lt(hi,x))hi=x; const g=tag==='tail'?tail:(tag==='interior'&&cur>=M/2?(far[cur]=far[cur]||{lo:null,hi:null}):core); if(g.lo===null||lt(x,g.lo))g.lo=x;if(g.hi===null||lt(g.hi,x))g.hi=x;const y=x.num();rep[tag]=rep[tag]||[0,0];rep[tag][0]=Math.min(rep[tag][0],y);rep[tag][1]=Math.max(rep[tag][1],y);};
  for(let i=0;i<=M;i++)for(let j=0;j<B;j++)for(const up of [0,1]){ cur=i;
    const vals=idx.map(([a,b])=>{const x=up?N-a:a,y=up?N-b:b,v=i*N+x,d=j*N+y; return jump(v,d)-WD*hv(i,v,d)+WD*(SC/u*BigInt(v)-cS);});
    for(let r=0;r<n;r++){let s=0n;for(let k=0;k<n;k++)if(BI[r][k]!==0n)s+=BI[r][k]*vals[k];put(s,T*BD,i<M?'interior':'tail');}
    if(i===M) idx.forEach(([a,b],k)=>{const k0=idx.findIndex(([s,t])=>s===0&&t===b); if(vals[k]!==vals[k0]) throw 'tail depends on v';}); }
  // edge v=0 : univariate degree N
  let E=[];for(let a=0;a<=N;a++)E.push([...Array.from({length:N+1},(_,s)=>new R_(F[N]/(F[s]*F[N-s])*pw(a,s)*pw(N-a,N-s),u**BigInt(N))),...Array.from({length:N+1},(_,k)=>k===a?ONE:Z)]);
  for(let k=0;k<=N;k++){let p=k;while(E[p][k].n===0n)p++;[E[k],E[p]]=[E[p],E[k]];const g=E[k][k];E[k]=E[k].map(x=>x.div(g));for(let r=0;r<=N;r++)if(r!==k){const e=E[r][k];E[r]=E[r].map((x,z)=>x.sub(e.mul(E[k][z])));}}
  for(let j=0;j<B;j++){const vals=[];for(let y=0;y<=N;y++){let s=0n;for(let a=0;a<=P;a++)s+=dL[y][a]*H[0][j*P+a];s*=LD*f; vals.push(jump(0,j*N+y)-WD*s-WD*cS);} for(let r=0;r<=N;r++){let s=Z;for(let k=0;k<=N;k++)s=s.add(E[r][N+1+k].mul(new R_(vals[k])));put(s.n,s.d*T,'edge');}}
  put(jump(0,0)-WD*cS,T,'empty');
  if(rs){ const r=q(...rs.split('/').map(Number)); if(lam.mul(m1).sub(ONE).n>=0n) throw 'load'; const po=(x,e)=>new R_(x.n**BigInt(e),x.d**BigInt(e)); const E=at.reduce((s,a,k)=>s.add(w[k].mul(po(r,a))),Z);
    if(lam.mul(E.sub(ONE)).sub(q(2).mul(r.sub(ONE)).div(r.add(ONE))).n>0n) throw 'r not admissible'; const pr=ONE.div(po(r,2*M)); const pos=x=>x.n>0n?x:Z,neg=x=>x.n<0n?x:Z; lo=neg(core.lo).add(neg(tail.lo).mul(pr)); hi=pos(core.hi).add(pos(tail.hi).mul(pr));
    for(const i in far){ const x=ONE.div(po(r,2*Number(i))); lo=lo.add(neg(far[i].lo).mul(x)); hi=hi.add(pos(far[i].hi).mul(x)); } }  // cells i>=M/2 weighted by P(v>=i)<=r^(-2i)
  const cc=new R_(BigInt(c.c),two); return {name:c.name,lo:cc.add(lo),hi:cc.add(hi),rep};
}
const [f,g,rs]=process.argv.slice(2); const t=Date.now(); const a=check(f,rs),b=check(g,rs); const fmt=x=>[x.name,x.lo.num(),x.hi.num(),JSON.stringify(x.rep)].join(' ');
console.log(fmt(a));console.log(fmt(b)); const d=a.lo.sub(b.hi); console.log('E[W_F] lower bound > E[W_D] upper bound:',d.n>0n,'margin',d.num(),'time',(Date.now()-t)/1000);
