// Independent exact check of Arts (TU/e 2013) Theorems 4.1/4.2, m=2 repair stages, 3 demand states. BigInt rationals.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
class F{constructor(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g}
 add(o){return new F(this.n*o.d+o.n*this.d,this.d*o.d)} sub(o){return new F(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new F(this.n*o.n,this.d*o.d)} div(o){return new F(this.n*o.d,this.d*o.n)} sgn(){return this.n>0n?1:this.n<0n?-1:0}
 num(){const s=10n**25n;return Number(this.n*s/this.d)/1e25}}
const Z=new F(0n); const dec=s=>{s=String(s);if(s.includes("e"))return new F(BigInt(Number(s)));const [a,b=""]=s.split(".");return new F(BigInt(a+b),10n**BigInt(b.length))};
// P(min(D,S)=c, Y(le)=z | Y(0)=y): expm by Taylor + squaring in 80-digit fixed point (rows sum to 1, so rounding errors at most double per squaring)
const SC=10n**80n; const fx=f=>f.n*SC/f.d;
function demand(lam,q,S,le){const K=lam.length,N=(S+1)*K,ix=(c,y)=>c*K+y; const G=Array.from({length:N},()=>Array(N).fill(Z));
 for(let c=0;c<=S;c++)for(let y=0;y<K;y++){if(c<S){G[ix(c,y)][ix(c+1,y)]=G[ix(c,y)][ix(c+1,y)].add(lam[y]);G[ix(c,y)][ix(c,y)]=G[ix(c,y)][ix(c,y)].sub(lam[y])}
  for(let z=0;z<K;z++)if(z!=y){G[ix(c,y)][ix(c,z)]=G[ix(c,y)][ix(c,z)].add(q[y][z]);G[ix(c,y)][ix(c,y)]=G[ix(c,y)][ix(c,y)].sub(q[y][z])}}
 const sq=24,h=le.div(new F(2n**BigInt(sq))); const B=G.map(r=>r.map(v=>fx(v.mul(h))));
 const mm=(A,C)=>A.map(r=>{const o=Array(N).fill(0n);for(let k=0;k<N;k++)if(r[k])for(let j=0;j<N;j++)if(C[k][j])o[j]+=r[k]*C[k][j];return o.map(v=>v/SC)});
 let E=B.map((r,i)=>r.map((_,j)=>i==j?SC:0n)),X=E.map(r=>r.slice()); for(let k=1n;k<40n;k++){X=mm(X,B).map(r=>r.map(v=>v/k));E=E.map((r,i)=>r.map((v,j)=>v+X[i][j]))}
 for(let i=0;i<sq;i++)E=mm(E,E); return (y,c)=>{let s=0n;for(let z=0;z<K;z++)s+=E[ix(0,y)][ix(c,z)];return new F(s,SC)}}
function solve(name,o,M,avg){const mu=o.mu.map(dec),lam=o.lam.map(dec),q=o.q.map(r=>r.map(dec)),S=o.S,le=dec(o.le),al=avg?Z:dec(o.al),ce=dec(o.ce),K=lam.length;
 const P=demand(lam,q,S,le); const st=[],id=new Map(); for(let y=0;y<K;y++)for(let a=0;a<=M;a++)for(let b=0;a+b<=M;b++){id.set([a,b,y].join(),st.length);st.push([a,b,y])}
 const N=st.length,ix=(a,b,y)=>id.get([a,b,y].join());
 // cost p E(D-(S-x))^+ minus the constant p E D (independent of x): x-S for x>=S, else -E min(D,S-x)
 const cost=st.map(([a,b,y])=>{const x=a+b;if(x>=S)return new F(BigInt(x-S));let s=Z,tail=new F(1n);for(let c=0;c<S-x;c++){const pr=P(y,c);s=s.add(pr.mul(new F(BigInt(c))));tail=tail.sub(pr)}return Z.sub(s.add(tail.mul(new F(BigInt(S-x)))))});
 let acc=st.map(([a,b])=>a+b<M?(a+b<S):false),V,g=Z,its=0;
 for(;;){its++;const rows=[];for(let k=0;k<N;k++){const [a,b,y]=st[k],row=new Map(),ad=(j,v)=>{if(avg&&j===0)return;const w=(row.get(j)||Z).add(v);if(w.sgn())row.set(j,w);else row.delete(j)};let r=cost[k];
   if(avg)row.set(0,new F(1n));ad(k,al);const go=(j,rt)=>{if(rt.sgn()){ad(k,rt);ad(j,Z.sub(rt))}};
   if(a)go(ix(a-1,b+1,y),mu[0].mul(new F(BigInt(a))));if(b)go(ix(a,b-1,y),mu[1].mul(new F(BigInt(b))));for(let z=0;z<K;z++)if(z!=y)go(ix(a,b,z),q[y][z]);
   if(acc[k]){go(ix(a+1,b,y),lam[y])}else r=r.add(lam[y].mul(ce));rows.push([row,r])}
  // Gauss-Jordan with sparse rows
  for(let p=0;p<N;p++){let bst=-1,sz=1e9;for(let r=p;r<N;r++)if(rows[r][0].has(p)&&rows[r][0].size<sz){sz=rows[r][0].size;bst=r}if(bst<0)throw "singular";[rows[p],rows[bst]]=[rows[bst],rows[p]];
   const pv=rows[p][0].get(p);for(const [j,v] of rows[p][0])rows[p][0].set(j,v.div(pv));rows[p][1]=rows[p][1].div(pv);
   for(let r=p+1;r<N;r++){const f=rows[r][0].get(p);if(!f)continue;for(const [j,v] of rows[p][0]){const w=(rows[r][0].get(j)||Z).sub(f.mul(v));if(w.sgn())rows[r][0].set(j,w);else rows[r][0].delete(j)}rows[r][1]=rows[r][1].sub(f.mul(rows[p][1]))}}
  const s=Array(N);for(let p=N-1;p>=0;p--){let v=rows[p][1];for(const [j,w] of rows[p][0])if(j!==p)v=v.sub(w.mul(s[j]));s[p]=v}
  V=s;if(avg){g=s[0];V=s.slice();V[0]=Z}
  let ch=0;const D=st.map(([a,b,y],k)=>a+b<M?V[ix(a+1,b,y)].sub(V[k]).sub(ce):null);const nw=acc.map((x,k)=>{if(!D[k])return false;const t=D[k].sgn();const w=t<0?true:t>0?false:x;if(w!==x)ch++;return w});acc=nw;
  if(!ch){let ties=0,mn=1e9;D.forEach(d=>{if(d){if(!d.sgn())ties++;mn=Math.min(mn,Math.abs(d.num()))}});
   console.log("\n"+name,avg?"AVERAGE COST":"discount rate "+o.al,"M="+M,"iterations",its,"ties",ties,"smallest |margin|",mn.toExponential(3));
   const lim=avg?o.EL:null; console.log(" optimal action when a part fails: E = expedite, . = regular repair (rows x1=0.., columns x2=0..)");
   for(let y=0;y<K;y++){console.log("  demand state",y,"rate",o.lam[y]);for(let a=0;a<=5;a++)console.log("    "+Array.from({length:6},(_,b)=>a+b<M?(acc[ix(a,b,y)]?".":"E"):" ").join(" "))}
   for(const [a,b,y] of o.show)console.log("  V("+(a+1)+","+b+")-V("+a+","+b+")-ce in demand state",y,"=",D[ix(a,b,y)].num());
   const W=(a,b,y)=>V[ix(a,b,y)];const y=o.show[0][2];console.log("  second differences at (0,0) state",y,": V11",W(2,0,y).sub(W(1,0,y)).sub(W(1,0,y)).add(W(0,0,y)).num()," V12",W(1,1,y).sub(W(1,0,y)).sub(W(0,1,y)).add(W(0,0,y)).num()," V22",W(0,2,y).sub(W(0,1,y)).sub(W(0,1,y)).add(W(0,0,y)).num());
   let mp=[1e9];for(const [a,b,y] of st)if(a+b+2<=M){const p=W(a+2,b,y).add(W(a,b+1,y)).sub(W(a+1,b,y)).sub(W(a+1,b+1,y));if(p.num()<mp[0])mp=[p.num(),[a,b,y].join(),p.sgn()]}console.log("  smallest value of (4.19) i=1, D1V(x+e1)-D1V(x+e2):",mp[0],"at (x1,x2,state)",mp[1],"exact sign",mp[2]);
   return}
 }}
const T1={mu:["1","0.7"],lam:["0.01","100000","0.01"],q:[["0","0.5","0.05"],["50","0","0"],["0","3","0"]],S:4,ce:"1.29",al:"0.01",le:"0.2",show:[[0,0,2],[1,0,2],[0,1,2],[0,2,2]]};
const T2={mu:["1","0.6"],lam:["0.01","100000","0.01"],q:[["0","0.2","0.06"],["70","0","0"],["0","5","0"]],S:4,ce:"1.03",al:"0.03",le:"0.07",show:[[0,0,2],[0,1,2],[1,0,2]]};
module.exports={solve,T1,T2,dec,F};
if(require.main===module){solve("Example T1",T1,7,false);solve("Example T1",T1,8,false);solve("Example T2",T2,7,false);}
