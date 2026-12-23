// Independent exact check (BigInt rationals). Average-cost model of Nadar, Akan, Scheller-Wolf (2016), bound Xbar.
// Policy evaluation via stationary distribution + relative values; then checks the optimality equation with strict signs.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
class F{constructor(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g}
 add(o){return new F(this.n*o.d+o.n*this.d,this.d*o.d)} sub(o){return new F(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new F(this.n*o.n,this.d*o.d)} div(o){return new F(this.n*o.d,this.d*o.n)} sgn(){return this.n>0n?1:this.n<0n?-1:0}
 num(){return Number(this.n)/Number(this.d)} toString(){return this.n+"/"+this.d}}
const fr=(a,b=1)=>new F(BigInt(a),BigInt(b)), Z=fr(0);
const START=JSON.parse(require("fs").readFileSync("start.json"));
function run(name,A,q,h,c,mu,lam,X){
 const m=A.length,n=A[0].length; let S=[[]]; for(let i=0;i<m;i++){const T=[];for(const s of S)for(let v=0;v<=X[i];v++)T.push([...s,v]);S=T}
 const id=new Map(S.map((s,k)=>[s.join(),k])),N=S.length;
 const ev=[]; for(let i=0;i<m;i++)ev.push({r:mu[i],c:Z,go:s=>s.map((v,k)=>k==i?v+q[i]:v)}); for(let j=0;j<n;j++)ev.push({r:lam[j],c:c[j],go:s=>s.map((v,k)=>v-A[k][j])});
 const to=ev.map(e=>S.map(s=>{const t=e.go(s);const k=id.get(t.join());return k===undefined?-1:k}));
 const hold=S.map(s=>s.reduce((a,v,i)=>a.add(h[i].mul(fr(v))),Z));
 // policy: start "produce when possible, fulfil when possible"
 let act=START[name]||to.map(r=>r.map(t=>t>=0)), val,g;
 for(let it=0;it<60;it++){
  // unknowns: val[0..N-1] with val[0]=0 replaced by g.  row k: g - sum r (val[to]-val[k]) = cost
  const M=[];for(let k=0;k<N;k++){const row=new Map();const ad=(j,x)=>{row.set(j,(row.get(j)||Z).add(x))};ad(0,fr(1));let cost=hold[k];
   ev.forEach((e,a)=>{if(act[a][k]){if(to[a][k]!==0)ad(to[a][k],Z.sub(e.r));if(k!==0)ad(k,e.r)}else cost=cost.add(e.r.mul(e.c))});M.push([row,cost])}
  for(let p=0;p<N;p++){let b=-1,bl=1e9;for(let r=p;r<N;r++){const v=M[r][0].get(p);if(v&&v.sgn()){if(M[r][0].size<bl){bl=M[r][0].size;b=r}}}
   if(b<0)throw "singular";[M[p],M[b]]=[M[b],M[p]];const pv=M[p][0].get(p);for(const [j,x] of M[p][0])M[p][0].set(j,x.div(pv));M[p][1]=M[p][1].div(pv);
   for(let r=0;r<N;r++)if(r!==p){const f=M[r][0].get(p);if(f&&f.sgn()){for(const [j,x] of M[p][0]){const y=(M[r][0].get(j)||Z).sub(f.mul(x));if(y.sgn())M[r][0].set(j,y);else M[r][0].delete(j)}M[r][1]=M[r][1].sub(f.mul(M[p][1]))}else M[r][0].delete(p)}}
  g=M[0][1];val=M.map(z=>z[1]);val[0]=Z;
  let ch=0;const nw=act.map((r,a)=>r.map((x,k)=>{if(to[a][k]<0)return false;const d=val[to[a][k]].sub(val[k]).sub(ev[a].c).sgn();const y=d<0?true:d>0?false:x;if(y!==x)ch++;return y}));act=nw;if(!ch)break}
 let ties=0;act.forEach((r,a)=>r.forEach((x,k)=>{if(to[a][k]>=0&&val[to[a][k]].sub(val[k]).sub(ev[a].c).sgn()===0)ties++}));
 // recurrent class
 const reach=k=>{const s=new Set([k]),st=[k];while(st.length){const u=st.pop();act.forEach((r,a)=>{if(r[u]&&!s.has(to[a][u])){s.add(to[a][u]);st.push(to[a][u])}})}return s};
 let R=reach(0);for(let go=1;go;){go=0;for(const u of R){const r=reach(u);if(r.size<R.size){R=r;go=1;break}}}
 console.log(name,"Xbar",X.join(),"optimal cost",g.toString(),"=",g.num(),"ties",ties,"recurrent",[...R].map(k=>"("+S[k].join()+")").sort().join(" "));
 // rule of thumb 1
 const D=[];for(let i=0;i<m;i++)D.push(A.map((r,k)=>k==i?Math.max(...r):Math.min(...r)));
 for(let j=0;j<n;j++){let b=-1;for(let k=0;k<n;k++)if(k!=j&&(b<0||c[k].sub(c[b]).sgn()>0))b=k;D.push(A.map(r=>r[b]))}
 for(const k of R)for(let a=0;a<ev.length;a++){let t=S[k];for(;;){t=t.map((v,i)=>v+D[a][i]);const y=id.get(t.join());if(y===undefined)break;if(!R.has(y))continue;const bad=a<m?(!act[a][k]&&act[a][y]):(act[a][k]&&!act[a][y]);
  if(bad){const z=k2=>to[a][k2]<0?"infeasible":val[to[a][k2]].sub(val[k2]).sub(ev[a].c);const p=z(k),r=z(y);console.log("  VIOLATION",a<m?"produce component "+(a+1):"fulfil product "+(a-m+1),"lattice step",D[a].join(),"x",S[k].join(),"advantage",String(p),p.num?p.num():"","y",t.join(),"advantage",String(r),r.num?r.num():"")}}}
}
const L=(...v)=>v.map(z=>Array.isArray(z)?fr(...z):fr(z));
for(const X of [3,4,8,16])run("E1",[[1,2,1]],[2],L(10),L(5,80,100),L([1,2]),L([1,10],[1,5],[1,10]),[X]);
run("E1b",[[3,1,2]],[3],L(10),L(40,5,200),L(1),L(1,[1,5],[1,10]),[16]);
run("E5",[[3,2,1],[1,1,1]],[3,3],L(10,2),L(20,5,80),L(5,5),L(2,[1,5],[1,5]),[9,7]);
run("E6",[[2,1],[5,2]],[2,3],L(1,10),L(5,20),L([1,5],5),L(1,2),[12,10]);
run("E7_BD",[[1,1],[2,3]],[2,2],L(3,5),L(80,40),L([1,5],1),L([1,10],1),[10,10]);
run("E8_ABC",[[1,1,2],[1,2,1]],[4,2],L(3,5),L(100,40,20),L([1,5],5),L([1,10],[1,2],[1,10]),[10,10]);
run("E9_noDelta",[[2,1,3]],[2],L(5),L(80,5,60),L(1),L(1,2,1),[30]);
