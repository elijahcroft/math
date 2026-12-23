// program 2 (separate method, BigInt fractions): discrete-time chain, fixation from S written as h(S); solved by
// state elimination (censoring) on transition probabilities, not by a linear-system solver.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
const F=(p,q=1n)=>{p=BigInt(p);q=BigInt(q);const g=gcd(p,q)||1n;return q<0n?[-p/g,-q/g]:[p/g,q/g];};
const add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),sub=(a,b)=>add(a,[-b[0],b[1]]);
const Z=F(0),O=F(1),num=a=>Number(a[0]*10n**30n/a[1])/1e30;
function chain(W,r){const n=W.length,full='1'.repeat(n),none='0'.repeat(n);const P=new Map();
 for(let s=0;s<2**n;s++){const S=s.toString(2).padStart(n,'0'),row=new Map();P.set(S,row);if(S==full||S==none)continue;
  let tot=Z;for(const c of S)tot=add(tot,c=='1'?r:O);
  for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(W[x][y][0]){const p=mul(div(S[x]=='1'?r:O,tot),W[x][y]);const S2=S.slice(0,y)+S[x]+S.slice(y+1);row.set(S2,add(row.get(S2)||Z,p));}
  let c=Z;for(const p of row.values())c=add(c,p);if(num(c)!=1||c[0]!=c[1])throw 'row sum';}
 return {P,full,none,n};}
function fix(W,r){const res=[];for(let v=0;v<W.length;v++){const {P,full,none,n}=chain(W,r);const start='0'.repeat(v)+'1'+'0'.repeat(n-v-1);
  for(const S of [...P.keys()])if(S!=full&&S!=none&&S!=start){const row=P.get(S),stay=row.get(S)||Z,esc=sub(O,stay);row.delete(S);P.delete(S);
   for(const [,ro] of P){const a=ro.get(S);if(!a)continue;ro.delete(S);for(const [U,p] of row)ro.set(U,add(ro.get(U)||Z,mul(a,div(p,esc))));}}
  const ro=P.get(start);res.push(div(ro.get(full)||Z,add(ro.get(full)||Z,ro.get(none)||Z)));}return res;}
function run(W,r){const n=W.length,x=fix(W,r);let s=Z;for(let v=0;v<n;v++){let T=Z;for(let u=0;u<n;u++)T=add(T,W[u][v]);s=add(s,mul(sub(O,T),x[v]));}return {s,x};}
module.exports={F,run,num};
if(require.main===module){const g4=(be,ga)=>[[Z,Z,O,Z],[Z,Z,O,Z],[Z,Z,sub(O,be),be],[ga,ga,Z,sub(O,add(ga,ga))]];
 for(const [be,ga,r] of [[F(1,100),F(1,300),F(1,10000)],[F(1,100),F(1,250),F(1,10000)],[F(1,50),F(1,150),F(1,10000)]]){const {s,x}=run(g4(be,ga),r);
  console.log(be.join('/'),ga.join('/'),r.join('/'),'sum =',s.join('/'),num(s));console.log('  x',x.map(a=>a.join('/')+' ~ '+(Number(a[0])/Number(a[1])).toExponential(4)).join('\n    '));}}
