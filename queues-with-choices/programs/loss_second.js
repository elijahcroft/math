// second program, BigInt fractions, own construction: states = sorted lists of busy servers, power of cut equations avoided; plain elimination
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const fr=(n,d=1n)=>{if(d<0n){n=-n;d=-d}const h=g(n,d)||1n;return [n/h,d/h]};
const add=(x,y)=>fr(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>fr(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],inv=x=>fr(x[1],x[0]),sub=(x,y)=>add(x,neg(y));
function busyAll(rates,lam){ // embedded: expected return approach: beta = 1/(E time) computed by solving for mean visits via first-step equations
  // h[s]= stationary weights by solving pi with state full normalised to 1
  const k=rates.length,start='',idx={'':0},list=[[]];
  for(let q=0;q<list.length;q++){const s=list[q];const nb=[];
    for(let i=0;i<k;i++)if(!s.includes(i)){nb.push([...s,i].sort());break}
    s.forEach(i=>nb.push(s.filter(j=>j!==i)));
    for(const t of nb){const key=t.join();if(!(key in idx)){idx[key]=list.length;list.push(t)}}}
  const n=list.length,full=idx[[...Array(k).keys()].join()];
  // unknown pi[j], j!=full, pi[full]=1; balance at every state but full
  const M=[...Array(n)].map(()=>Array(n).fill(fr(0n)));
  list.forEach((s,a)=>{const tr=(t,r)=>{const b=idx[t.join()];M[b][a]=add(M[b][a],r);M[a][a]=sub(M[a][a],r)};
    for(let i=0;i<k;i++)if(!s.includes(i)){tr([...s,i].sort(),lam);break}
    s.forEach(i=>tr(s.filter(j=>j!==i),rates[i]))});
  const un=[...Array(n).keys()].filter(j=>j!==full);
  const A=un.map(r=>[...un.map(c=>M[r][c]),neg(M[r][full])]);
  const m=un.length;
  for(let c=0;c<m;c++){let p=c;while(A[p][c][0]===0n)p++;[A[c],A[p]]=[A[p],A[c]];const iv=inv(A[c][c]);
    for(let r=c+1;r<m;r++)if(A[r][c][0]!==0n){const f=mul(A[r][c],iv);for(let q=c;q<=m;q++)if(A[c][q][0]!==0n)A[r][q]=sub(A[r][q],mul(f,A[c][q]))}}
  const x=Array(m);for(let r=m-1;r>=0;r--){let s=A[r][m];for(let q=r+1;q<m;q++)s=sub(s,mul(A[r][q],x[q]));x[r]=mul(s,inv(A[r][r]))}
  let tot=fr(1n);x.forEach(v=>tot=add(tot,v));return inv(tot)}
const lam=fr(1n,100n),e=fr(9999000n);
const Z=d=>mul(sub(e,inv(d[d.length-1])),sub(fr(1n),busyAll(d,lam)));
const z=Z([fr(103n,400n),fr(99n,400n),fr(99n,400n),fr(99n,400n)]);
let best=null;for(let k=1;k<=5;k++){const v=Z(Array(k).fill(fr(1n,BigInt(k))));const dd=sub(z,v);console.log('identical',k,'Z',Number(v[0]*10n**12n/v[1])/1e12,'unequal minus identical',Number(dd[0]*10n**12n/dd[1])/1e12)}
console.log('beta unequal',busyAll([fr(103n,400n),fr(99n,400n),fr(99n,400n),fr(99n,400n)],lam).join('/'));
