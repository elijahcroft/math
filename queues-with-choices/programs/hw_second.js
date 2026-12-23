// second program for Hassin-Wang. run(): type fixed at service start (NOT the paper's model); runP(): the paper's model, type follows the current state.
// N customers, one server; state = [type in service or -1, active low, active high]; mean number active, exact BigInt fractions
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a};
const f=(a,b=1n)=>{if(b<0n){a=-a;b=-b}const d=g(a,b)||1n;return[a/d,b/d]};
const add=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),mul=(x,y)=>f(x[0]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],inv=x=>f(x[1],x[0]);
function run(N,mu,la,high){ // high(i,l,h): type chosen when i are inactive (the chooser included), l,h active
  const key=s=>s.join(),S=[],ix={},T=[];
  const start=high(N,0,0)?1:0,push=s=>{const k=key(s);if(!(k in ix)){ix[k]=S.length;S.push(s)}return ix[k]};
  push([start,0,0]);
  for(let q=0;q<S.length;q++){const [t,l,h]=S[q],i=N-l-h;
    if(t>=0){const L=l+(t===0),H=h+(t===1),r=i-1;T.push([q,push([r?(high(r,L,H)?1:0):-1,L,H]),mu[t]])}
    for(const y of[0,1]){const c=[l,h][y];if(!c)continue;const L=l-(y===0),H=h-(y===1);T.push([q,push([t>=0?t:(high(1,L,H)?1:0),L,H]),la[y]*BigInt(c)])}}
  const n=S.length,A=S.map(()=>Array.from({length:n+1},()=>[0n,1n]));
  for(const[a,b,r]of T){A[b][a]=add(A[b][a],[r,1n]);A[a][a]=add(A[a][a],[-r,1n])}
  A[n-1]=Array.from({length:n+1},()=>[1n,1n]);
  for(let c=0;c<n;c++){let p=c;while(!A[p][c][0])p++;[A[c],A[p]]=[A[p],A[c]];const v=inv(A[c][c]);A[c]=A[c].map(x=>mul(x,v));
    for(let r=0;r<n;r++)if(r!==c&&A[r][c][0]){const m=neg(A[r][c]);A[r]=A[r].map((x,j)=>add(x,mul(m,A[c][j])))}}
  let z=[0n,1n];S.forEach((s,k)=>z=add(z,mul(A[k][n],[BigInt(s[1]+s[2]),1n])));return z}
// paper's model: state (i,h); product-free solve by building pi through its own balance equations with node BigInt
function runP(N,mu,la,high){
  const S=[],ix={};for(let h=N;h>=0;h--)for(let l=N-h;l>=0;l--){ix[l+","+h]=S.length;S.push([l,h])}
  const n=S.length,A=S.map(()=>Array.from({length:n+1},()=>[0n,1n]));
  const t=(a,b,r)=>{A[b][a]=add(A[b][a],[r,1n]);A[a][a]=add(A[a][a],[-r,1n])};
  S.forEach(([l,h],k)=>{const i=N-l-h;if(l)t(k,ix[(l-1)+","+h],la[0]*BigInt(l));if(h)t(k,ix[l+","+(h-1)],la[1]*BigInt(h));
    if(i){const H=high(i,l,h);t(k,H?ix[l+","+(h+1)]:ix[(l+1)+","+h],mu[H?1:0])}});
  A[n-1]=Array.from({length:n+1},()=>[1n,1n]);
  for(let c=0;c<n;c++){let p=c;while(!A[p][c][0])p++;[A[c],A[p]]=[A[p],A[c]];const v=inv(A[c][c]);A[c]=A[c].map(x=>mul(x,v));
    for(let r=0;r<n;r++)if(r!==c&&A[r][c][0]){const m=neg(A[r][c]);A[r]=A[r].map((x,j)=>add(x,mul(m,A[c][j])))}}
  let z=[0n,1n];S.forEach(([l,h],k)=>z=add(z,mul(A[k][n],[BigInt(l+h),1n])));return z}
const show=(n,z)=>console.log(n,z[0]+"/"+z[1],Number(z[0]*10n**12n/z[1])/1e12);
show("N=3 low iff 1 inactive      ",run(3,[1n,4n],[5n,20n],i=>i>1));
show("N=3 also low at 2, other high",run(3,[1n,4n],[5n,20n],(i,l,h)=>!(i===1||(i===2&&h===1))));
show("N=4 low iff <=1 inactive    ",run(4,[1n,2n],[1n,2n],i=>i>1));
show("N=4 low iff <=2 inactive    ",run(4,[1n,2n],[1n,2n],i=>i>2));
show("N=4 low iff <=3 inactive    ",run(4,[1n,2n],[1n,2n],i=>i>3));
console.log("--- the paper's model (type may change when the state changes)");
show("N=3 low iff 1 inactive      ",runP(3,[1n,4n],[5n,20n],i=>i>1));
show("N=3 also low at 2, other high",runP(3,[1n,4n],[5n,20n],(i,l,h)=>!(i===1||(i===2&&h===1))));
for(const t of[1,2,3])show("N=4 low iff <="+t+" inactive    ",runP(4,[1n,2n],[1n,2n],i=>i>t));
