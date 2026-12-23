// Independent exact check on Kargin's own (n+1)x(n+1) magnetization chain:
// P(k,k+1)=(n-k)/n * 1/(1+exp((n-2k-1)2J-2H)),  P(k,k-1)=k/n * 1/(1+exp(-(n-2k+1)2J+2H)).  a=exp(2J), D=exp(2H) rational.
// Sturm sequence of the symmetrised tridiagonal matrix (only products of off-diagonals enter) in BigInt fractions.
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=g(a,b)||1n;return[a/d,b/d]};
const add=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),sub=(x,y)=>F(x[0]*y[1]-y[0]*x[1],x[1]*y[1]),mul=(x,y)=>F(x[0]*y[0],x[1]*y[1]),div=(x,y)=>F(x[0]*y[1],x[1]*y[0]);
const pw=(x,m)=>{let r=F(1);const y=m<0?F(x[1],x[0]):x;for(let i=0;i<Math.abs(m);i++)r=mul(r,y);return r};
function above(n,a,D,c){ // number of eigenvalues of P that are > c
  const one=F(1),up=[],dn=[];for(let k=0;k<=n;k++){up.push(k<n?mul(F(n-k,n),div(one,add(one,div(pw(a,n-2*k-1),D)))):F(0));dn.push(k>0?mul(F(k,n),div(one,add(one,mul(pw(a,-(n-2*k+1)),D)))):F(0))}
  let q=null,cnt=0;for(let k=0;k<=n;k++){let d=sub(sub(sub(one,up[k]),dn[k]),c);if(k)d=sub(d,div(mul(up[k-1],dn[k]),q));if(d[0]===0n)throw 1;if(d[0]>0n)cnt++;q=d}return cnt}
function lam2(n,a,D){let lo=F(0),hi=F(1);for(let i=0;i<34;i++){const m=add(div(add(lo,hi),F(2)),F(1,10n**14n+31n));if(above(n,a,D,m)>=2)lo=m;else hi=m}return[Number(lo[0]*10n**15n/lo[1])/1e15,Number(hi[0]*10n**15n/hi[1])/1e15]}
const f=(n,a,D)=>{const[l,h]=lam2(n,a,D);return `lambda2 in (${l}, ${h})  n*(1-lambda2)=${(n*(1-l)).toFixed(9)}`};
console.log("n=4, exp(2H)=55");for(const a of [[1,1],[3,2],[2,1],[5,2],[3,1],[7,2],[4,1]])console.log("  exp(2J)="+a.join('/'),f(4,F(...a),F(55)));
// clean separating certificate: a rational c with lambda2(J=ln2/2) > c > lambda2(J=ln3/2)
const c=F(755,1000);console.log("certificate c=0.755: eigenvalues above c at exp2J=2:",above(4,F(2),F(55),c)," at exp2J=3:",above(4,F(3),F(55),c));
console.log("H=0 control n=4");for(const a of [[1,1],[2,1],[3,1],[4,1]])console.log("  exp(2J)="+a.join('/'),f(4,F(...a),F(1)));
