// Ferguson, Best-choice problems with dependent criteria, (4.3),(4.7): exact test, every n, integers with rigorous rounding bounds
const N=+process.argv[2]; const S=10n**45n;
const H=[0n],K=[0n]; for(let i=1;i<=N;i++){const b=BigInt(i);H.push(H[i-1]+S/b);K.push(K[i-1]+S/(b*b));} // floors, error<i units
function sg(n,r){ // sign of (r+1)(2n-r)-B(r+1), i.e. >=0 <=> Q(r+1,s)<=Q(r,s)
 const s=Math.floor(n/2)+1,nb=BigInt(n),sb=BigInt(s),rb=BigInt(r);
 // sum_{j=r+1}^{s-1}(2n-j)/(j-1) = (2n-1)(H[s-2]-H[r-1])-(s-1-r)
 const w=sb*(sb-1n)*(2n*nb-1n);
 const B=(2n*nb-1n)*(H[s-2]-H[r-1])-(sb-1n-rb)*S+w*(K[n-1]-K[s-2]);
 const err=(2n*nb)*nb*2n+w*nb*2n; const g=(rb+1n)*(2n*nb-rb)*S-B;
 if(g>err)return 1; if(g<-err)return -1; return 0;}
const phi=1-1/Math.SQRT2, lam=(1-2*Math.log(2*phi))/Math.SQRT2; console.log('lambda',lam);
let bad=[],und=0,close=1;
for(let n=5;n<=N;n++){const v=n*phi+lam;const f=Math.floor(v);const fr=v-f;close=Math.min(close,fr,1-fr);
 const s=Math.floor(n/2)+1; if(f>=s){console.log('skip',n);continue}
 // optimal r = f iff g(f)>=0 and g(f-1)<0
 let r=f; while(r<s-1&&sg(n,r)<0)r++; while(r>2&&sg(n,r-1)>0)r--;
 if(sg(n,r)===0||(r>2&&sg(n,r-1)===0))und++;
 if(r!==f)bad.push([n,r,f]);}
console.log('n=5..'+N,'exceptions',JSON.stringify(bad),'undecided',und,'closest approach to integer',close);
