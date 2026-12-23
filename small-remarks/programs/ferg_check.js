// second program: exact comparison of Q_n(r,s) and Q_n(r+1,s) with BigInt fixed point and rounding bounds
const n=BigInt(process.argv[2]),r0=BigInt(process.argv[3]);const S=10n**60n;
function Q(r,s){ // (r-1)/(r n^2) [ sum_{j=r}^{s-1}(2n-j)/(j-1) + s(s-1)(2n-1) sum_{j=s}^n 1/(j-1)^2 ], returns lower bound and width (scaled)
 let A=0n,c=0n;for(let j=r;j<s;j++){A+=(2n*n-j)*S/(j-1n);c++}
 let B=0n;for(let j=s;j<=n;j++)B+=S/((j-1n)*(j-1n));
 const w=s*(s-1n)*(2n*n-1n);return [ (r-1n)*(A+w*B), (r-1n)*(c+w*(n-s+1n)), r ]}
const s=n/2n+1n;const [a,ea,ra]=Q(r0,s),[b,eb,rb]=Q(r0+1n,s);
// compare a/ra with b/rb
const lo=(a*rb-(b+eb)*ra),hi=((a+ea)*rb-b*ra);
console.log('n',n,'s',s,'Q('+r0+')-Q('+(r0+1n)+') sign certain:',lo>0n?'positive':hi<0n?'negative':'undecided');
for(const t of [s-1n,s+1n]){const [x,ex]=Q(r0,t);console.log(' s=',t,'worse than s?',(x+ex)<a)}
