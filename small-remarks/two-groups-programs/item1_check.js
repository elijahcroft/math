// Program 2 (node, BigInt rationals, lumped chain, written separately): K>0, identity U_A D_B-U_B D_A=(al-be)K, D(i,j)>0 for all states, several r
const g=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
class R{constructor(a,b=1n){if(b<0n){a=-a;b=-b}const d=g(a,b)||1n;this.a=a/d;this.b=b/d}
 add(o){return new R(this.a*o.b+o.a*this.b,this.b*o.b)} sub(o){return new R(this.a*o.b-o.a*this.b,this.b*o.b)}
 mul(o){return new R(this.a*o.a,this.b*o.b)} div(o){return new R(this.a*o.b,this.b*o.a)} sg(){return this.a>0n?1:this.a<0n?-1:0}}
const q=(a,b=1)=>new R(BigInt(a),BigInt(b)); const Z=q(0),I=q(1);
function rates(s,n,p,qq,i,j){ // returns [upS,downS,upN,downN] without the factor r, from the stochastic matrix entries
  const P=s>1?p.div(q(s-1)):Z,Q=n>1?qq.div(q(n-1)):Z,al=I.sub(p).div(q(n)),be=I.sub(qq).div(q(s));
  return [q(i*(s-i)).mul(P).add(q(j*(s-i)).mul(be)), q(i*(s-i)).mul(P).add(q(i*(n-j)).mul(be)),
          q(j*(n-j)).mul(Q).add(q(i*(n-j)).mul(al)), q(j*(n-j)).mul(Q).add(q(j*(s-i)).mul(al))]}
function fix(s,n,p,qq,r){const id=(i,j)=>i*(n+1)+j,M=(s+1)*(n+1),A=[];
 for(let i=0;i<=s;i++)for(let j=0;j<=n;j++){const row=Array(M+1).fill(Z),k=id(i,j);
  if(k===0||k===M-1){row[k]=I;row[M]=k?I:Z}else{const [a,b,c,d]=rates(s,n,p,qq,i,j);const put=(v,x)=>{if(v.sg()){row[x]=row[x].sub(v);row[k]=row[k].add(v)}};
   put(a.mul(r),id(i+1,j));put(b,id(i-1,j));put(c.mul(r),id(i,j+1));put(d,id(i,j-1))} A.push(row)}
 for(let c=0;c<M;c++){let k=c;while(!A[k][c].sg())k++;[A[c],A[k]]=[A[k],A[c]];const iv=I.div(A[c][c]);
  for(let x=c;x<=M;x++)A[c][x]=A[c][x].mul(iv);
  for(let t=0;t<M;t++)if(t!==c&&A[t][c].sg()){const m=A[t][c];for(let x=c;x<=M;x++)if(A[c][x].sg())A[t][x]=A[t][x].sub(m.mul(A[c][x]))}}
 return (i,j)=>A[id(i,j)][M]}
let seed=12345;const rnd=k=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%k};
let cnt=0,states=0;const t0=Date.now();
while(Date.now()-t0<45000){const s=1+rnd(5),n=1+rnd(5);if(s+n<3)continue;
 const p=s>1?q(rnd(12),12):Z,qq=n>1?q(rnd(12),12):Z,r=[q(1,10),q(2,3),q(1),q(5,4),q(9)][rnd(5)];
 const c=q(s).mul(I.sub(p)).sub(q(n).mul(I.sub(qq))).sg();const f=fix(s,n,p,qq,r);cnt++;
 for(let i=0;i<s;i++)for(let j=0;j<n;j++){states++;const d=f(i+1,j).sub(f(i,j+1)).sg();if(d!==c){console.log('FAIL',s,n,p,qq,r,i,j);process.exit(1)}
  const A=rates(s,n,p,qq,i+1,j),B=rates(s,n,p,qq,i,j+1);const k=A[0].add(A[2]).mul(B[1].add(B[3])).sub(B[0].add(B[2]).mul(A[1].add(A[3]))).sg();
  if(k!==c){console.log('FAIL updown',s,n,i,j);process.exit(1)}}}
console.log('ok parameter sets',cnt,'state pairs',states);
