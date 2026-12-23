// Second, separately written program: exact rational arithmetic (BigInt), equilibrium by SHOOTING.
// Original coordinates: market [0,1]. Guess the first load l1, then l_{j+1}=l_j-(1-a)/a*(|s_{j+1}-b_j|-|s_j-b_j|), b_{j+1}=b_j+l_{j+1};
// b_n is an increasing piecewise linear function of l1, solve b_n=1 exactly by Newton/bisection.
const abs=x=>x<0n?-x:x;function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
class Q{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d)||1n;this.n=n/g;this.d=d/g;}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d);}sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d);}
 mul(o){return new Q(this.n*o.n,this.d*o.d);}div(o){return new Q(this.n*o.d,this.d*o.n);}
 cmp(o){const v=this.n*o.d-o.n*this.d;return v>0n?1:v<0n?-1:0;}ab(){return new Q(abs(this.n),this.d);}
 num(){const s=60n;return Number(this.n*(10n**s)/this.d)/1e60;}toString(){return this.d===1n?`${this.n}`:`${this.n}/${this.d}`;}}
const q=(a,b=1)=>new Q(a,b),ZERO=q(0),ONE=q(1);
function shoot(s,beta,l1){let l=l1,dl=ONE,b=l1,db=ONE;const B=[b];
 for(let j=0;j+1<s.length;j++){const u=s[j+1].sub(b),v=s[j].sub(b);const g=u.ab().sub(v.ab());
  const sg=x=>{const c=x.cmp(ZERO);return c>0?-1:1;}; // derivative of |s-b| in b
  const dg=(sg(u)-sg(v));
  l=l.sub(beta.mul(g));dl=dl.sub(beta.mul(q(dg)).mul(db));b=b.add(l);db=db.add(dl);B.push(b);}
 return [B,b,db];}
function eq(s0,a){const s=s0.slice().sort((x,y)=>x.cmp(y)),beta=ONE.sub(a).div(a);let lo=q(-50),hi=q(50),x=q(1,s.length);
 for(let it=0;it<4000;it++){const [B,b,db]=shoot(s,beta,x);const c=b.cmp(ONE);if(c===0)return {s,B};
  if(c>0)hi=x;else lo=x;let y=x.sub(b.sub(ONE).div(db));if(!(y.cmp(lo)>0&&y.cmp(hi)<0)||it%6===5)y=q(Math.round(lo.add(hi).num()/2*1e9),1000000000);
  if(!(y.cmp(lo)>0&&y.cmp(hi)<0))y=lo.add(hi).div(q(2));x=y;}
 throw 'no root';}
function check(E,a){const {s,B}=E;const n=s.length;for(let j=0;j<n-1;j++){const L=j?B[j].sub(B[j-1]):B[0],R=B[j+1].sub(B[j]);
  const c1=ONE.sub(a).mul(s[j].sub(B[j]).ab()).add(a.mul(L)),c2=ONE.sub(a).mul(s[j+1].sub(B[j]).ab()).add(a.mul(R));if(c1.cmp(c2)!==0)throw 'bad';if(L.cmp(ZERO)<=0)throw 'neg';}}
function load(others,x,a,side){const E=eq(others.concat([x]),a);check(E,a);const {s,B}=E;let k=s.findIndex(v=>v.cmp(x)===0);
 return {u:k?B[k].sub(B[k-1]):B[0],left:k?B[k-1]:ZERO,right:B[k],k};}
// placement of Conjecture 2: s_{2i-1}=s_{2i}=(2i-1)/(2k); odd n=2k-1: s_{k+1} left out
function placement(n){const k=Math.ceil(n/2),s=[];for(let j=1;j<=2*k;j++)if(!(n%2===1&&j===k+1))s.push(q(2*Math.ceil(j/2)-1,2*k));return s;}
function border(others,a,x0,which){ // x with x = its own right (or left) border, by secant steps on a piecewise linear function
 let x=x0,f=t=>{const r=load(others,t,a);return t.sub(which==='right'?r.right:r.left);};let y=x.add(q(1,1000)),fx=f(x),fy=f(y);
 for(let i=0;i<200;i++){if(fy.cmp(ZERO)===0)return y;const z=y.sub(fy.mul(y.sub(x)).div(fy.sub(fx)));x=y;fx=fy;y=z;fy=f(y);}throw 'secant';}
const args=process.argv.slice(2);const n=+(args[0]||11);
for(const [p,r] of [[1,2],[1,100],[1,10],[3,10],[7,10],[9,10],[99,100]]){const a=q(p,r),s=placement(n),E=eq(s,a);check(E,a);
 const L=E.B.map((b,i)=>i?b.sub(E.B[i-1]):b);const k=Math.ceil(n/2);
 const o2=s.filter((_,i)=>i!==1),o10=s.filter((_,i)=>i!==n-2);
 const x2=border(o2,a,q(2,2*k),'right'),x10=border(o10,a,q(2*k-2,2*k),'left');
 const f2=load(o2,x2,a).u.div(L[1]),f10=load(o10,x10,a).u.div(L[n-2]);
 console.log(`n=${n} alpha=${a}: facility 2 -> ${x2} (${x2.num().toFixed(6)}), factor ${f2} = ${f2.num().toFixed(10)}`);
 console.log(`    facility ${n-1} -> ${x10} (${x10.num().toFixed(6)}), factor ${f10} = ${f10.num().toFixed(10)}  larger: ${f10.cmp(f2)>0}`);
 if(args[1]==='grid'&&(p===1||p===9)&&r<=10){let best=[ZERO];const N=20*2*k;for(let i=0;i<n;i++){if(i&&s[i].cmp(s[i-1])===0)continue;const o=s.filter((_,j)=>j!==i);let bi=[ZERO];
   for(let j=0;j<=N;j++){const f=load(o,q(j,N),a).u.div(L[i]);if(f.cmp(bi[0])>0)bi=[f,j];}
   console.log(`    grid check: facility ${i+1}: best factor on the grid of step 1/${N}: ${bi[0].num().toFixed(8)} at ${bi[1]}/${N}`);}}
}
