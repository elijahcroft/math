// second program: uniform N on 1..n, best-or-worst, accept first object vs best cutoff r>=1. integers via BigInt fractions, brute force by simulating all permutations n<=7
const g=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};const add=([a,b],[c,d])=>{const n=a*d+b*c,m=b*d,h=g(n<0n?-n:n,m)||1n;return[n/h,m/h]};
function perms(k){const r=[];const go=(p,u)=>{if(p.length==k){r.push(p);return}for(let i=0;i<k;i++)if(!u[i]){u[i]=1;go([...p,i],u);u[i]=0}};go([],[]);return r}
const fact=k=>k<2?1n:BigInt(k)*fact(k-1);
const all=[];for(let k=1;k<=7;k++)all[k]=perms(k);
for(let n=2;n<=7;n++){const out=[];for(let cut=0;cut<n;cut++){let s=[0n,1n];for(let k=1;k<=n;k++){let w=0;for(const p of all[k]){let mx=-1,mn=99;for(let t=0;t<k;t++){mx=Math.max(mx,p[t]);mn=Math.min(mn,p[t]);if(t>=cut&&(p[t]==mx||p[t]==mn)){if(p[t]==0||p[t]==k-1)w++;break}}}s=add(s,[BigInt(w),fact(k)*BigInt(n)])}out.push(s.join('/'))}console.log(n,out.join('  '))}
let first=[];for(let n=2;n<=40;n++){let c0=[1n,BigInt(n)];for(let k=2;k<=n;k++)c0=add(c0,[2n,BigInt(k*n)]);let better=true;for(let r=1;r<n;r++){let s=[0n,1n];for(let k=r+1;k<=n;k++)s=add(s,[BigInt(2*r*(k-r)),BigInt(k*(k-1)*n)]);if(s[0]*c0[1]>=c0[0]*s[1])better=false}if(better)first.push(n)}console.log('taking the first object strictly best among cutoffs for n=',first.join(','));
