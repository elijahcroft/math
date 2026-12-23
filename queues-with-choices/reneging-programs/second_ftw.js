// second program, linear payoff R0-E(W): Gauss-Seidel on the tagged customer's expected time; N-case against R-case written from the model, no family r
let sd=99;const rnd=()=>{sd=(sd*1103515245+12345)%2147483648;return sd/2147483648;};
function W(m,lam,q,p,ren){const w=Array.from({length:m+2},()=>Array(m+2).fill(1));for(let it=0;it<400000;it++){let d=0;for(let j=m+1;j>=1;j--)for(let i=1;i<=j;i++){let up=j<m?lam:j===m?lam*p:0,s=1;if(up)s+=up*w[i][j+1];
   if(i===1)s+=(1-q)*w[j][j];else{let go=q+(ren&&j===m+1?(1-q)*(1-p):0);s+=go*w[i-1][j-1]+(1-go)*w[i-1][j];}
   const v=s/(1+up);d=Math.max(d,Math.abs(v-w[i][j])/v);w[i][j]=v;}if(d<1e-14)break;}return w;}
function law(m,lam,q,p,ren){const x=[1];for(let k=1;k<=m+1;k++)x.push(x[k-1]*(k<=m?lam/q:lam*p/(q+(ren?(1-q)*(1-p):0))));const s=x.reduce((a,b)=>a+b);return x.map(y=>y/s);}
const V=(m,lam,q,p,ren,R)=>{const w=W(m,lam,q,p,ren),x=law(m,lam,q,p,ren);let s=0;for(let k=1;k<=m;k++)s+=x[k-1]*(R-w[k][k]);return s;};
let n=0,bad=0,mn=9,beyond=0;for(let t=0;t<400;t++){const m=1+Math.floor(rnd()*6),lam=10**(2.4*rnd()-1.2),q=.08+.9*rnd(),p=.02+.96*rnd();const R=W(m,lam,q,p,false)[m+1][m+1];
 const f=x=>W(m,lam,q,x,true)[m+1][m+1]-R;if(f(1)<0){beyond++;continue;}let lo=0,hi=1;for(let k=0;k<45;k++){const c=(lo+hi)/2;if(f(c)<0)lo=c;else hi=c;}
 const a=V(m,lam,q,p,false,R),b=V(m,lam,q,(lo+hi)/2,true,R);n++;if(!(a>b))bad++;mn=Math.min(mn,(a-b)/a);}
console.log('linear payoff:',n,'games, V not larger without reneging:',bad,', smallest relative gap',mn.toExponential(2),', threshold with reneging beyond m+1:',beyond);
