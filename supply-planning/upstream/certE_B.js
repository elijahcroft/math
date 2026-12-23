// Second program for the continuous-time finite-horizon example. BigInt. Written separately: values in units 1/(5*2^80), order-6 Taylor, own step rule,
// and the comparison curve is checked through a lower and an upper error budget kept in the same way: err' <= sup-norm defect (flow is non-expansive).
const M=+process.argv[2]||18,LAM=150,SL=[3,4,4],BIG=1000,Tnum=65,Tden=32; const B=80n,ONE=1n<<B,CE=46n*ONE;
const w=M+1,ix=(x,y)=>x*w+y;const cells=[];for(let x=0;x<=M;x++)for(let y=0;x+y<=M;y++)cells.push([x,y,ix(x,y)]);
const cost=n=>{let s=0;for(let k=1;k<=n;k++)s+=k<=3?SL[k-1]:BIG;return BigInt(5*s)*ONE;};
const abs=a=>a<0n?-a:a;const P=6;
function gen(F,acc,x,y,i){let r=BigInt(-(x+y+(acc[i]?LAM:0)))*F[i];if(x)r+=BigInt(x)*F[ix(x-1,y+1)];if(y)r+=BigInt(y)*F[ix(x,y-1)];if(acc[i])r+=150n*F[ix(x+1,y)];return r;}
let V=new Array(w*w).fill(0n);let done=0n;const END=(BigInt(Tnum)<<50n)/BigInt(Tden);let e=0n,steps=0,lg=9;const target=ONE/50000000n; // allowed error per step 2e-8 (in 1/5 units)
while(done<END){const acc=new Array(w*w).fill(false);for(const [x,y,i] of cells)if(x+y<M&&V[ix(x+1,y)]-V[i]<CE)acc[i]=true;
 for(;;){while((1n<<BigInt(50-lg))>END-done)lg++;const C=[V];for(let k=1;k<=P;k++){const F=C[k-1],G=new Array(w*w).fill(0n);for(const [x,y,i] of cells){let r=gen(F,acc,x,y,i);if(k===1)r+=cost(x+y)+(acc[i]?0n:150n*CE);G[i]=r/(BigInt(k)<<BigInt(lg));}C.push(G);}
  let tail=0n;for(const [x,y,i] of cells){const r=abs(gen(C[P],acc,x,y,i));if(r>tail)tail=r;}
  let bad=0n;for(const [x,y,i] of cells){if(x+y>=M)continue;const j=ix(x+1,y);let lo=V[j]-V[i]-CE,hi=lo;const d=C[1][j]-C[1][i];if(d<0n)lo+=d;else hi+=d;let s=0n;for(let k=2;k<=P;k++)s+=abs(C[k][j]-C[k][i]);lo-=s;hi+=s;const b=acc[i]?hi:-lo;if(b>bad)bad=b;}
  const stepErr=((tail/BigInt(P+1)+150n*bad)>>BigInt(lg))+BigInt(2*P*P);
  if(stepErr<=target||lg>=48){const U=new Array(w*w).fill(0n);for(const [,,i] of cells)for(const G of C)U[i]+=G[i];V=U;e+=stepErr;steps++;done+=1n<<BigInt(50-lg);if(lg>7&&done%(1n<<BigInt(51-lg))===0n)lg--;break;}
  lg++;}}
const f=z=>Number(z*(10n**18n)/ONE)/5e18;const at=(x,y)=>V[ix(x,y)];
const D=at(1,2)-at(0,2)-at(1,1)+at(0,1);console.log('M',M,'steps',steps,'error bound',f(e),'D12V(0,1)=',f(D),'negative for certain:',D+4n*e<0n,'D22V(0,1)=',f(at(0,3)-2n*at(0,2)+at(0,1)));
