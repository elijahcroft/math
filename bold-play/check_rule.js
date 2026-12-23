// Own test of the one-number rule: bold play is optimal iff q*W(1/r) >= w, W(1/r) = w^-k V(p^k/r), p^k < r.   (floating point, written from the rules of the game)
// Game: money f<1, goal 1, stake s<=f: chance w -> (f+r s)/(1+a), else (f-s)/(1+a).  Bold: stake min(f,(1+a-f)/r).
function V(g,P){ // chance to reach the goal with bold play; g nudged up a little, so V is never too small at a jump
  g*=1+1e-12; let m=1,s=0; for(let i=0;i<400&&m>1e-15;i++){ if(g>=1)return s+m; if(g<=0)return s;
    if(g<P.p){m*=P.w;g/=P.p;} else {s+=m*P.w;m*=1-P.w;g=(g/P.p-1)/P.r;} } return s; }
function rule(P){let k=0,x=1/P.r; while(x>=1){x*=P.p;k++;} return (1-P.w)*V(x,P)*Math.pow(P.w,-k)-P.w;}
function words(P,n){ // fortunes needed for the outcomes of short bold plans, with their chances, straight from bold play run backwards
  let S=[[0,0],[1,1]]; const seen=new Set();
  for(let d=0;d<n;d++){ const T=[]; for(const [c,u] of S){ T.push([P.p*c,P.w*u]); const c2=P.p*(1+P.r*c); if(c2<1)T.push([c2,P.w+(1-P.w)*u]); }
    S=S.concat(T).filter(x=>{const k=x[0].toPrecision(11);if(seen.has(k)&&d<n)return false;seen.add(k);return true;}); if(S.length>260)break; }
  return S; }
function worst(P){ // best gain from one changed stake, then bold play
  const S=words(P,9).map(x=>x[0]); let b=-1; for(const t1 of S)for(const t2 of S)if(t2<=t1){const f=P.p*(t1+P.r*t2); if(f>=1)continue;
      const d=P.w*V(t1/(1+1e-12),P)+(1-P.w)*V(t2/(1+1e-12),P)-V(f*(1+1e-12),P); if(d>b)b=d;} 
  return b; }
let seed=+process.argv[2]||7; const R=()=>{seed=(seed*1103515245+12345)%2147483648;return seed/2147483648;};
const T={yes_ok:0,yes_bad:0,no_found:0,no_missed:0}; let near=0; const bad=[];
const t0=Date.now(); while(Date.now()-t0<(+process.argv[3]||60)*1000){
  const r=0.3+2.7*R()*R()+ (R()<.3?0:0.3*R()), fair=R()<.3, w=fair?1/(1+r):(1/(1+r))*(1-0.35*R()*R()), a=r*Math.pow(R(),R()<.5?1:3);
  if(a<1e-4||a>=r)continue; const P={r,w,a,p:(1+a)/(1+r)}; const z=rule(P); if(Math.abs(z)<1e-7)continue; if(Math.abs(z)<1e-2)near++;
  // explicit plan of the proof for the "not optimal" side
  if(z<0){ let k=1; while(P.p*(1+Math.pow(P.p,k))>=1)k++; let m=1; while(P.p*(1+r*Math.pow(P.p,m)*(1+Math.pow(P.p,k)))>=1)m++;
    if(k+m>60)continue; const t1=P.p*(1+r*Math.pow(P.p,m)),t2=Math.pow(P.p,m+k+1),f=P.p*(t1+r*t2),q=1-w;
    const D=w*(w+q*Math.pow(w,m))+q*Math.pow(w,m+k+1)-V(f,P), pred=-q*Math.pow(w,m+k)*z;
    if(Math.abs(D-pred)<1e-9+1e-6*Math.abs(pred))T.no_found++; else {T.no_missed++;bad.push(['no',r,w,a,D,pred]);} }
  else { const g=worst(P); if(g>1e-9){T.yes_bad++;bad.push(['yes',r,w,a,z,g]);} else T.yes_ok++; } }
console.log(T,'near the boundary:',near); bad.slice(0,6).forEach(x=>console.log(x.join(' ')));
// negative control: does the search with one changed stake find a violation where the rule says "not optimal"?
{ let c=0,f=0; for(let i=0;i<300;i++){ const r=0.65+1.8*R(), w=(1/(1+r))*(1-0.1*R()), a=r*R(); if(a<0.01)continue; const P={r,w,a,p:(1+a)/(1+r)}; if(rule(P)>-1e-3)continue; c++; if(worst(P)>1e-9)f++; } console.log('control: sets',c,'violation found in',f); }
