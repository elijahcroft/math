// Shepp's urn with forced stop at fortune 0: certified computation with outward-rounded float bounds.
// State (m',p') = balls left; n=m'+p'; d=m'-p'.  Unrestricted value V(m',p'); restricted gain G(m,p,k).
// Every quantity is carried as a pair lo<=true<=up; each floating step is widened by 8u*(sum of |terms|).
const fs=require('fs');
const U=1.2e-16*8;
const FBC=+(process.env.FBC||12); function Fb(n){return Math.ceil(FBC*Math.sqrt(n))+10;}     // lower cut of the unrestricted band (d>=-Fb)
function top(n){return Math.ceil(1.25*Math.sqrt(n))+8;}    // upper cut (d<=top); checked: value 0 at the cut
// ---------- Part A: unrestricted band, all rows n<=Nmax ----------
function unrestricted(P){
  const Nmax=2*P+Math.ceil(1.3*Math.sqrt(2*P))+12, M=Math.floor((Nmax+top(Nmax))/2)+3;
  const lo=new Float64Array(M+2), up=new Float64Array(M+2);
  const beta=new Int32Array(P+2), betaUp=new Int32Array(P+2), vlo=new Float64Array(P+2), vup=new Float64Array(P+2);
  let mloPrev=0, mhiPrev=0, edgeBad=0; lo[0]=0; up[0]=0; // row 0: V(0,0)=0
  for(let n=1;n<=Nmax;n++){
    let mlo=Math.max(mloPrev, Math.max(0,Math.ceil((n-Fb(n))/2)));
    let mhi=Math.min(n, Math.floor((n+top(n))/2));
    for(let m=mhi;m>=mlo;m--){ const p=n-m;
      // previous-row values: A=V(m-1,p) (weight m/n), B=V(m,p-1) (weight p/n)
      let Alo=0,Aup=0,Blo=0,Bup=0;
      if(m>0){ if(m-1>=mloPrev){Alo=lo[m-1];Aup=up[m-1];} else {Alo=Math.max(0,p-m+1);Aup=p;} }
      if(p>0){ if(m<=mhiPrev){Blo=lo[m];Bup=up[m];} else {Blo=0;Bup=0;} }   // above the cut: 0 (checked below)
      const t1=(p-m)/n, w1=m/n, w2=p/n;
      const sUp=Math.abs(t1)+w1*Aup+w2*Bup;
      let vl=t1+w1*Alo+w2*Blo-U*sUp, vu=t1+w1*Aup+w2*Bup+U*sUp;
      if(m===0){vl=p;vu=p;} if(p===0){vl=0;vu=0;}
      lo[m]=vl>0?vl:0; up[m]=vu>0?vu:0;
    }
    if(mhi<n && up[mhi]!==0 && mhi-(n-mhi)>=top(n)-1) edgeBad++;
    for(let m=mhi;m>=mlo;m--){ const p=n-m; if(p<1||p>P) continue; if(m<p) break;
      if(up[m]>0 && betaUp[p]<m){betaUp[p]=m;}
      if(lo[m]>0 && beta[p]<m){beta[p]=m; vlo[p]=lo[m]; vup[p]=up[m];} }
    mloPrev=mlo; mhiPrev=mhi;
  }
  return {beta,betaUp,vlo,vup,edgeBad};
}
// ---------- Part B: restricted gain G(m,p,k), bounds ----------
let RL=null,RU=null;
function restricted(m,p,k){
  const N=m+p, F=k-(m-p);            // fortune at state (m',p') is F+(m'-p'); floor when m'-p'<=-F
  const M=m+3; if(!RL||RL.length<M+2){RL=new Float64Array(M+2);RU=new Float64Array(M+2);} else {RL.fill(0,0,M+2);RU.fill(0,0,M+2);}
  const lo=RL, up=RU; let mhiPrev=0;
  // row 0: state (0,0): gain 0
  for(let n=1;n<=N;n++){
    const mlo=Math.max(0,Math.ceil((n-F+1)/2)), mhi=Math.min(n,m,Math.floor((n+top(n))/2));
    for(let mm=mhi;mm>=mlo;mm--){ const pp=n-mm; if(pp>p){ lo[mm]=0;up[mm]=0; continue; }   // not reachable from (m,p)
      let Alo=0,Aup=0,Blo=0,Bup=0;
      if(mm>0){Alo=lo[mm-1];Aup=up[mm-1];}
      if(pp>0 && mm<=mhiPrev){Blo=lo[mm];Bup=up[mm];}
      const t1=(pp-mm)/n, w1=mm/n, w2=pp/n;
      const sUp=Math.abs(t1)+w1*Aup+w2*Bup;
      let vl=t1+w1*Alo+w2*Blo-U*sUp, vu=t1+w1*Aup+w2*Bup+U*sUp;
      if(pp===0){vl=0;vu=0;}
      lo[mm]=vl>0?vl:0; up[mm]=vu>0?vu:0;
    }
    if(mlo>0){lo[mlo-1]=0;up[mlo-1]=0;}
    mhiPrev=mhi;
  }
  return [lo[m],up[m]];
}
module.exports={unrestricted,restricted,top,Fb};
if(require.main===module){
  const P1=+process.argv[2], P2=+process.argv[3], out=process.argv[4]||null, listArg=process.argv[5];
  const t0=Date.now(); const A=unrestricted(P2);
  console.error('unrestricted done',(Date.now()-t0)/1000,'s  edgeBad',A.edgeBad);
  let ps=[]; if(listArg) ps=listArg.split(',').map(Number); else for(let p=P1;p<=P2;p++)ps.push(p);
  let lines=[]; let kPrevRatio=3;
  for(const p of ps){ const m=A.beta[p]; const okBeta=(A.betaUp[p]===m);
    // smallest k with G>0: search
    let unresolved=0;
    const pos=(k)=>{const [l,u]=restricted(m,p,k); if(l>0)return 1; if(u===0)return 0; unresolved++; return (u>1e-11)?1:0;};
    let g=Math.max(1,Math.min(m,Math.round(kPrevRatio*Math.sqrt(2*p)))), lo,hi;
    if(pos(g)){hi=g; let step=1; lo=g-1; while(lo>=1&&pos(lo)){hi=lo;lo=lo-step;step*=2;} if(lo<0)lo=0;}
    else {lo=g; let step=1; hi=g+1; while(!pos(hi)){lo=hi;hi=hi+step;step*=2; if(hi>m+1){hi=m+1;break;}}}
    while(hi-lo>1){const mid=(lo+hi)>>1; if(pos(mid))hi=mid; else lo=mid;}
    const k=hi; kPrevRatio=k/Math.sqrt(2*p);
    const [gl,gu]=restricted(m,p,k);
    lines.push([p,m,okBeta?1:0,A.vlo[p].toExponential(6),A.vup[p].toExponential(6),k,(k/Math.sqrt(2*p)).toFixed(4),gl.toExponential(3),gu.toExponential(3),unresolved].join(','));
  }
  const txt='p,m=beta(p),betaCertified,Vlo,Vup,k,k/sqrt(2p),G(k)lo,G(k)up,unresolvedCalls\n'+lines.join('\n')+'\n';
  if(out)fs.writeFileSync(out,txt); else process.stdout.write(txt);
  console.error('time',(Date.now()-t0)/1000);
}
