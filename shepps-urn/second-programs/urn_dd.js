// Shepp's urn with forced stop at fortune 0.  Same recursion as urn2.js but in double-double arithmetic (about 31 digits),
// again carried as certified pairs lo<=true<=up: each step is widened by 2^-96 * (sum of |terms|), far above the dd rounding error (~2^-103 relative).
const fs=require('fs');
const INF=Math.pow(2,-96), SPL=134217729;
const FBC=+(process.env.FBC||12); function Fb(n){return Math.ceil(FBC*Math.sqrt(n))+10;}
function top(n){return Math.ceil(1.25*Math.sqrt(n))+8;}
let RH=0,RL=0;
// RH,RL = ( c + m*A + p*B ) / n  with A,B double-double, c,m,p,n integers (exact doubles)
function step(c,m,p,n,Ah,Al,Bh,Bl){
  // m*A
  let x=m*Ah, t=SPL*m, mh=t-(t-m), ml=m-mh; t=SPL*Ah; let ah=t-(t-Ah), al=Ah-ah;
  let e=((mh*ah-x)+mh*al+ml*ah)+ml*al + m*Al;
  let s=x+e; e=e-(s-x); let h1=s, l1=e;
  // p*B
  x=p*Bh; t=SPL*p; let ph=t-(t-p), pl=p-ph; t=SPL*Bh; let bh=t-(t-Bh), bl=Bh-bh;
  e=((ph*bh-x)+ph*bl+pl*bh)+pl*bl + p*Bl;
  s=x+e; e=e-(s-x); let h2=s, l2=e;
  // h1+h2 (accurate dd add)
  s=h1+h2; let bb=s-h1; e=(h1-(s-bb))+(h2-bb);
  let tt=l1+l2; bb=tt-l1; let f=(l1-(tt-bb))+(l2-bb);
  e+=tt; let s2=s+e; e=e-(s2-s); e+=f; s=s2+e; e=e-(s-s2);
  // + c
  s2=s+c; bb=s2-s; let e2=(s-(s2-bb))+(c-bb); e2+=e; s=s2+e2; e=e2-(s-s2);
  // divide by n
  const q1=s/n; x=q1*n; t=SPL*q1; let qh=t-(t-q1), ql=q1-qh; t=SPL*n; let nh=t-(t-n), nl=n-nh;
  const pe=((qh*nh-x)+qh*nl+ql*nh)+ql*nl;      // q1*n = x+pe exactly
  const r=((s-x)-pe)+e; const q2=r/n;
  RH=q1+q2; RL=q2-(RH-q1);
}
function unrestricted(P){
  const Nmax=2*P+Math.ceil(1.3*Math.sqrt(2*P))+12, M=Math.floor((Nmax+top(Nmax))/2)+3;
  const lh=new Float64Array(M+2), ll=new Float64Array(M+2), uh=new Float64Array(M+2), ul=new Float64Array(M+2);
  const beta=new Int32Array(P+2), betaUp=new Int32Array(P+2), vlo=new Float64Array(P+2), vup=new Float64Array(P+2);
  let mloPrev=0, mhiPrev=0, edgeBad=0;
  for(let n=1;n<=Nmax;n++){
    const mlo=Math.max(mloPrev, Math.max(0,Math.ceil((n-Fb(n))/2)));
    const mhi=Math.min(n, Math.floor((n+top(n))/2));
    for(let m=mhi;m>=mlo;m--){ const p=n-m;
      if(m===0){lh[0]=p;ll[0]=0;uh[0]=p;ul[0]=0;continue;} if(p===0){lh[m]=0;ll[m]=0;uh[m]=0;ul[m]=0;continue;}
      let Alh,All,Auh,Aul,Blh=0,Bll=0,Buh=0,Bul=0;
      if(m-1>=mloPrev){Alh=lh[m-1];All=ll[m-1];Auh=uh[m-1];Aul=ul[m-1];} else {Alh=Math.max(0,p-m+1);All=0;Auh=p;Aul=0;}
      if(m<=mhiPrev){Blh=lh[m];Bll=ll[m];Buh=uh[m];Bul=ul[m];}
      const infl=INF*(Math.abs(p-m)+m*Auh+p*Buh)/n;
      step(p-m,m,p,n,Alh,All,Blh,Bll); let h=RH,l=RL-infl; let s=h+l; l=l-(s-h); h=s;
      if(h>0||(h===0&&l>0)){lh[m]=h;ll[m]=l;} else {lh[m]=0;ll[m]=0;}
      step(p-m,m,p,n,Auh,Aul,Buh,Bul); h=RH;l=RL+infl; s=h+l; l=l-(s-h); h=s;
      if(h>0||(h===0&&l>0)){uh[m]=h;ul[m]=l;} else {uh[m]=0;ul[m]=0;}
    }
    if(mhi<n && uh[mhi]!==0 && mhi-(n-mhi)>=top(n)-1) edgeBad++;
    for(let m=mhi;m>=mlo;m--){ const p=n-m; if(p<1||p>P) continue; if(m<p) break;
      if(uh[m]>0 && betaUp[p]<m){betaUp[p]=m;}
      if(lh[m]>0 && beta[p]<m){beta[p]=m; vlo[p]=lh[m]; vup[p]=uh[m]+2*Math.abs(ul[m]);} }
    mloPrev=mlo; mhiPrev=mhi;
  }
  return {beta,betaUp,vlo,vup,edgeBad};
}
let Rlh=null,Rll,Ruh,Rul;
function restricted(m,p,k){
  const N=m+p, F=k-(m-p), M=m+3;
  if(!Rlh||Rlh.length<M+2){Rlh=new Float64Array(M+2);Rll=new Float64Array(M+2);Ruh=new Float64Array(M+2);Rul=new Float64Array(M+2);}
  else {Rlh.fill(0,0,M+2);Rll.fill(0,0,M+2);Ruh.fill(0,0,M+2);Rul.fill(0,0,M+2);}
  const lh=Rlh,ll=Rll,uh=Ruh,ul=Rul; let mhiPrev=0;
  for(let n=1;n<=N;n++){
    const mlo=Math.max(0,Math.ceil((n-F+1)/2)), mhi=Math.min(n,m,Math.floor((n+top(n))/2));
    for(let mm=mhi;mm>=mlo;mm--){ const pp=n-mm;
      if(pp>p||pp===0){lh[mm]=0;ll[mm]=0;uh[mm]=0;ul[mm]=0;continue;}
      let Alh=0,All=0,Auh=0,Aul=0,Blh=0,Bll=0,Buh=0,Bul=0;
      if(mm>0){Alh=lh[mm-1];All=ll[mm-1];Auh=uh[mm-1];Aul=ul[mm-1];}
      if(mm<=mhiPrev){Blh=lh[mm];Bll=ll[mm];Buh=uh[mm];Bul=ul[mm];}
      const infl=INF*(Math.abs(pp-mm)+mm*Auh+pp*Buh)/n;
      step(pp-mm,mm,pp,n,Alh,All,Blh,Bll); let h=RH,l=RL-infl; let s=h+l; l=l-(s-h); h=s;
      if(h>0||(h===0&&l>0)){lh[mm]=h;ll[mm]=l;} else {lh[mm]=0;ll[mm]=0;}
      step(pp-mm,mm,pp,n,Auh,Aul,Buh,Bul); h=RH;l=RL+infl; s=h+l; l=l-(s-h); h=s;
      if(h>0||(h===0&&l>0)){uh[mm]=h;ul[mm]=l;} else {uh[mm]=0;ul[mm]=0;}
    }
    if(mlo>0){lh[mlo-1]=0;ll[mlo-1]=0;uh[mlo-1]=0;ul[mlo-1]=0;}
    mhiPrev=mhi;
  }
  return [lh[m],uh[m]+2*Math.abs(ul[m])];
}
module.exports={unrestricted,restricted};
if(require.main===module){
  // usage: node urn_dd.js P pmin extra,list out.csv [all]   -> k for running minima of V(beta(p),p) with p>=pmin, plus the extra p; 'all' = every p in [pmin,P]
  const P=+process.argv[2], pmin=+process.argv[3]||2, extra=(process.argv[4]||'').split(',').filter(x=>x&&x!=='-').map(Number), all=process.argv[6]==='all';
  const t0=Date.now(); const A=unrestricted(P); console.error('unrestricted',(Date.now()-t0)/1000,'s edgeBad',A.edgeBad);
  let unc=0; for(let p=2;p<=P;p++) if(A.betaUp[p]!==A.beta[p]) unc++;
  console.error('p<=P with beta not certified:',unc);
  let cand=[], vmin=1; for(let p=2;p<=P;p++){ if(all&&p>=pmin){cand.push(p);continue;} if(A.vlo[p]<vmin){vmin=A.vlo[p]; if(p>=pmin)cand.push(p);} }
  for(const e of extra) if(!cand.includes(e)&&e<=P) cand.push(e); cand.sort((a,b)=>a-b);
  let out='p,m=beta(p),betaCertified,Vlo,Vup,k,k/sqrt(2p),b,G(k)lo,G(k)up,G(k-1)up,unresolved\n';
  const al=0.8399236756923727;
  for(const p of cand){ const m=A.beta[p]; let unres=0;
    const pos=(k)=>{const [l,u]=restricted(m,p,k); if(l>0)return 1; if(u===0)return 0; unres++; return u>1e-25?1:0;};
    const L=Math.log(1/A.vlo[p])+1; let b=1; for(let i=0;i<60;i++) b=Math.sqrt(Math.max(0.3,(L-2*al*b+2*Math.log(b))/2));
    let g=Math.max(1,Math.min(m,Math.round((m-p)+b*Math.sqrt(m+p)))), lo,hi;
    if(pos(g)){hi=g;let st=1;lo=g-1;while(lo>=1&&pos(lo)){hi=lo;lo-=st;st*=2;} if(lo<0)lo=0;} else {lo=g;let st=1;hi=g+1;while(!pos(hi)){lo=hi;hi+=st;st*=2;if(hi>m+1){hi=m+1;break;}}}
    while(hi-lo>1){const mid=(lo+hi)>>1; if(pos(mid))hi=mid;else lo=mid;}
    const k=hi,[gl,gu]=restricted(m,p,k),[hl,hu]=restricted(m,p,k-1);
    const line=[p,m,A.betaUp[p]===m?1:0,A.vlo[p].toExponential(8),A.vup[p].toExponential(8),k,(k/Math.sqrt(2*p)).toFixed(4),((k-(m-p))/Math.sqrt(m+p)).toFixed(4),gl.toExponential(3),gu.toExponential(3),hu.toExponential(3),unres].join(',');
    out+=line+'\n'; if(!all)console.error(line,(Date.now()-t0)/1000);
  }
  fs.writeFileSync(process.argv[5]||('dd_'+P+'.csv'),out); console.error('time',(Date.now()-t0)/1000);
}
