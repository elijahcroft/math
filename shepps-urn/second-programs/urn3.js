// Targeted runs for large p: running minima of V(beta(p),p) and a few round values of p.
const {unrestricted,restricted}=require('./urn2.js'); const fs=require('fs');
const P=+process.argv[2], pmin=+process.argv[3]||5000, extra=(process.argv[4]||'').split(',').filter(x=>x).map(Number);
const t0=Date.now(); const A=unrestricted(P); console.error('unrestricted',(Date.now()-t0)/1000,'edgeBad',A.edgeBad);
let unc=0; for(let p=2;p<=P;p++) if(A.betaUp[p]!==A.beta[p]) unc++;
console.error('p with beta not certified:',unc);
// distribution of V*sqrt(N) and running minima
let cand=[], vmin=1; for(let p=2;p<=P;p++){ if(A.vlo[p]<vmin){vmin=A.vlo[p]; if(p>=pmin)cand.push(p);} }
for(const e of extra) if(!cand.includes(e)) cand.push(e); cand.sort((a,b)=>a-b);
console.error('candidates',cand.join(' '));
let out='p,m=beta(p),betaCertified,Vlo,Vup,k,k/sqrt(2p),b,G(k)lo,G(k)up,G(k-1)up,unresolved\n';
for(const p of cand){ const m=A.beta[p]; let unres=0;
  const pos=(k)=>{const [l,u]=restricted(m,p,k); if(l>0)return 1; if(u===0)return 0; unres++; return u>1e-11?1:0;};
  // guess from the empirical law 2b^2+2*al*b-2ln b = ln(1/V)+1
  const al=0.8399236756923727, L=Math.log(1/A.vlo[p])+1; let b=1; for(let i=0;i<60;i++) b=Math.sqrt(Math.max(0.3,(L-2*al*b+2*Math.log(b))/2));
  let g=Math.round((m-p)+b*Math.sqrt(m+p)), lo,hi;
  if(pos(g)){hi=g;let st=1;lo=g-1;while(pos(lo)){hi=lo;lo-=st;st*=2;}} else {lo=g;let st=1;hi=g+1;while(!pos(hi)){lo=hi;hi+=st;st*=2;}}
  while(hi-lo>1){const mid=(lo+hi)>>1; if(pos(mid))hi=mid;else lo=mid;}
  const k=hi,[gl,gu]=restricted(m,p,k),[hl,hu]=restricted(m,p,k-1);
  const line=[p,m,A.betaUp[p]===m?1:0,A.vlo[p].toExponential(6),A.vup[p].toExponential(6),k,(k/Math.sqrt(2*p)).toFixed(4),((k-(m-p))/Math.sqrt(m+p)).toFixed(4),gl.toExponential(3),gu.toExponential(3),hu.toExponential(3),unres].join(',');
  out+=line+'\n'; console.error(line,(Date.now()-t0)/1000);
}
fs.writeFileSync(process.argv[5]||('target_'+P+'.csv'),out);
