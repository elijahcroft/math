// envelope DP: phi_{ij}(m) concave piecewise linear on [-l_i , r_j]; represent as list of lines [slope,intercept] of lower envelope on interval
function env(lines,lo,hi){ // lower envelope of lines on [lo,hi]
  lines.sort((a,b)=>b[0]-a[0]||a[1]-b[1]);const st=[],xs=[];
  for(const L of lines){ if(st.length&&Math.abs(st[st.length-1][0]-L[0])<1e-13*(1+Math.abs(L[0]))){if(L[1]>=st[st.length-1][1])continue;st.pop();xs.pop();}
    let x=lo;while(st.length){const t=st[st.length-1];x=(L[1]-t[1])/(t[0]-L[0]);if(x<=(st.length>1?xs[st.length-1]:lo)){st.pop();xs.pop();}else break;}
    if(!st.length){st.push(L);xs.push(lo);}else if(x<hi-1e-12*(hi-lo)){st.push(L);xs.push(x);}}
  return st;}
function run(l,pl,r,pr){const a=l.length,b=r.length;const W=[];for(let i=a;i>=0;i--){W[i]=[];for(let j=b;j>=0;j--)W[i][j]=(i<a?pl.slice(i).reduce((x,y)=>x+y,0):0)+(j<b?pr.slice(j).reduce((x,y)=>x+y,0):0);}
  const ph=[];let mx=0,cross=0;for(let i=a;i>=0;i--){ph[i]=[];for(let j=b;j>=0;j--){if(i===a&&j===b){ph[i][j]=[[0,0]];continue;}
    const lo=i?-l[i-1]:0,hi=j?r[j-1]:0;const Ls=[];
    if(j<b){const p=pr[j],q=1-p,c=p*(1+W[i][j+1]);for(const [s,t] of ph[i][j+1])Ls.push([s*q-c,t+s*p*r[j]+c*r[j]]);}
    if(i<a){const p=pl[i],q=1-p,c=p*(1+W[i+1][j]);for(const [s,t] of ph[i+1][j])Ls.push([s*q+c,t-s*p*l[i]+c*l[i]]);}
    ph[i][j]=env(Ls,lo,hi===lo?lo+1e-9:hi);mx=Math.max(mx,ph[i][j].length);}}
  return [ph[0][0][0][1],mx,ph];}
module.exports={run,env};
if(require.main===module){const R=Math.random;
for(const nn of [4,8,12,16,24,32,48]){let mx=0,av=0,N=nn>30?30:200;for(let t=0;t<N;t++){const mode=t%4;const f=()=>{let s=0;const y=[],p=[];for(let i=0;i<nn;i++){s=mode===0?s+R():mode===1?s+Math.exp(4*(R()-.5)):mode===2?s*1.0+Math.exp(i*0.3*R()):s+1;y.push(s);p.push(mode===3?0.3:mode===2?R():R()*(t%3===0?1:4/nn));}return [y,p];};
  const [l,pl]=f(),[r,pr]=f();const o=run(l,pl,r,pr);mx=Math.max(mx,o[1]);av+=o[1]/N;}console.log('n per side',nn,'max pieces',mx,'avg',av.toFixed(2));}}
