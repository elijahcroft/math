// exhaustive: best skip-free order vs best order with a skip. float search. usage: node s1.js n seconds mode seed
const n=+process.argv[2],T=(+process.argv[3]||20)*1000,mode=process.argv[4]||'rand';let sd=+process.argv[5]||1;
function R(){sd=(sd+0x6D2B79F5)|0;let t=Math.imul(sd^(sd>>>15),1|sd);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;}
let y,p,q,used,bestNS,bestS,ordS,ordNS,cur;
function dfs(d,cost,rem,skip){
  if(skip){if(cost>=bestS)return;}else{if(cost>=bestS&&cost>=bestNS)return;}
  if(d==n){if(skip){bestS=cost;ordS=cur.slice();}else if(cost<bestNS){bestNS=cost;ordNS=cur.slice();}return;}
  for(let v=1;v<=n;v++){if(used[v])continue;
    let tr=0;for(let k=0;k<=n;k++)if(q[k]>0)tr+=q[k]*Math.abs(y[v]-y[k]);
    let sk=skip; if(!sk)for(let w=1;w<=n;w++)if(!used[w]&&w!=v&&y[w]*y[v]>0&&Math.abs(y[w])<Math.abs(y[v])){sk=true;break;}
    const c=cost+p[v]*(1+rem-p[v])*tr; const sv=q.slice(); for(let k=0;k<=n;k++)q[k]*=1-p[v]; q[v]=p[v]; used[v]=1;cur[d]=v;
    dfs(d+1,c,rem-p[v],sk); used[v]=0; for(let k=0;k<=n;k++)q[k]=sv[k];}
}
function solve(Y,P){y=[0].concat(Y);p=[0].concat(P);q=new Array(n+1).fill(0);q[0]=1;used=new Array(n+1).fill(0);cur=[];bestNS=1e99;bestS=1e99;
  // first pass skip-free only (prune skip branches)
  const save=bestS; bestS=-1; dfs0(0,0,P.reduce((a,b)=>a+b,0)); bestS=1e99; dfs(0,0,P.reduce((a,b)=>a+b,0),false); return [bestNS,bestS];}
function dfs0(d,cost,rem){ if(cost>=bestNS)return; if(d==n){bestNS=cost;ordNS=cur.slice();return;}
  for(let v=1;v<=n;v++){if(used[v])continue; let sk=false;for(let w=1;w<=n;w++)if(!used[w]&&w!=v&&y[w]*y[v]>0&&Math.abs(y[w])<Math.abs(y[v])){sk=true;break;} if(sk)continue;
    let tr=0;for(let k=0;k<=n;k++)if(q[k]>0)tr+=q[k]*Math.abs(y[v]-y[k]);
    const c=cost+p[v]*(1+rem-p[v])*tr; const sv=q.slice(); for(let k=0;k<=n;k++)q[k]*=1-p[v]; q[v]=p[v]; used[v]=1;cur[d]=v; dfs0(d+1,c,rem-p[v]); used[v]=0; for(let k=0;k<=n;k++)q[k]=sv[k];}}
function rp(){const u=R();return u<.2?1:u<.4?Math.exp(-6*R()):u<.6?1-Math.exp(-5*R()-.5):R();}
function ry(){const u=R(),s=R()<.5?-1:1;return s*(u<.3?Math.exp(8*R()-4):u<.6?1+Math.floor(R()*4):R()*3);}
function gen(){const Y=[],P=[];const pu=mode=='unif'?(R()<.5?R():Math.exp(-5*R())):0;for(let i=0;i<n;i++){Y.push(ry());P.push(mode=='unif'?pu:rp());} if(R()<.3){const i=Math.floor(R()*n),j=Math.floor(R()*n);Y[i]=Y[j];} return {Y,P};}
function val(s){const [a,b]=solve(s.Y,s.P);return b>1e98?-9:(a-b)/a;}
const t0=Date.now();let best=-9,rec,cnt=0,ties=0;
while(Date.now()-t0<T){let s=gen(),g=val(s);cnt++;
  if(mode=='climb'){let h=.6;for(let k=0;k<150&&Date.now()-t0<T;k++){const t={Y:s.Y.slice(),P:s.P.slice()},i=Math.floor(R()*n);
    if(R()<.5)t.Y[i]*=Math.exp(h*(R()-.5));else t.P[i]=Math.min(1,Math.max(1e-4,R()<.5?t.P[i]*Math.exp(h*(R()-.5)):1-(1-t.P[i])*Math.exp(h*(R()-.5))));
    const e=val(t);cnt++;if(e>g){g=e;s=t;} if(k%50==49)h*=.5;}}
  if(g>best){best=g;solve(s.Y,s.P);rec=JSON.stringify({Y:s.Y,P:s.P,ordNS,ordS,bestNS,bestS});}
  if(g>1e-10){console.log('COUNTER?',g,JSON.stringify(s));}}
console.log('n',n,mode,'evals',cnt,'best (NS-S)/NS',best,rec);
