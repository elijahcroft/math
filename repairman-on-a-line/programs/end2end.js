// End to end, exact integers, independent of every formula in the proof: all orders, all activity patterns.
// p=a/D. cost*D^n is an integer below 2^53 here. Claim: an order of minimum cost has no improper pair.
const n=+process.argv[2],T=+process.argv[3];let s=+process.argv[4]||1;const rnd=()=>{s=(s+0x6D2B79F5)|0;let t=Math.imul(s^(s>>>15),1|s);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;};
const perms=[];(function g(o,u){if(o.length===n){perms.push(o.slice());return;}for(let i=0;i<n;i++)if(!u[i]){u[i]=1;o.push(i);g(o,u);o.pop();u[i]=0;}})([],[]);
let inst=0,tours=0,skipT=0,ties=0,splitT=0,minrel=Infinity;const t0=Date.now();const D=10;
while(Date.now()-t0<T*1000){const y=[],a=[];const sc=[2,4,9,30][Math.floor(rnd()*4)];
  for(let i=0;i<n;i++){y.push((rnd()<.5?-1:1)*(rnd()<.05?0:1+Math.floor(rnd()*sc)));a.push(rnd()<.4?[1,9,10,5][Math.floor(rnd()*4)]:1+Math.floor(rnd()*10));}
  const w=[];for(let m=0;m<1<<n;m++){let q=1;for(let i=0;i<n;i++)q*=(m>>i&1)?a[i]:D-a[i];w.push(q);}
  let best=Infinity,bg=0;const res=[];
  for(const o of perms){let c=0;for(let m=1;m<1<<n;m++){if(!w[m])continue;let t=0,x=0,z=0;for(let k=0;k<n;k++){const i=o[k];if(m>>i&1){t+=Math.abs(y[i]-x);x=y[i];z+=t;}}c+=w[m]*z;}
    if(!Number.isSafeInteger(c))throw 'overflow';
    let sk=0;for(let k=0;k<n&&sk<2;k++)for(let i=0;i<k;i++){const u=y[o[i]],v=y[o[k]];if((0<=v&&v<u)||(u<v&&v<=0)){sk=2;break;}if(u===v&&v!==0)for(let t=i+1;t<k;t++)if(y[o[t]]!==v)sk=Math.max(sk,1);}
    res.push([c,sk]);if(c<best)best=c;}
  for(const [c,sk] of res){tours++;if(sk===2)skipT++;if(sk===1)splitT++;if(c===best){if(sk){console.log('COUNTEREXAMPLE',y,a);process.exit(1);}bg++;}}
  if(bg>1)ties++;inst++;}
console.log('n',n,'instances',inst,'orders',tours,'with a skip',skipT,'only split points',splitT,'- none optimal; instances with several optimal orders',ties);
