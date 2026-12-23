// Exact BigInt check, stationary uniform demand and uniform capacity, ACI horizon n=2 (capacities of the next two periods known), discount 99/100, K periods left.
function run(dl,dh,cl,ch,h,b,K,q1,q2,lo,hi){const nd=BigInt(dh-dl+1),nc=BigInt(ch-cl+1),m=new Map();
 // S(k) = common denominator of J with k periods left
 const S=[0n,nd];for(let k=2;k<=K;k++)S[k]=S[k-1]*nd*100n*(k>=4?nc:1n); // a new capacity q_{t+3} is revealed at t+1 only if it exists
 function J(k,y,c1,c2){const key=k+"|"+y+"|"+(k>1?c1:0)+"|"+(k>2?c2:0);const g=m.get(key);if(g!==undefined)return g;let v=0n;const f=S[k]/nd;
  for(let d=dl;d<=dh;d++){const x=y-d;v+=BigInt(x>=0?h*x:-b*x)*f;
   if(k>1){const lst=k>=4?Array.from({length:ch-cl+1},(_,i)=>cl+i):[0];for(const c3 of lst){let best=null;for(let z=0;z<=c1;z++){const w=J(k-1,x+z,c2,c3);if(best===null||w<best)best=w}v+=99n*best}}}
  m.set(key,v);return v}
 let best=null,arg=[];const vals=[];for(let y=lo;y<=hi;y++){const v=J(K,y,q1,q2);vals.push(Number(v*10n**12n/S[K])/1e12);if(best===null||v<best){best=v;arg=[y]}else if(v===best)arg.push(y)}
 return {q:[q1,q2],minimisers:arg,vals:vals.map((v,i)=>(lo+i)+":"+v.toFixed(6)).slice(Math.max(0,arg[0]-lo-1),arg[0]-lo+3)}}
const t=Date.now();console.log("demand U{0..4}, capacity U{0..6}, h=1, b=20, discount .99, 5 periods left");
for(const q of [[2,1],[1,1],[2,0]])console.log(JSON.stringify(run(0,4,0,6,1,20,5,q[0],q[1],4,13)));
console.log("same, 8 periods left, demand U{1..5}, capacity U{2..8}");for(const q of [[3,3],[2,3],[3,2]])console.log(JSON.stringify(run(1,5,2,8,1,20,8,q[0],q[1],4,13)));
console.log((Date.now()-t)/1000,"s");
