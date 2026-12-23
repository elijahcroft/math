// k edge-disjoint Hamiltonian paths on n vertices, edges of the union indexed 0..k(n-1)-1 (must be <=31)
function build(n,X){const nb=Array.from({length:n},()=>[]);const ed=[];let e=0;const mx=[];
  for(const x of X){let m=0;for(let i=0;i+1<n;i++){nb[x[i]].push([x[i+1],e]);nb[x[i+1]].push([x[i],e]);ed.push([x[i],x[i+1]]);m|=1<<e;e++}mx.push(m)}
  return {nb,ed,mx}}
function ham(n,nb,allow,cap=1e9){const out=[];const full=(1<<n)-1;
  const rec=(v,vis,m,s)=>{if(vis===full){if(v>s)out.push(m);return}
    for(const [w,e] of nb[v])if((allow>>>e&1)&&!(vis>>w&1)){rec(w,vis|1<<w,m|1<<e,s);if(out.length>cap)return}};
  for(let s=0;s<n;s++)rec(s,1<<s,0,s);return out}
function orderOf(n,ed,m){const a=Array.from({length:n},()=>[]);for(let e=0;e<ed.length;e++)if(m>>>e&1){a[ed[e][0]].push([ed[e][1],e]);a[ed[e][1]].push([ed[e][0],e])}
  let v=a.findIndex(x=>x.length===1),p=-1;const r=[v],es=[];while(r.length<n){const [w,e]=a[v].find(x=>x[0]!==p);p=v;v=w;r.push(v);es.push(e)}return [r,es]}
// returns {M, bad:[masks]}  using rotation rule first, then the full interval closure
function closure(n,X){const {nb,ed,mx}=build(n,X);const L=ed.length;const M=ham(n,nb,-1);const idx=new Map();M.forEach((m,i)=>idx.set(m,i));
  const st=new Uint8Array(M.length);const Q=[];const sep=Array.from({length:L},()=>new Uint8Array(L));const pend=Array.from({length:L*L},()=>null);
  const add=m=>{const i=idx.get(m);if(st[i])return;st[i]=1;Q.push(m);
    for(let g=0;g<L;g++)if(m>>>g&1)for(let h=0;h<L;h++)if(!(m>>>h&1)&&!sep[g][h]){sep[g][h]=1;const p=pend[g*L+h];if(p){pend[g*L+h]=null;for(const c of p)todo.push(c)}}};
  const todo=[];mx.forEach(add);let q=0;
  while(q<Q.length||todo.length){if(todo.length){add(todo.pop());continue}
    const a=Q[q++];const [r,es]=orderOf(n,ed,a);const pos=Array(n);r.forEach((v,i)=>pos[v]=i);
    for(const [w,g] of nb[r[0]]){if(a>>>g&1)continue;const h=es[pos[w]-1],c=(a|1<<g)&~(1<<h);if(sep[g][h])add(c);else (pend[g*L+h]=pend[g*L+h]||[]).push(c)}
    for(const [w,g] of nb[r[n-1]]){if(a>>>g&1)continue;const h=es[pos[w]],c=(a|1<<g)&~(1<<h);if(sep[g][h])add(c);else (pend[g*L+h]=pend[g*L+h]||[]).push(c)}}
  const rotOnly=Q.length;let U=M.filter((m,i)=>!st[i]);
  if(U.length){const acc=Q.slice();for(let t=1;t<acc.length&&U.length;t++){const a=acc[t];for(let u=0;u<t&&U.length;u++){const b=acc[u],lo=a&b,no=~(a|b);let w=0;
      for(let z=0;z<U.length;z++){const c=U[z];if((c&no)===0&&(lo&~c)===0)acc.push(c);else U[w++]=c}U.length=w}}}
  return {M:M.length,rotOnly,bad:U,ed}}
module.exports={build,ham,closure,orderOf};
