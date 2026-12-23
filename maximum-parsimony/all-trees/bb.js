// Second, separately written program (node): exhaustive branch and bound over all binary trees.
// usage: node bb.js n k [lo hi]   -- reads shapes_n.json (adjacency lists; leaves 0..n-1, inner n..2n-3)
const fs=require('fs');
const n=+process.argv[2], k=+process.argv[3];
const lo=process.argv[4]?+process.argv[4]:0, hi=process.argv[5]?+process.argv[5]:1e9;
const shapes=JSON.parse(fs.readFileSync(`shapes_${n}.json`));
function pop(v){v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
function fitchScore(adj,c){ // character c: leaf i has state (c>>(i-1))&1 for i>=1, leaf 0 state 0; sets encoded 1={0},2={1},3=both
  let cost=0;
  function go(v,p){
    if(adj[v].length===1) return v===0?1:(((c>>(v-1))&1)?2:1);
    let s=3,first=true;
    for(const w of adj[v]) if(w!==p){const t=go(w,v); if(first){s=t;first=false;} else if(s&t) s&=t; else {s=3;cost++;}}
    return s;
  }
  const top=adj[0][0]; const s=go(top,0); if(!(s&1)) cost++;
  return cost;
}
function splitKey(nbr,nn){ // canonical string of the split set; nbr: array of neighbour arrays
  const out=[];
  function go(v,p){ if(v<n) return 1<<v; let m=0; for(const w of nbr[v]) if(w!==p&&w>=0) m|=go(w,v);
    let s=m; if(s&1) s=((1<<n)-1)^s; let c=pop(s); if(c>1&&c<n-1) out.push(s); return m;}
  const top=nbr[0][0]; go(top,0); out.sort((a,b)=>a-b); return out.join(',');
}
function farOrder(adj){
  const N=adj.length, dist=[];
  for(let s=0;s<n;s++){const d=new Array(N).fill(-1); d[s]=0; const q=[s]; for(let h=0;h<q.length;h++){const v=q[h]; for(const w of adj[v]) if(d[w]<0){d[w]=d[v]+1;q.push(w);}} dist.push(d);}
  const ord=[0];
  while(ord.length<n){let best=-1,bv=-1; for(let x=0;x<n;x++){ if(ord.includes(x)) continue; let mn=1e9; for(const y of ord) mn=Math.min(mn,dist[x][y]); if(mn>bv){bv=mn;best=x;} } ord.push(best);}
  return ord;
}
for(let si=0;si<shapes.length;si++){
  if(si<lo||si>=hi) continue;
  const t0=Date.now();
  const adj=shapes[si];
  // alignment: all characters (leaf 0 fixed) with score exactly k on T
  const chars=[]; for(let c=0;c<(1<<(n-1));c++) if(fitchScore(adj,c)===k) chars.push(c);
  const m=chars.length, W=Math.ceil(m/32), bound=k*m;
  const A=[],B=[];
  for(let i=0;i<n;i++){const a=new Uint32Array(W),b=new Uint32Array(W);
    for(let j=0;j<m;j++){const st=i===0?0:((chars[j]>>(i-1))&1); if(st===0) a[j>>>5]|=(1<<(j&31)); else b[j>>>5]|=(1<<(j&31));}
    A.push(a);B.push(b);}
  const ord=farOrder(adj);
  const NN=2*n; const nb=[]; for(let v=0;v<NN;v++) nb.push([-1,-1,-1]);
  const MA=new Uint32Array(NN*3*W), MB=new Uint32Array(NN*3*W); // message from v towards nb[v][s] at (v*3+s)*W
  const root=ord[0];
  function slotOf(v,w){const a=nb[v]; return a[0]===w?0:(a[1]===w?1:2);}
  function down(v,sp){ // compute message v -> nb[v][sp]
    const o=(v*3+sp)*W;
    if(v<n){ MA.set(A[v],o); MB.set(B[v],o); return; }
    let c1=-1,c2=-1;
    for(let s=0;s<3;s++) if(s!==sp){ const w=nb[v][s]; const sw=slotOf(w,v); down(w,sw); if(c1<0) c1=(w*3+sw)*W; else c2=(w*3+sw)*W; }
    for(let i=0;i<W;i++){const ia=MA[c1+i]&MA[c2+i], ib=MB[c1+i]&MB[c2+i]; const e=~(ia|ib); MA[o+i]=ia|(MA[c1+i]|MA[c2+i])&e; MB[o+i]=ib|(MB[c1+i]|MB[c2+i])&e;}
  }
  function up(v,sp){ // message parent->v known (stored at (p*3+slotOf(p,v))); compute v->children and recurse
    if(v<n) return;
    const p=nb[v][sp]; const pin=(p*3+slotOf(p,v))*W;
    for(let s=0;s<3;s++) if(s!==sp){
      let other=-1; for(let s2=0;s2<3;s2++) if(s2!==sp&&s2!==s) other=s2;
      const w2=nb[v][other]; const oin=(w2*3+slotOf(w2,v))*W; const o=(v*3+s)*W;
      for(let i=0;i<W;i++){const ia=MA[pin+i]&MA[oin+i], ib=MB[pin+i]&MB[oin+i]; const e=~(ia|ib); MA[o+i]=ia|(MA[pin+i]|MA[oin+i])&e; MB[o+i]=ib|(MB[pin+i]|MB[oin+i])&e;}
      up(nb[v][s],slotOf(nb[v][s],v));
    }
  }
  let nodes=0; const found=[];
  function rec(i,cur,nxt){
    nodes++;
    if(i===n){ found.push([cur,splitKey(nb,NN)]); return; }
    const x=ord[i], X=A[x], nX=B[x];
    const top=nb[root][0]; const st=slotOf(top,root);
    down(top,st); MA.set(A[root],(root*3)*W); MB.set(B[root],(root*3)*W); up(top,st);
    const cand=[];
    for(let v=0;v<nxt;v++){ if(nb[v][0]<0) continue;
      for(let s=0;s<3;s++){ const w=nb[v][s]; if(w<0||w<v) continue;
        const o1=(v*3+s)*W, o2=(w*3+slotOf(w,v))*W; let d=0;
        for(let q=0;q<W;q++){const ia=MA[o1+q]&MA[o2+q], ib=MB[o1+q]&MB[o2+q]; d+=pop(((X[q]&ib&~ia)|(nX[q]&ia&~ib))>>>0);}
        if(cur+d<=bound) cand.push([cur+d,v,w]);
      }}
    cand.sort((a,b)=>a[0]-b[0]);
    for(const [s,v,w] of cand){
      const u=nxt; nb[v][slotOf(v,w)]=u; nb[w][slotOf(w,v)]=u; nb[u][0]=v;nb[u][1]=w;nb[u][2]=x; nb[x][0]=u;
      rec(i+1,s,nxt+1);
      nb[x][0]=-1; nb[u][0]=nb[u][1]=nb[u][2]=-1; nb[v][slotOf(v,u)]=w; nb[w][slotOf(w,u)]=v;
    }
  }
  const c=n; nb[c][0]=ord[0];nb[c][1]=ord[1];nb[c][2]=ord[2]; nb[ord[0]][0]=c;nb[ord[1]][0]=c;nb[ord[2]][0]=c;
  let cur=0; for(let q=0;q<W;q++){const allA=A[ord[0]][q]&A[ord[1]][q]&A[ord[2]][q], allB=B[ord[0]][q]&B[ord[1]][q]&B[ord[2]][q]; cur+=pop((allA|allB)>>>0);} cur=m-cur;
  rec(3,cur,n+1);
  const keyT=splitKey(adj,NN);
  let hasT=false, others=0, minOther=null;
  for(const [s,key] of found){ if(key===keyT){hasT=true; if(s!==bound) throw new Error('score mismatch');} else {others++; if(minOther===null||s<minOther) minOther=s;} }
  console.log(`shape ${si} m ${m} base ${bound} nodes ${nodes} found ${found.length} Tfound ${hasT} others ${others} minother ${minOther} sec ${((Date.now()-t0)/1000).toFixed(1)}`);
}
