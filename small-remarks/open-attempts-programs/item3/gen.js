// Binary normal networks up to leaf relabelling, for n leaves. Network: arrays of children lists. Node 0..; leaves carry labels 0..n-1.
// Representation: {n, ch: [[..]], lab: [label or -1]}; root = node with indegree 0.
function parents(N){const p=N.ch.map(()=>[]);N.ch.forEach((c,u)=>c.forEach(v=>p[v].push(u)));return p;}
function topo(N){const p=parents(N),d=p.map(x=>x.length),q=[],o=[];d.forEach((x,i)=>{if(!x)q.push(i);});while(q.length){const u=q.pop();o.push(u);for(const v of N.ch[u])if(--d[v]===0)q.push(v);}return o;}
function isNormal(N){const p=parents(N);for(let u=0;u<N.ch.length;u++){if(N.ch[u].length&&!N.ch[u].some(v=>p[v].length===1))return false;}
 // shortcuts: reticulation v with parents a,b: a must not reach b, b not reach a
 const reach=(a,b)=>{const st=[a],seen=new Set();while(st.length){const x=st.pop();if(x===b)return true;if(seen.has(x))continue;seen.add(x);for(const y of N.ch[x])st.push(y);}return false;};
 for(let v=0;v<N.ch.length;v++)if(p[v].length===2){if(p[v][0]===p[v][1]||reach(p[v][0],p[v][1])||reach(p[v][1],p[v][0]))return false;}return true;}
// path multiplicity vectors determine tree-child networks (Cardona, Rossello, Valiente)
function mu(N){const o=topo(N),m=N.ch.map(()=>new Array(N.n).fill(0));for(let i=o.length-1;i>=0;i--){const u=o[i];if(N.lab[u]>=0)m[u][N.lab[u]]=1;for(const v of N.ch[u])for(let k=0;k<N.n;k++)m[u][k]+=m[v][k];}return m;}
function key(N){return mu(N).map(v=>v.join('')).sort().join('|');}
function canon(N,perms){ // canonical key under relabelling: refine leaves by invariant, then minimise over class-respecting permutations
 const m=mu(N),n=N.n;let col=new Array(n).fill(0);const ncol=()=>new Set(col).size;let c=1;
 for(;;){const sig=[];for(let k=0;k<n;k++){sig.push(col[k]+'#'+m.map(v=>v[k]+':'+v.map((x,j)=>col[j]+'.'+x).sort().join(',')).sort().join(';'));}const u=[...new Set(sig)].sort();const nc=sig.map(s=>u.indexOf(s));const cc=u.length;col=nc;if(cc===c)break;c=cc;}
 const cls=[];for(let i=0;i<c;i++)cls.push([]);col.forEach((x,k)=>cls[x].push(k));
 let best=null,aut=0;const ord=[];function rec(i){if(i===cls.length){const s=m.map(v=>ord.map(k=>v[k]).join('')).sort().join('|');if(best===null||s<best){best=s;aut=1;}else if(s===best)aut++;return;}
  const C=cls[i];const used=new Array(C.length).fill(false);(function r2(d){if(d===C.length){rec(i+1);return;}for(let a=0;a<C.length;a++)if(!used[a]){used[a]=true;ord.push(C[a]);r2(d+1);ord.pop();used[a]=false;}})(0);}
 rec(0);return {key:best,aut};}
function clone(N){return {n:N.n,ch:N.ch.map(c=>c.slice()),lab:N.lab.slice()};}
function addCherry(N,b){ // new leaf label n sibling of leaf b
 const M=clone(N);M.n++;const x=M.lab.indexOf(b);const p=M.ch.findIndex(c=>c.includes(x));const t=M.ch.length,l=t+1;M.ch.push([x,l]);M.lab.push(-1);M.ch.push([]);M.lab.push(N.n);if(p>=0)M.ch[p][M.ch[p].indexOf(x)]=t;return M;}
function addRetic(N,a,b){const M=clone(N);const xa=M.lab.indexOf(a),xb=M.lab.indexOf(b);const pa=M.ch.findIndex(c=>c.includes(xa)),pb=M.ch.findIndex(c=>c.includes(xb));const p=M.ch.length,v=p+1;M.ch.push([xa,v]);M.lab.push(-1);M.ch.push([xb]);M.lab.push(-1);M.ch[pa][M.ch[pa].indexOf(xa)]=p;M.ch[pb][M.ch[pb].indexOf(xb)]=v;return M;}
function retics(N){const p=parents(N);let r=0;p.forEach(x=>{if(x.length===2)r++;});return r;}
function generate(n,log){let cur=new Map();cur.set('base',{n:2,ch:[[1,2],[],[]],lab:[-1,0,1]});
 for(let m=2;m<=n;m++){if(m>2){const nx=new Map();for(const N of cur.values())for(let b=0;b<N.n;b++){const M=addCherry(N,b);const k=canon(M).key;if(!nx.has(k))nx.set(k,M);}cur=nx;}
  let lay=[...cur.values()];while(lay.length){const nl=[];for(const N of lay)for(let a=0;a<m;a++)for(let b=0;b<m;b++)if(a!==b){const M=addRetic(N,a,b);if(!isNormal(M))continue;const k=canon(M).key;if(!cur.has(k)){cur.set(k,M);nl.push(M);}}lay=nl;}
  if(log){const h={};for(const N of cur.values()){const r=retics(N);h[r]=(h[r]||0)+1;}console.log('n',m,'normal shapes',cur.size,JSON.stringify(h));}}
 return [...cur.values()];}
function nearSibling(N){const p=parents(N);const R=v=>p[v].length===2,T=v=>p[v].length<=1&&N.ch[v].length===2;for(let s=0;s<N.ch.length;s++)if(T(s)){const [x,y]=N.ch[s];for(const [t,v] of [[x,y],[y,x]])if(T(t)&&R(v)&&N.ch[t].some(R))return true;}return false;}
function nearStack(N){const p=parents(N);const R=v=>p[v].length===2,T=v=>p[v].length<=1&&N.ch[v].length===2;for(let u=0;u<N.ch.length;u++)if(R(u)){const t=N.ch[u][0];if(T(t)&&N.ch[t].some(R))return true;}return false;}
function triples(N){ // union over switchings; returns sorted array of codes for {a,b}|c : index
 const p=parents(N),o=topo(N),rs=[];p.forEach((x,i)=>{if(x.length===2)rs.push(i);});const n=N.n,S=new Set();
 for(let s=0;s<1<<rs.length;s++){const cl=new Array(N.ch.length).fill(0);const sel=new Map();rs.forEach((v,i)=>sel.set(v,p[v][s>>i&1]));
  for(let i=o.length-1;i>=0;i--){const u=o[i];if(N.lab[u]>=0)cl[u]=1<<N.lab[u];for(const v of N.ch[u])if(!sel.has(v)||sel.get(v)===u)cl[u]|=cl[v];}
  for(const c of new Set(cl))for(let a=0;a<n;a++)if(c>>a&1)for(let b=a+1;b<n;b++)if(c>>b&1)for(let d=0;d<n;d++)if(!(c>>d&1))S.add((a*n+b)*n+d);}
 return S;}
module.exports={parents,topo,isNormal,mu,key,canon,generate,retics,nearSibling,nearStack,triples,clone};
if(require.main===module){const t0=Date.now();const L=generate(+process.argv[2],true);console.log('ms',Date.now()-t0,'no near-sibling',L.filter(N=>!nearSibling(N)).length,'no near at all',L.filter(N=>!nearSibling(N)&&!nearStack(N)).length);
 // labelled counts
 const n=+process.argv[2];let f=1;for(let i=2;i<=n;i++)f*=i;const h={};for(const N of L){const r=retics(N);h[r]=(h[r]||0)+f/canon(N).aut;}console.log('labelled',JSON.stringify(h));}
