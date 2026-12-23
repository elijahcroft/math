// class C_n = binary normal networks without near-sibling reticulations, up to relabelling.
// C_n is generated from C_{n-1} by (i) cherry on leaf b, (ii) new reticulation leaf hung from arc into leaf a and any other arc.
const g=require('./gen.js');const {nearSib}=require('./nearsib.js');const {canonN,canonT}=require('./fast.js');
const nmax=+process.argv[2];let cur=[{n:2,ch:[[1,2],[],[]],lab:[-1,0,1]}];const t0=Date.now();
function addLeaf(N,a,u,i){ // new leaf N.n, parent retic v; v's parents: p on arc into leaf a, p2 on arc (u, ch[u][i])
 const M=g.clone(N);M.n++;const xa=M.lab.indexOf(a);const ga=M.ch.findIndex(c=>c.includes(xa));const q=M.ch[u][i];const p=M.ch.length,p2=p+1,v=p+2,l=p+3;M.ch.push([xa,v],[q,v],[l],[]);M.lab.push(-1,-1,-1,N.n);M.ch[ga][M.ch[ga].indexOf(xa)]=p;M.ch[u][i]=p2;return M;}
function addC(N,b){const M=g.clone(N);M.n++;const x=M.lab.indexOf(b);const p=M.ch.findIndex(c=>c.includes(x));const t=M.ch.length;M.ch.push([x,t+1],[]);M.lab.push(-1,N.n);M.ch[p][M.ch[p].indexOf(x)]=t;return M;}
for(let n=3;n<=nmax;n++){const S=new Map();const add=M=>{const c=canonN(M);if(!S.has(c.key))S.set(c.key,{N:M,aut:c.aut});};
 for(const N of cur){for(let b=0;b<N.n;b++)add(addC(N,b));
  for(let a=0;a<N.n;a++){const xa=N.lab.indexOf(a);for(let u=0;u<N.ch.length;u++)for(let i=0;i<N.ch[u].length;i++)if(N.ch[u][i]!==xa){const M=addLeaf(N,a,u,i);if(!g.isNormal(M)||nearSib(M,true))continue;add(M);}}}
 const T=new Map();let coll=0;for(const {N,aut} of S.values()){const t=canonT(g.triples(N),n);let o=T.get(t.key);if(!o)T.set(t.key,o={w:0,Ns:[]});o.w+=t.aut/aut;o.Ns.push(N);}
 for(const o of T.values())if(o.w>1){coll++;if(coll<4){console.log('COLLISION n',n,'w',o.w);o.Ns.forEach(N=>console.log(JSON.stringify(N)));}}
 cur=[...S.values()].map(x=>x.N);if(process.argv[3])require('fs').writeFileSync('C'+n+'.json',JSON.stringify(cur));const h={};for(const N of cur){const r=g.retics(N);h[r]=(h[r]||0)+1;}console.log('n',n,'shapes',cur.length,'by reticulations',JSON.stringify(h),'triple classes',T.size,'collisions',coll,'ms',Date.now()-t0);}
