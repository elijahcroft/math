// step E: M in class, leaf a, positions q1,q2 for the second parent of new reticulation leaf b. Which named triples separate R(N1), R(N2)?
const fs=require('fs');const g=require('./gen.js');const {nearSib}=require('./nearsib.js');
function addAt(M,a,q){const N=g.clone(M);N.n++;const b=M.n;const xa=N.lab.indexOf(a);const ga=N.ch.findIndex(c=>c.includes(xa));const gq=N.ch.findIndex(c=>c.includes(q));const p=N.ch.length,p2=p+1,v=p+2,l=p+3;N.ch.push([xa,v],[q,v],[l],[]);N.lab.push(-1,-1,-1,b);N.ch[ga][N.ch[ga].indexOf(xa)]=p;N.ch[gq][N.ch[gq].indexOf(q)]=p2;return N;}
const nmax=+process.argv[2];const stat={};let pairs={};let unsep=0;const cover=new Map();const cases=[];
for(let n=3;n<=nmax;n++){for(const M of JSON.parse(fs.readFileSync('C'+n+'.json'))){const p=g.parents(M);const ret=v=>p[v].length===2;
 const tl=v=>{const out=[];const st=[v];while(st.length){const x=st.pop();if(M.lab[x]>=0)out.push(M.lab[x]);for(const y of M.ch[x])if(!ret(y))st.push(y);}return out;}; // all leaves on tree paths from v
 const reach=(x,y)=>{const st=[x];const s=new Set();while(st.length){const w=st.pop();if(w===y)return true;if(s.has(w))continue;s.add(w);for(const c of M.ch[w])st.push(c);}return false;};
 for(let a=0;a<n;a++){const xa=M.lab.indexOf(a);const pos=[];for(let q=0;q<M.ch.length;q++)if(q!==xa&&p[q].length===1){const N=addAt(M,a,q);if(g.isNormal(N)&&!nearSib(N))pos.push({q,R:g.triples(N)});}
  for(let i=0;i<pos.length;i++)for(let j=0;j<pos.length;j++)if(i!==j){const q1=pos[i].q,q2=pos[j].q;const r1=ret(p[q1][0]),r2=ret(p[q2][0]);if(!r2)continue;let kind;if(!r1){kind=reach(q1,q2)?'alpha(q1>q2)':(reach(q2,q1)?'q2>q1':'inc');}else{if(reach(q2,q1))continue;if(!reach(q1,q2)&&q1>q2)continue;kind=reach(q1,q2)?'beta(q1>q2)':'beta inc';}
   const gg=p[xa][0];kind+=ret(gg)?' g ret':' g tree';
   const nm=n+1,b=n;const code=(x,y,z)=>(Math.min(x,y)*nm+Math.max(x,y))*nm+z;
   const names={a:[a],b:[b],x1:tl(q1),x2:tl(q2)};const sib=(par,ch)=>M.ch[par].find(c=>c!==ch);
   const put=(nme,q)=>{const G=p[q][0];if(ret(G)){const [h,k]=p[G];names[nme]=[...tl(sib(h,G)),...tl(sib(k,G))];}else{const s=sib(G,q);names[nme]=s===undefined||ret(s)?[]:tl(s);}};put('u1',q1);put('u2',q2);put('w',xa);
   const types=new Set();const ks=Object.keys(names).filter(k=>k!=='b');for(const k1 of ks)for(const k2 of ks){for(const x of names[k1])for(const y of names[k2])if(x!==y){for(const [c,nme] of [[code(b,x,y),'b'+k1+'|'+k2],[code(x,y,b),[k1,k2].sort().join('')+'|b']]){const i1=pos[i].R.has(c),i2=pos[j].R.has(c);if(i1!==i2)types.add(nme+(i1?' in N1 only':' in N2 only'));}}}
   pairs[kind]=(pairs[kind]||0)+1;stat[kind]=stat[kind]||{};if(types.size===0){unsep++;if(unsep<3)console.log('no named separator',kind,JSON.stringify(M),a,q1,q2);}for(const t of types)stat[kind][t]=(stat[kind][t]||0)+1;
  }}}}
for(const k in pairs){console.log(k,pairs[k]);console.log('   ',Object.entries(stat[k]).sort((x,y)=>y[1]-x[1]).slice(0,14).map(x=>x.join(':')).join('; '));}
console.log('unseparated',unsep);
