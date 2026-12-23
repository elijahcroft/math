const fs=require('fs');const g=require('./gen.js');const {nearSib}=require('./nearsib.js');
function addAt(M,a,q){const N=g.clone(M);N.n++;const b=M.n;const xa=N.lab.indexOf(a);const ga=N.ch.findIndex(c=>c.includes(xa));const gq=N.ch.findIndex(c=>c.includes(q));const p=N.ch.length,p2=p+1,v=p+2,l=p+3;N.ch.push([xa,v],[q,v],[l],[]);N.lab.push(-1,-1,-1,b);N.ch[ga][N.ch[ga].indexOf(xa)]=p;N.ch[gq][N.ch[gq].indexOf(q)]=p2;return N;}
const nmin=+process.argv[2],nmax=+process.argv[3];const C=[];
for(let n=nmin;n<=nmax;n++)for(const M of JSON.parse(fs.readFileSync('C'+n+'.json'))){const p=g.parents(M);const ret=v=>p[v].length===2;const rs=M.ch.map((_,i)=>i).filter(ret);if(rs.length<2)continue;
 const tl=v=>{const out=[];const st=[v];while(st.length){const x=st.pop();if(M.lab[x]>=0)out.push(M.lab[x]);for(const y of M.ch[x])if(!ret(y))st.push(y);}return out;};
 const reach=(x,y)=>{const st=[x];const s=new Set();while(st.length){const w=st.pop();if(w===y)return true;if(s.has(w))continue;s.add(w);for(const c of M.ch[w])st.push(c);}return false;};
 for(let a=0;a<n;a++){const xa=M.lab.indexOf(a);const pos=[];for(const G of rs){const q=M.ch[G][0];if(q===xa)continue;const N=addAt(M,a,q);if(g.isNormal(N)&&!nearSib(N))pos.push({q,G,R:g.triples(N)});}
  for(let i=0;i<pos.length;i++)for(let j=i+1;j<pos.length;j++){const q1=pos[i].q,q2=pos[j].q;if(reach(q1,q2)||reach(q2,q1))continue;
   const nm=n+1,b=n;const code=(x,y,z)=>(Math.min(x,y)*nm+Math.max(x,y))*nm+z;const sib=(par,ch)=>M.ch[par].find(c=>c!==ch);
   const names={a:[a],x1:tl(q1),x2:tl(q2)};const [h1,k1]=p[pos[i].G],[h2,k2]=p[pos[j].G];names.h1=tl(sib(h1,pos[i].G));names.k1=tl(sib(k1,pos[i].G));names.h2=tl(sib(h2,pos[j].G));names.k2=tl(sib(k2,pos[j].G));
   const T=new Set();const ks=Object.keys(names);for(const s of ks)for(const t of ks){let all1=true,any=false;for(const x of names[s])for(const y of names[t])if(x!==y){const c=code(b,x,y);if(pos[i].R.has(c)!==pos[j].R.has(c))any=true;const e=code(x,y,b);if(pos[i].R.has(e)!==pos[j].R.has(e))T.add([s,t].sort().join('')+'|b');}if(any)T.add('b'+s+'|'+t);}
   // comparabilities
   const cmp=(x,y)=>x===y?'=':reach(x,y)?'>':reach(y,x)?'<':'.';C.push({T,rel:[cmp(h1,h2),cmp(h1,k2),cmp(k1,h2),cmp(k1,k2)].join(''),M,a,q1,q2,g:ret(p[xa][0])});}}}
console.log('cases',C.length);const sym=t=>t.replace(/[hk]/g,'u').replace(/([xu])([12])/g,(m,l,d)=>l+(d));
// greedy cover with symmetric type classes: under h<->k and 1<->2
const orb=t=>{const f=[s=>s,s=>s.replace(/h1/g,'#').replace(/k1/g,'h1').replace(/#/g,'k1')];const g2=s=>s.replace(/h2/g,'#').replace(/k2/g,'h2').replace(/#/g,'k2');const sw=s=>s.replace(/1/g,'#').replace(/2/g,'1').replace(/#/g,'2');const S=new Set();for(const x of f)for(const y of [s=>s,g2])for(const z of [s=>s,sw]){let r=z(y(x(t)));if(r.endsWith('|b')){const m=r.slice(0,-2).match(/a|[xhk][12]/g).sort();r=m.join('')+'|b';}S.add(r);}return [...S].sort()[0];};
const O=C.map(c=>new Set([...c.T].map(orb)));const cnt={};O.forEach(s=>s.forEach(t=>cnt[t]=(cnt[t]||0)+1));console.log(Object.entries(cnt).sort((x,y)=>y[1]-x[1]).map(x=>x.join(':')).join('  '));
let left=O.map((_,i)=>i);while(left.length){const c={};left.forEach(i=>O[i].forEach(t=>c[t]=(c[t]||0)+1));const e=Object.entries(c).sort((x,y)=>y[1]-x[1])[0];if(!e){console.log('uncovered',left.length);break;}console.log('take',e[0],'covers',e[1],'of',left.length);left=left.filter(i=>!O[i].has(e[0]));}
