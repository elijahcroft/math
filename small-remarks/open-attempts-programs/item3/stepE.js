// check of the two separating statements used in step E, for all M in class with up to nmax leaves
const fs=require('fs');const g=require('./gen.js');const {nearSib}=require('./nearsib.js');const nmax=+process.argv[2];
function addAt(M,a,q){const N=g.clone(M);N.n++;const b=M.n;const xa=N.lab.indexOf(a);const ga=N.ch.findIndex(c=>c.includes(xa));const gq=N.ch.findIndex(c=>c.includes(q));const p=N.ch.length,p2=p+1,v=p+2,l=p+3;N.ch.push([xa,v],[q,v],[l],[]);N.lab.push(-1,-1,-1,b);N.ch[ga][N.ch[ga].indexOf(xa)]=p;N.ch[gq][N.ch[gq].indexOf(q)]=p2;return N;}
let inc=0,cmp=0,bad=0;for(let n=3;n<=nmax;n++)for(const M of JSON.parse(fs.readFileSync('C'+n+'.json'))){const p=g.parents(M);const ret=v=>p[v].length===2;
 const tl=v=>{const out=[];const st=[v];while(st.length){const x=st.pop();if(M.lab[x]>=0)out.push(M.lab[x]);for(const y of M.ch[x])if(!ret(y))st.push(y);}return out;};
 const reach=(x,y)=>{const st=[x];const s=new Set();while(st.length){const w=st.pop();if(w===y)return true;if(s.has(w))continue;s.add(w);for(const c of M.ch[w])st.push(c);}return false;};
 for(let a=0;a<n;a++){const xa=M.lab.indexOf(a);const pos=[];for(let q=0;q<M.ch.length;q++)if(q!==xa&&p[q].length===1){const N=addAt(M,a,q);if(g.isNormal(N)&&!nearSib(N))pos.push({q,R:g.triples(N)});}
  const nm=n+1,b=n,code=(x,y,z)=>(Math.min(x,y)*nm+Math.max(x,y))*nm+z;
  for(const P of pos)for(const Q of pos)if(P!==Q){if(reach(P.q,Q.q)){cmp++;const [c1,c2]=M.ch[P.q];if(ret(c1)||ret(c2)){bad++;continue;}const [y1,y2]=reach(c1,Q.q)?[tl(c1),tl(c2)]:[tl(c2),tl(c1)];for(const u of y1)for(const w of y2)if(P.R.has(code(b,u,w))||!Q.R.has(code(b,u,w)))bad++;}
   else if(!reach(Q.q,P.q)){inc++;for(const x1 of tl(P.q))for(const x2 of tl(Q.q)){if(!P.R.has(code(b,x1,x2))||P.R.has(code(a,x1,b)))bad++;if(Q.R.has(code(b,x1,x2))&&!Q.R.has(code(a,x1,b)))bad++;}}}}}
console.log('comparable ordered pairs',cmp,'incomparable',inc,'violations',bad);
