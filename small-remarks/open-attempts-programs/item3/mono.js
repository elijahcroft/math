// D-type: leaf b, parent P (tree) with reticulation child e, parent G of P a reticulation. For reticulation leaves beta in Cl(e): compare statistics
const fs=require('fs');const g=require('./gen.js');const nmax=+process.argv[2]||8;
for(let n=5;n<=nmax;n++){const cnt={};let tot=0,pairs=0;const ex=[];
 for(const N of JSON.parse(fs.readFileSync('C'+n+'.json'))){const T=g.triples(N);const p=g.parents(N);const ret=v=>p[v].length===2;const A=new Array(n).fill(0),B=new Array(n).fill(0);
  for(const c of T){const x=Math.floor(c/n/n),y=Math.floor(c/n)%n,z=c%n;A[x]++;A[y]++;B[z]++;}
  const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);
  const cl=v=>{const s=new Set(),st=[v],o=[];while(st.length){const x=st.pop();if(s.has(x))continue;s.add(x);if(N.lab[x]>=0)o.push(N.lab[x]);for(const c of N.ch[x])st.push(c);}return o;};
  for(let b=0;b<n;b++){const xb=N.lab.indexOf(b),pb=p[xb][0];if(ret(pb))continue;const e=N.ch[pb].find(c=>c!==xb);if(!ret(e))continue;const G=p[pb][0];if(G===undefined)continue;const D=ret(G);
   const C=cl(e);const be=C.filter(x=>ret(p[N.lab.indexOf(x)][0]));if(!be.length){cnt['no beta']=(cnt['no beta']||0)+1;continue;}
   const t=D?'D ':'Gtree ';const tests={mu:x=>A[x]+B[x]>A[b]+B[b],A:x=>A[x]>A[b],B:x=>B[x]>B[b],Aeq:x=>A[x]>=A[b],Beq:x=>B[x]>=B[b]};cnt[t+'cases']=(cnt[t+'cases']||0)+1;
   for(const k in tests){if(be.every(tests[k]))cnt[t+k+' all']=(cnt[t+k+' all']||0)+1;if(be.some(tests[k]))cnt[t+k+' some']=(cnt[t+k+' some']||0)+1;}
  }}
 console.log('n',n,JSON.stringify(cnt));}
