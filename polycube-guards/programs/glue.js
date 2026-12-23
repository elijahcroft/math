const L=require('./lib.js'),{cover,gamma}=require('./lib2.js'),fs=require('fs');
const bad=JSON.parse(fs.readFileSync('wbad.json'));const st=fs.existsSync('glue.part')?JSON.parse(fs.readFileSync('glue.part')):{i:0,tests:0,fail:[],dirfail:0};
const t0=Date.now();let i=st.i;
for(;i<bad.length&&Date.now()-t0<80000;i++){const [c,w]=bad[i],W=c[w],set=new Set(c.map(v=>L.enc(...v)));
 for(const u of L.D){const z=[0,1,2].map(j=>W[j]+u[j]);if(set.has(L.enc(...z)))continue;
  const add=[z],bs=[];let ok=true;
  for(const e of L.D){if(e[0]===-u[0]&&e[1]===-u[1]&&e[2]===-u[2])continue;const h=[0,1,2].map(j=>z[j]+e[j]),b=[0,1,2].map(j=>z[j]+2*e[j]);
   if(set.has(L.enc(...h))||set.has(L.enc(...b))){ok=false;break;}add.push(h,b);bs.push(b);}
  if(!ok)continue;st.tests++;
  if(!cover([...c,...add],bs,11))st.fail.push([c,w,u]);}}
st.i=i;fs.writeFileSync('glue.part',JSON.stringify(st));console.log('done',i,'/',bad.length,'placements tested',st.tests,'needing 12:',st.fail.length);
