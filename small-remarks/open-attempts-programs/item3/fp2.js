const fs=require('fs');const g=require('./gen.js');const nmax=+process.argv[2]||8;
for(let n=4;n<=nmax;n++){const L=JSON.parse(fs.readFileSync('C'+n+'.json'));const shape={};let exD=[];
 for(const N of L){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);const ret=v=>p[v].length===2;
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);const pa=p[xa][0],pb=p[xb][0];const isRC=ret(pb)&&N.ch[pa].includes(pb);if(isRC)continue;
   let M1=true,M2=true,M4=false;const O=[];for(let c=0;c<n;c++)if(c!==a&&c!==b){O.push(c);if(!has(a,b,c))M1=false;if(has(b,c,a))M4=true;for(let d=0;d<n;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))M2=false;if(has(c,d,a)&&!has(c,d,b))M2=false;}}
   if(!(M1&&M2&&M4))continue;
   let key;if(ret(pb))key='Pb ret';else{const e=N.ch[pb].find(c=>c!==xb);const G=p[pb][0];if(!ret(e))key='e nonret';else if(G===undefined)key='Pb root';else if(!ret(G)){const s2=N.ch[G].find(c=>c!==pb);key=s2===xa?"T1":(N.ch[s2].includes(xa)&&N.ch[s2].some(ret)?"T1'":'Gtree other');}else{const [H,K]=p[G];const sH=N.ch[H].find(c=>c!==G),sK=N.ch[K].find(c=>c!==G);const w=s=>s===xa?'a':(N.ch[s].includes(xa)&&N.ch[s].some(ret)?'(a,ret)':'-');key='Gret '+[w(sH),w(sK)].sort().join(' ')+(N.lab[N.ch[e][0]]>=0?' e0 leaf':' e0 inner');}}
   const X1=O.filter(x=>has(b,x,a)&&!has(a,x,b));
   const X2=X1.filter(x=>O.every(y=>y===x||(!has(b,y,x)||has(a,y,x))&&O.every(z=>z===x||z===y||(!has(b,y,z)||has(a,y,z)||has(x,y,z)))));
   const X3=X2.filter(x=>O.every(y=>y===x||O.every(z=>z===x||z===y||(!has(y,z,b)||has(y,z,a)||has(y,z,x)))));
   const k=key+(X1.length?X2.length?X3.length?' SURVIVES':' killed P3':' killed P2':' killed P1');shape[k]=(shape[k]||0)+1;if(key.startsWith('Gret')&&X3.length&&exD.length<2)exD.push(a+','+b+' X '+X3+' '+JSON.stringify(N));}}
 console.log('n',n,JSON.stringify(shape));if(exD.length)console.log(exD.join('\n'));}
