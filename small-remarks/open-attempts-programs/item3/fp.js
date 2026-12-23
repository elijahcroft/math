const fs=require('fs');const g=require('./gen.js');
for(let n=4;n<=8;n++){const L=JSON.parse(fs.readFileSync('C'+n+'.json'));let fp=0,k1=0,k2=0,k3=0,k2b=0,ex=[];const shape={};
 for(const N of L){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);const pa=p[xa][0],pb=p[xb][0];const isRC=p[pb].length===2&&N.ch[pa].includes(pb);if(isRC)continue;
   let M1=true,M2=true,M4=false;const O=[];for(let c=0;c<n;c++)if(c!==a&&c!==b){O.push(c);if(!has(a,b,c))M1=false;if(has(b,c,a))M4=true;for(let d=0;d<n;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))M2=false;if(has(c,d,a)&&!has(c,d,b))M2=false;}}
   if(!(M1&&M2&&M4))continue;fp++;
   const ret=v=>p[v].length===2;const e=N.ch[pb].find(c=>c!==xb);const G=p[pb][0];const s=G===undefined?'root':ret(G)?'Gret':(N.ch[G].find(c=>c!==pb)===xa?'T1':'Gtree');const e0=N.ch[e][0];const key=s+(ret(e)?' e ret':' e nonret')+(ret(pa)?' Pa ret':'')+(pa===p[G]?.[0]?' Pa>G':'');shape[key]=(shape[key]||0)+1;
   const X1=O.filter(x=>has(b,x,a)&&!has(a,x,b));if(!X1.length){k1++;continue;}
   const X2=X1.filter(x=>O.every(y=>y===x||(!has(b,y,x)||has(a,y,x))&&O.every(z=>z===x||z===y||(!has(b,y,z)||has(a,y,z)||has(x,y,z)))));if(!X2.length){k2++;continue;}
   const X3=X2.filter(x=>O.every(y=>y===x||O.every(z=>z===x||z===y||(!has(y,z,b)||has(y,z,a)||has(y,z,x)))));if(!X3.length){k3++;continue;}
   if(ex.length<3)ex.push(a+','+b+' X '+X3+' '+JSON.stringify(N));}}
 console.log('n',n,'fp',fp,'killed by P1',k1,'P2',k2,'P3',k3,'left',fp-k1-k2-k3,JSON.stringify(shape));if(ex.length)console.log(ex.join('\n'));}
