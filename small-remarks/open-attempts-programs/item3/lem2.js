const fs=require('fs');const g=require('./gen.js');
for(let n=4;n<=8;n++){const L=JSON.parse(fs.readFileSync('C'+n+'.json'));let fp=0,fn=0,tot=0,ex=[],strict=0;
 for(const N of L){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);const pa=p[xa][0],pb=p[xb][0];const isRC=p[pb].length===2&&N.ch[pa].includes(pb);
   let M1=true,M2=true,M4=false;for(let c=0;c<n;c++)if(c!==a&&c!==b){if(!has(a,b,c))M1=false;if(has(b,c,a))M4=true;for(let d=0;d<n;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))M2=false;if(has(c,d,a)&&!has(c,d,b))M2=false;}}
   const cond=M1&&M2&&M4;if(isRC)tot++;if(cond&&!isRC){fp++;if(ex.length<3)ex.push(a+','+b+' '+JSON.stringify(N));}if(isRC&&!cond)fn++;}}
 console.log('n',n,'ret cherries',tot,'false pos',fp,'false neg',fn);if(ex.length)console.log(ex.join('\n'));}
