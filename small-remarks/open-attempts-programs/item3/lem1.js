const fs=require('fs');const g=require('./gen.js');
for(let n=4;n<=8;n++){const L=JSON.parse(fs.readFileSync('C'+n+'.json'));let falsePos=0,falseNeg=0,tot=0,ex=null,fp1=0,cherryBad=0;
 for(const N of L){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);const pa=p[xa][0],pb=p[xb][0];const isCh=pa===pb;const isRC=p[pb].length===2&&N.ch[pa].includes(pb);
   let M1=true,M2=true,only=true;for(let c=0;c<n;c++)if(c!==a&&c!==b){if(!has(a,b,c))M1=false;if(has(a,c,b)||has(b,c,a))only=false;for(let d=0;d<n;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))M2=false;if(has(c,d,a)&&!has(c,d,b))M2=false;}}
   if((M1&&only)!==isCh)cherryBad++;
   tot++;const t=isCh||isRC;if(M1&&M2&&!t){falsePos++;if(!ex)ex=[a,b,JSON.stringify(N)];}if(M1&&!t)fp1++;if(!(M1&&M2)&&t)falseNeg++;}}
 console.log('n',n,'pairs',tot,'M1&M2 but not (ret.)cherry',falsePos,'missed',falseNeg,'M1 only false',fp1,'cherry test wrong',cherryBad,ex?ex.join(' '):'');}
