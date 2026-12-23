// cross-check of glueT.js: X(g+1,3) = X(g,3) + leg for g >= 8 (because X(g,2) is empty). Compare with the case-split lists. node tcheck.js g
const A=require('./abs.js'),fs=require('fs');const g=+process.argv[2];const src=JSON.parse(fs.readFileSync(`T_${g}_3.json`));
const pf=`tcheck_${g}.part`,st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,out:[]};const out=new Set(st.out);let i=st.i;const t0=Date.now();
for(;i<src.length&&Date.now()-t0<75000;i++)A.attach(A.fromKey(src[i]),3,g+1,out);
if(i<src.length){fs.writeFileSync(pf,JSON.stringify({i,out:[...out]}));console.log('partial',g,i,src.length,out.size);}
else{const T=fs.existsSync(`T_${g+1}_3.json`)?new Set(JSON.parse(fs.readFileSync(`T_${g+1}_3.json`))):new Set();const a=[...out].filter(k=>!T.has(k)).length,b=[...T].filter(k=>!out.has(k)).length;
 console.log(`g=${g}: leg-gluing gives ${out.size} shapes needing ${g+1}; case split gave ${T.size}; missing from split ${a}, missing from leg-gluing ${b}`);if(fs.existsSync(pf))fs.unlinkSync(pf);fs.writeFileSync(`tcheck_${g}.done`,'');}
