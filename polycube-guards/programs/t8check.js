// completeness test for the list X(8,3): build 27-cube shapes needing 8 along other routes and look them up.
const A=require('./abs.js'),fs=require('fs');const T=new Set(JSON.parse(fs.readFileSync('T_8_3.json')));const t0=Date.now();const rnd=a=>{for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
const mid=new Set();for(const [f,sz,lim] of [['S_6_2',4,25000],['S_6_1',5,30000],['S_5_2',3,0]])if(lim)for(const k of rnd(JSON.parse(fs.readFileSync(`abs/${f}.json`)))){if(Date.now()-t0>lim)break;A.attach(A.fromKey(k),sz,7,mid);}
const out=new Set();let n=0;for(const k of rnd([...mid])){if(Date.now()-t0>85000)break;A.attach(A.fromKey(k),3,8,out);n++;}
console.log('24-cube shapes needing 7 found:',mid.size,'extended:',n,'27-cube shapes needing 8:',out.size,'not in list:',[...out].filter(k=>!T.has(k)).length);
