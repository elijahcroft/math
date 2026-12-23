const L=require('./lib.js'),fs=require('fs');
let ks=new Set([L.canon([[0,0,0]])]);for(let m=2;m<=10;m++)ks=L.grow(ks);
const cnt={},E=new Set();for(const k of ks){const c=L.fromKey(k);let g=1;while(!L.canCover(c,g))g++;cnt[g]=(cnt[g]||0)+1;if(g>=3)E.add(k);}
const E3=new Set(JSON.parse(fs.readFileSync('E3.json')).map(c=>L.canon(c)));
console.log('m=10 free',ks.size,JSON.stringify(cnt),'E3 equal to layer result:',E.size===E3.size&&[...E].every(k=>E3.has(k)));
