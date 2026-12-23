const L=require('./lib.js');const planar=process.argv[2]==='2';const M=+process.argv[3];const d=planar?2:3;
let ks=new Set([L.canon([[0,0,0]],planar)]);
const T=[];for(let m=2;m<=60;m++)T.push(L.F(m,d));console.log('F from m=2:',T.join(' '));
for(let m=2;m<=M;m++){ks=L.grow(ks,planar);const f=L.F(m,d);const cnt={};const over=[];
 for(const k of ks){const c=L.fromKey(k);let g=1;while(!L.canCover(c,g))g++;cnt[g]=(cnt[g]||0)+1;if(g>f)over.push(c);}
 console.log(`d=${d} m=${m} free=${ks.size} F=${f} rule-guard counts`,JSON.stringify(cnt),'over',over.length,over.length?JSON.stringify(over.slice(0,3)):'');}
