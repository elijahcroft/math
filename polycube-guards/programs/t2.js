// self-test of lib2 against lib
const L=require('./lib.js'),{gamma}=require('./lib2.js'),fs=require('fs');
for(const [f,g] of [['Z2',2],['E3',3],['E4',4],['E5',5],['E6',6]]){const a=JSON.parse(fs.readFileSync(f+'.json'));console.log(f,a.length,a.every(c=>gamma(c)===g));}
const d=JSON.parse(fs.readFileSync('D7.json')).slice(0,300);console.log('D7 sample',d.every(c=>gamma(c)===7));
let ks=new Set([L.canon([[0,0,0]])]),ok=true;for(let m=2;m<=8;m++){ks=L.grow(ks);for(const k of ks){const c=L.fromKey(k);const g=gamma(c);if(!L.canCover(c,g)||(g>1&&L.canCover(c,g-1)))ok=false;}}console.log('agree on all m<=8',ok);
