const {F,run,num}=require('./second.js');const Z=F(0),O=F(1);
const W=[[Z,Z,O,Z,Z],[Z,Z,O,Z,Z],[Z,Z,Z,O,Z],[Z,Z,Z,F(7,8),F(1,8)],[F(1,25),F(1,25),Z,Z,F(23,25)]];
const {s,x}=run(W,F(1,30));console.log('5 sites, r=1/30: sum =',s.join('/'));console.log(x.map(a=>(Number(a[0])/Number(a[1])).toExponential(5)).join(' '));
