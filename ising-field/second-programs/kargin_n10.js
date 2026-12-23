const s=require('fs').readFileSync('kargin_second.js','utf8');eval(s.slice(0,s.indexOf('const f=(n,a,D)'))+`
for(const x of [[1,1],[7,6],[5,4],[7,5],[3,2]]){const [l,h]=lam2(10,F(...x),F(6));console.log("n=10 exp(2H)=6 exp(2J)="+x.join('/'),"lambda2 in",l,h,"n*(1-lambda2)=",(10*(1-l)).toFixed(6))}
const c=F(911,1000);console.log("certificate c=0.911: eigenvalues of P above c: at 7/6:",above(10,F(7,6),F(6),c)," at 7/5:",above(10,F(7,5),F(6),c));`);
