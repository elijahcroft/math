// J and H both proportional to 1/T: two spins, H=2J.  x=exp(2J), exp(2H)=x^2
const s=require('fs').readFileSync('kargin_second.js','utf8');eval(s.slice(0,s.indexOf('const f=(n,a,D)'))+`
for(const x of [1,2,4,10,30]){const [l,h]=lam2(2,F(x),F(x*x));console.log("two spins, H=2J, exp(2J)="+x,"lambda2 in",l,h,"n*(1-lambda2)=",(2*(1-l)).toFixed(8))}`);
