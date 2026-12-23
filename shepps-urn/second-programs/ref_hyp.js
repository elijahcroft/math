// hypothesis of the source's Theorem 1: m < p + alpha sqrt(2p) at m=beta(p); and v(p) at first entries
const {unrestricted}=require('./urn2.js'); const P=+process.argv[2]; const A=unrestricted(P); const al=0.8399236756923727;
let fail=0, first=[], minMargin=1e9, argm=0, lastd=-1, fe=0, feFail=0, maxvp=0, small=[];
for(let p=2;p<=P;p++){ const d=A.beta[p]-p, mar=al*Math.sqrt(2*p)-d; if(mar<=0){fail++; if(first.length<8)first.push(p);} if(p>100&&mar<minMargin){minMargin=mar;argm=p;}
  if(d!==lastd){ fe++; if(mar<=0)feFail++; if(p>100) maxvp=Math.max(maxvp,A.vlo[p]*p); lastd=d; } }
console.log('P',P,'p with beta(p) >= p+alpha sqrt(2p):',fail,first.join(' '),' min margin for p>100:',minMargin.toFixed(4),'at p',argm,' first entries:',fe,'of which failing the hypothesis:',feFail,' max v(p_d) p_d (p>100):',maxvp.toFixed(3));
