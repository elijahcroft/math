// certified double-double bounds for G(m,p,k) at given points:  node dd_point.js m p k1,k2,...
const {restricted}=require('./urn_dd.js');
const m=+process.argv[2], p=+process.argv[3];
for(const k of process.argv[4].split(',').map(Number)){ const t=Date.now(); const [l,u]=restricted(m,p,k);
  console.log('m',m,'p',p,'k',k,'G lo',l.toExponential(6),'G up',u.toExponential(6),'k/sqrt(2p)',(k/Math.sqrt(2*p)).toFixed(4),'sec',(Date.now()-t)/1000); }
