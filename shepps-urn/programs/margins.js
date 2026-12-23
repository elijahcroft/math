const P=+process.argv[2]; const top=Math.ceil(Math.sqrt(2*P)+6), b=Math.ceil(5*Math.sqrt(2*P)); const w=b+top+2;
function run(b,P,mode,cb){const w=b+top+2;const a=new Float64Array(w);for(let q=1;q<=P;q++){const s0=Math.max(-b,-q);let prev=(s0===-b)?(mode?b:0):q;a[s0+b]=prev;for(let S=s0+1;S<=top;S++){const M=q+S,N=M+q;const x=(-S+q*a[S+b+1]+M*prev)/N;prev=x>0?x:0;a[S+b]=prev;if(x<=0){for(let T=S+1;T<=top&&a[T+b]!==0;T++)a[T+b]=0;break;}}cb&&cb(q,a,b);}return a;}
const L=[];let viol=0,pd=0,maxpv=0,minlast=9,prevd=-1,prevv=0,prevp=0;const al=0.8399236756923727;const dec={};
run(b,P,1,(q,a,b)=>{let S=0;while(a[S+b]>0)S++;const d=S-1,v=a[d+b];if(!(d<al*Math.sqrt(2*q)))viol++;L.push([v*Math.pow(q,1.5),q,d,v]);
 if(d!==prevd){maxpv=Math.max(maxpv,q*v);if(q>100)minlast=Math.min(minlast,prevv*(prevp+prevd+1)/(prevd+1));}prevd=d;prevv=v;prevp=q;});
console.log('P',P,'beta(p)-p>=alpha sqrt(2p) for',viol,'values; max p*v at first entries',maxpv,'; min v(m+1)/(d+1) at last entries (p>100)',minlast);
const R=L.slice().sort((x,y)=>x[0]-y[0]).slice(0,8);
function G(p,d,bb){return run(bb,p,0)[d+bb];}
for(const[r,p,d,v]of R){let lo=1,hi=Math.ceil(3.6*Math.sqrt(2*p));while(hi-lo>1){const c=(lo+hi)>>1;if(G(p,d,c)>0)hi=c;else lo=c;}const k=d+hi;console.log('p',p,'d',d,'v',v.toExponential(3),'v p^1.5',r.toFixed(3),'k*',k,'k*/sqrt(2p)',(k/Math.sqrt(2*p)).toFixed(4),'/sqrt(ln p)',(k/Math.sqrt(2*p*Math.log(p))).toFixed(3));}
