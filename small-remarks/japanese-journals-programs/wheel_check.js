// second program: plain tree search in BigInt. wheel with 8 equal sections: three 1s, five 3s; limit 4. one may spin once more, sum>4 counts 0. second spin unseen. ties split (count in 6ths)
const S=[1,1,1,3,3,3,3,3],LIM=4;
const fin=(x,c)=>c?S.map(s=>x+s<=LIM?x+s:0):S.map(_=>x); // 8 equally likely final scores
function pay(a,b,c){const m=Math.max(a,b,c);const w=[a===m,b===m,c===m];const n=w.filter(Boolean).length;return w.map(t=>t?BigInt(6/n):0n);}
function end(h){const [f,g,k]=h.map(([x,c])=>fin(x,c));const r=[0n,0n,0n];for(const a of f)for(const b of g)for(const c of k){const w=pay(a,b,c);for(let i=0;i<3;i++)r[i]+=w[i];}return r;} // /(6*512)
let ind=0;
function play(h){const i=h.length;if(i===3)return end(h);const r=[0n,0n,0n];
 for(const x of S){const A=play([...h,[x,0]]),B=play([...h,[x,1]]);if(A[i]===B[i])ind++;const w=A[i]>=B[i]?A:B;for(let t=0;t<3;t++)r[t]+=w[t];}return r;}
const r=play([]);const den=6n*512n*512n;console.log(r.map(v=>`${v}/${den} = ${Number(v)/Number(den)}`),'sum ok',r[0]+r[1]+r[2]===den,'indifferences',ind,'scaled to /65536:',r.map(v=>Number(v*65536n)/Number(den)));
