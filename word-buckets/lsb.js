// Chen & Shao Conj. 1, r=3 (or other odd r): exists s,t, d(s,t)=r+1, with B=S_n \ (N^{r+1}(s) cap N^{r+1}(t)) (r,r)-guaranteed ?
const k=+process.argv[2],n=+process.argv[3],r=+(process.argv[4]||3),TL=+(process.argv[5]||50),t0=Date.now();
const K=k**n,W=Math.ceil(K/32),dig=[];for(let i=0;i<K;i++){const a=[];let x=i;for(let j=0;j<n;j++){a.push(x%k);x=Math.floor(x/k);}dig.push(a);}
function ed(a,b){let p=new Array(n+1);for(let j=0;j<=n;j++)p[j]=j;for(let i=1;i<=n;i++){let d=p[0];p[0]=i;for(let j=1;j<=n;j++){const o=p[j];p[j]=Math.min(o+1,p[j-1]+1,d+(a[i-1]===b[j-1]?0:1));d=o;}}return p[n];}
const D=new Uint8Array(K*K);for(let i=0;i<K;i++)for(let j=i+1;j<K;j++){const d=ed(dig[i],dig[j]);D[i*K+j]=d;D[j*K+i]=d;}
const Nr=new Int32Array(K*W);for(let i=0;i<K;i++)for(let j=0;j<K;j++)if(D[i*K+j]<=r)Nr[i*W+(j>>5)]|=1<<(j&31);
let mx=0;for(let i=0;i<K*K;i++)if(D[i]>mx)mx=D[i];
console.log('k',k,'n',n,'r',r,'sequences',K,'max distance',mx,'setup s',(Date.now()-t0)/1000);
const str=i=>dig[i].map(c=>'ACGT'[c]).join('');
const canon=(s,t)=>{// first use of letters in order in s; reversal and swap ignored
  let m=-1;for(const c of dig[s]){if(c>m+1)return false;if(c>m)m=c;}return true;};
let tested=0,pure=0,found=0,bestI=1e9;const pairs=[];
for(let s=0;s<K;s++)if(canon(s))for(let t=0;t<K;t++)if(D[s*K+t]===r+1){let sub=false;for(let m=0;m<K&&!sub;m++)if(D[m*K+t]===1&&D[s*K+m]===r)sub=true;if(!sub)pairs.push([s,t]);}
console.log('pairs at distance r+1 with only pure-indel paths (s canonical):',pairs.length);
let rs=7;for(let i=pairs.length-1;i>0;i--){rs=(rs*1103515245+12345)%2147483648;const j=rs%(i+1);[pairs[i],pairs[j]]=[pairs[j],pairs[i]];}
const nI=new Int32Array(W),I=[];let hist={};
for(const [s,t] of pairs){if(Date.now()-t0>TL*1000)break;tested++;I.length=0;nI.fill(-1);
  for(let v=0;v<K;v++)if(D[s*K+v]<=r+1&&D[t*K+v]<=r+1){I.push(v);nI[v>>5]&=~(1<<(v&31));}
  let bad=null;outer:for(let a=0;a<I.length;a++){const u=I[a];for(let b=a;b<I.length;b++){const w=I[b];if(D[u*K+w]>r)continue;let ok=false;for(let q=0;q<W;q++)if(Nr[u*W+q]&Nr[w*W+q]&nI[q]){ok=true;break;}if(!ok){bad=[u,w];break outer;}}}
  if(!bad){found++;if(found<=5)console.log('COUNTEREXAMPLE s',str(s),'t',str(t),'|I|',I.length,'|B|',K-I.length);}
  else{const key=D[bad[0]*K+bad[1]];hist[key]=(hist[key]||0)+1;}
}
console.log('tested',tested,'of',pairs.length,'found',found,'first bad pair distance',JSON.stringify(hist),'time',(Date.now()-t0)/1000);
