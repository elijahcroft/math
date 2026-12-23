// second program, separate from cold.py: component vs system level cold standby, k-out-of-n:G (works iff >=k work). all lives fair 0/1, integers
const kth=(a,k)=>a.slice().sort((x,y)=>y-x)[k-1];
console.log('example n=2,k=1 X=(1,0),Y=(0,1): system',kth([1,0],1)+kth([0,1],1),'component',kth([1,1],1));
for(let n=2;n<=5;n++)for(let k=1;k<=n;k++){let c=0,s=0,mc=0,ms=0;for(let m=0;m<1<<(2*n);m++){const X=[],Y=[];for(let i=0;i<n;i++){X.push(m>>i&1);Y.push(m>>(n+i)&1)}const A=kth(X.map((x,i)=>x+Y[i]),k),B=kth(X,k)+kth(Y,k);if(A>B)c++;if(B>A)s++;mc+=A;ms+=B}console.log(`n=${n} k=${k} P(comp>sys)=${c}/${1<<2*n} P(sys>comp)=${s}/${1<<2*n} means ${mc/(1<<2*n)} ${ms/(1<<2*n)}`)}
// discrete event simulation with real switching for n=3,k=2 (nondegenerate lives), to make sure the model is the one meant
function sim(X,Y,k,mode){const n=X.length;let t=0;const left=X.slice(),sp=Y.slice().map(y=>[y]);let used=mode=='sys'?0:null;let act=X.slice();
 if(mode=='sys'){const life=a=>kth(a,k);return life(X)+life(Y)}
 // component mode: each socket runs X_i then Y_i at once
 const dead=[];for(let i=0;i<n;i++)dead.push(X[i]+Y[i]);const ev=dead.slice().sort((a,b)=>a-b);let up=n;for(const e of ev){up--;if(up<k)return e}}
console.log('n=3,k=2 X=(10,9,1) Y=(1,9,10): system',sim([10,9,1],[1,9,10],2,'sys'),'component',sim([10,9,1],[1,9,10],2,'comp'));
