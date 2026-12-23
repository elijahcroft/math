// N in class, leaf b whose parent P_b is a tree vertex with a reticulation child e. Is R(N) restricted to X-b the triple set of some class network?
const fs=require('fs');const g=require('./gen.js');const {canonT}=require('./fast.js');const nmax=+process.argv[2]||8;
for(let n=4;n<=nmax;n++){const S=new Set(JSON.parse(fs.readFileSync('C'+(n-1)+'.json')).map(M=>canonT(g.triples(M),n-1).key));const st={};let ex=[];
 for(const N of JSON.parse(fs.readFileSync('C'+n+'.json'))){const T=g.triples(N);const p=g.parents(N);const ret=v=>p[v].length===2;
  for(let b=0;b<n;b++){const xb=N.lab.indexOf(b),pb=p[xb][0];let k;if(ret(pb))k='b ret leaf';else{const e=N.ch[pb].find(c=>c!==xb);const G=p[pb][0];const Gk=G===undefined?'root':ret(G)?'Gret':'Gtree';k=(ret(e)?'e ret ':N.lab[e]>=0?'cherry ':'e tree ')+Gk;}
   const m=n-1,R=new Set();const f=x=>x>b?x-1:x;for(const c of T){const x=Math.floor(c/n/n),y=Math.floor(c/n)%n,z=c%n;if(x===b||y===b||z===b)continue;R.add((f(x)*m+f(y))*m+f(z));}
   const ok=S.has(canonT(R,m).key);st[k]=st[k]||[0,0];st[k][ok?0:1]++;if(ok&&k==='e ret Gret'&&ex.length<3)ex.push(b+' '+JSON.stringify(N));}}
 console.log('n',n,'[in class, not]',JSON.stringify(st));if(ex.length)console.log(ex.join('\n'));}
