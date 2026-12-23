const g=require('./gen.js');const n=+process.argv[2];const L=g.generate(n,false);const {parents,retics,nearStack,triples}=g;
function nearSib(N,rootCounts){const p=parents(N);const R=v=>p[v].length===2,T=v=>p[v].length===1&&N.ch[v].length===2,S=v=>N.ch[v].length===2&&(p[v].length===1||(rootCounts&&p[v].length===0));for(let s=0;s<N.ch.length;s++)if(S(s)){const [x,y]=N.ch[s];for(const [t,v] of [[x,y],[y,x]])if(T(t)&&R(v)&&N.ch[t].some(R))return true;}return false;}
// canonical form of a triple set under relabelling
function canonT(S,n){const tr=[...S].map(c=>[Math.floor(c/n/n),Math.floor(c/n)%n,c%n]);let col=new Array(n).fill(0),c=1;for(;;){const sig=[];for(let k=0;k<n;k++){const a=[];for(const [x,y,z] of tr){if(x===k||y===k)a.push('c'+col[x===k?y:x]+','+col[z]);else if(z===k)a.push('o'+[col[x],col[y]].sort().join(','));}sig.push(String(col[k]).padStart(2,'0')+'#'+a.sort().join(';'));}const u=[...new Set(sig)].sort();col=sig.map(s=>u.indexOf(s));if(u.length===c)break;c=u.length;}
 const cls=Array.from({length:c},()=>[]);col.forEach((x,k)=>cls[x].push(k));let best=null,aut=0;const pos=new Array(n);
 function rec(i,base){if(i===c){const s=tr.map(([x,y,z])=>{const a=pos[x],b=pos[y];return (Math.min(a,b)*n+Math.max(a,b))*n+pos[z];}).sort((a,b)=>a-b).join(',');if(best===null||s<best){best=s;aut=1;}else if(s===best)aut++;return;}
  const C=cls[i],used=C.map(()=>false);(function r(d){if(d===C.length){rec(i+1,base+C.length);return;}for(let a=0;a<C.length;a++)if(!used[a]){used[a]=true;pos[C[a]]=base+d;r(d+1);used[a]=false;}})(0);}
 rec(0,0);return {key:best,aut};}
module.exports={canonT,nearSib};
function test(name,F){const M=new Map();let cnt=0;for(const N of L)if(F(N)){cnt++;const t=canonT(triples(N),n);const a=g.canon(N).aut;let o=M.get(t.key);if(!o)M.set(t.key,o={w:0,Ns:[],taut:t.aut});o.w+=t.aut/a;o.Ns.push(N);}
 const bad=[...M.values()].filter(o=>o.w>1);console.log('n',n,name,'shapes',cnt,'triple classes',M.size,'collision classes',bad.length);return bad;}
if(require.main===module){const show=b=>b.slice(0,3).forEach(o=>o.Ns.forEach(N=>console.log('   w',o.w,'r',retics(N),JSON.stringify(N))));
 test('all normal',N=>true);const b=test('no near-sibling (root counts as tree vertex)',N=>!nearSib(N,true));show(b);const c=test('no near-sibling (strict: root is not a tree vertex)',N=>!nearSib(N,false));show(c);
 const d=test('no near-sibling strict, no near-stack',N=>!nearSib(N,false)&&!nearStack(N));show(d);}
