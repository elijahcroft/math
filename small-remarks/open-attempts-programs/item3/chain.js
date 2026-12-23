const fs=require('fs');const g=require('./gen.js');const nmax=+process.argv[2]||8;
for(let n=4;n<=nmax;n++){const L=JSON.parse(fs.readFileSync('C'+n+'.json'));const st={rc:0,rc_f:0,rc_mid:0,fp:0,fp_f:0,fp_mid:0,fp_none:0,types:{}};
 for(const N of L){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);const ret=v=>p[v].length===2;
  const Mx=[];const RC=[];for(let a=0;a<n;a++){Mx.push([]);RC.push([]);for(let b=0;b<n;b++){if(a===b){Mx[a].push(false);RC[a].push(false);continue;}const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);RC[a].push(ret(p[xb][0])&&N.ch[p[xa][0]].includes(p[xb][0]));
   let ok=true,M4=false;for(let c=0;c<n&&ok;c++)if(c!==a&&c!==b){if(!has(a,b,c))ok=false;if(has(b,c,a))M4=true;for(let d=0;d<n&&ok;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))ok=false;if(has(c,d,a)&&!has(c,d,b))ok=false;}}Mx[a].push(ok&&M4);}}
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(Mx[a][b]){let f=false,mid=false;for(let c=0;c<n;c++)if(c!==a&&c!==b){if(Mx[b][c])f=true;if(Mx[a][c]&&Mx[c][b])mid=true;}
   if(RC[a][b]){st.rc++;if(f)st.rc_f++;if(mid)st.rc_mid++;}else{st.fp++;if(f)st.fp_f++;if(mid)st.fp_mid++;if(!f&&!mid)st.fp_none++;const xb=N.lab.indexOf(b),pb=p[xb][0];const k=(ret(pb)?'PbRet':ret(p[pb][0])?'Gret':'Gtree')+(f?' f':'')+(mid?' mid':'');st.types[k]=(st.types[k]||0)+1;}}}
 console.log('n',n,JSON.stringify(st));}
