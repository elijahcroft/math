// Second program, written separately: integers only. Patroller = explicit walk; belief about his position is kept as integer weights.
function run(D,m){ const N=100n**BigInt(D+1), dl=N/100n, ep=1n; // probabilities times N
  const step={1:[[1,dl],[2,N-dl]],2:[[1,N-dl-ep],[2,dl],[3,ep]],3:[[4,N-dl-ep],[3,dl],[2,ep]],4:[[4,dl],[3,N-dl]]};
  let worst=[2,0,0], allAboveHalf=true;
  for(const node of [1,2,3,4]) for(let d=1;d<=D;d++){ let w=new Map([[node,1n]]);
    const go=()=>{const z=new Map();let hit=0n;for(const[a,x]of w)for(const[b,p]of step[a]){if(b===node)hit+=x*p;else z.set(b,(z.get(b)||0n)+x*p);}w=z;return hit;};
    for(let t=0;t<d;t++)go(); let tot=0n;for(const x of w.values())tot+=x; let left;
    for(let t=1;t<m;t++)go(); left=0n;for(const x of w.values())left+=x; const den=tot*N**BigInt(m-1), caught=den-left;
    if(2n*caught<=den)allAboveHalf=false; const f=Number(caught*10n**12n/den)/1e12; if(f<worst[0])worst=[f,node,d]; }
  console.log("D",D,"m",m,"value",worst[0],"worst node",worst[1],"delay",worst[2],"all attacks caught with prob > 1/2:",allAboveHalf); }
for(const D of [2,3,5,15,30]) for(const m of [2,3,6]) run(D,m);
