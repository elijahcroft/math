// one step of the D family: node dl.js g  -> D_g (3g+2 cubes needing g) from D_{g-1}, E_{g-1}, Z_{g-1}
const L=require('./lib.js'),fs=require('fs'),{addPieces}=require('./layers.js');
const g=+process.argv[2],rd=f=>JSON.parse(fs.readFileSync(f)).map(c=>L.canon(c));const t0=Date.now();
const st=fs.existsSync(`D${g}.part`)?JSON.parse(fs.readFileSync(`D${g}.part`)):{i:0,out:[]};
const jobs=[...rd(`D${g-1}.json`).map(k=>[k,3]),...rd(`E${g-1}.json`).map(k=>[k,4])];if(g===3)jobs.push(...rd('Z2.json').map(k=>[k,5]));
const out=new Set(st.out.map(c=>L.canon(c)));let i=st.i;
for(;i<jobs.length&&Date.now()-t0<80000;i++)addPieces(jobs[i][0],jobs[i][1],g,out);
const arr=[...out].map(L.fromKey);
if(i<jobs.length){fs.writeFileSync(`D${g}.part`,JSON.stringify({i,out:arr}));console.log('partial',i,'/',jobs.length,out.size);}
else{fs.writeFileSync(`D${g}.json`,JSON.stringify(arr));if(fs.existsSync(`D${g}.part`))fs.unlinkSync(`D${g}.part`);console.log(`D${g} done: ${3*g+2} cubes needing ${g}:`,out.size,'from',jobs.length,(Date.now()-t0)/1000);}
