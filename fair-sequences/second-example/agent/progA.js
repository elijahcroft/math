'use strict';
// PROGRAM A.  usage: node progA.js d1,d2,...  loose tight  [certificate prefix]
// Builds the (symmetry-reduced) state graph of the limit vector, removes states without infinite continuation,
// lists every strongly connected part with a cycle, and for the pair of limit groups (tight < loose) computes an
// integer potential phi on ALL explored states with
//      phi(v) <= phi(u) + K*w(u->v) - 1   for every move u->v,
// where w = (size of tight group) if the move plays the loose group, -(size of loose group) if it plays the tight group.
// Summing round a closed walk of length T:  K*W >= T, so W >= T/K > 0.
const fs = require('fs');
const { scc } = require('./lib.js'); const { build3 } = require('./lib3.js');
const d = process.argv[2].split(',').map(Number).sort((a, b) => a - b);
const tight = +process.argv[3], loose = +process.argv[4], K = +process.argv[5], pre = process.argv[6];
const Lmax = 196;
const g = build3(d, 8e6, Lmax);
console.log('limits', d.join(','), ' explored states', g.raw, ' moves', g.rawU.length, ' states with an infinite continuation', g.N);
const { comp } = scc(g); const by = new Map();
for (let e = 0; e < g.U.length; e++) { const cu = comp[g.U[e]]; if (cu === comp[g.V[e]]) { if (!by.has(cu)) by.set(cu, []); by.get(cu).push(e); } }
console.log('strongly connected parts with a cycle:', by.size);
// lift one cycle of each part to a word in the real symbols
let ci = 0; const words = [];
for (const es of by.values()) {
  const out = new Map(); for (const e of es) { if (!out.has(g.U[e])) out.set(g.U[e], []); out.get(g.U[e]).push(e); }
  const simple = [...out.values()].every(x => x.length === 1);
  const cnt = new Array(g.G).fill(0); for (const e of es) cnt[g.S[e]]++;
  console.log(' part', ++ci, 'states', out.size, 'moves', es.length, simple ? 'single cycle' : 'NOT a single cycle', 'copies per group', g.glim.map((l, i) => l + ':' + cnt[i]).join(' '));
  if (!simple) continue;
  // decode start state
  let u = es[0] === undefined ? -1 : g.U[es[0]]; let lo = g.keys[u][0];
  const age = []; for (let i = 0; i < g.n; i++) { const a = lo % d[i]; age.push(a); lo = (lo - a) / d[i]; }
  const ident = d.map((_, i) => i); // ident[pos] = real symbol at sorted position pos
  const word = []; const start = u; let steps = 0; const id0 = ident.slice();
  do {
    const e = out.get(u)[0]; const s = g.P[e], gi = g.S[e]; const sym = ident[s]; word.push(sym);
    for (let i = s; i < g.gstart[gi + 1] - 1; i++) ident[i] = ident[i + 1]; ident[g.gstart[gi + 1] - 1] = sym;
    u = g.V[e]; steps++;
  } while (!(u === start && ident.every((x, i) => x === id0[i])) && steps < 100000);
  words.push(word); console.log('  lifted word length', word.length);
  console.log('  ' + word.map(x => x + 1).join(' '));
}
// potential on all explored states (Bellman-Ford with a queue; terminates because no cycle is negative)
const ga = g.glim.indexOf(tight), gb = g.glim.indexOf(loose);
const N = g.raw, E = g.rawU.length; const w = new Int32Array(E);
for (let e = 0; e < E; e++) w[e] = K * (g.rawS[e] === gb ? g.gsize[ga] : g.rawS[e] === ga ? -g.gsize[gb] : 0) - 1;
const st = new Int32Array(N + 1); for (let e = 0; e < E; e++) st[g.rawU[e] + 1]++; for (let i = 0; i < N; i++) st[i + 1] += st[i];
const pos = st.slice(0, N), adj = new Int32Array(E); for (let e = 0; e < E; e++) adj[pos[g.rawU[e]]++] = e;
const phi = new Int32Array(N), inq = new Uint8Array(N).fill(1); let q = new Int32Array(N); for (let i = 0; i < N; i++) q[i] = i;
let cur = Array.from(q), relax = 0, rounds = 0;
while (cur.length) { const nxt = []; rounds++; if (rounds > 5 * N) { console.log('NEGATIVE CYCLE: no certificate'); process.exit(1); }
  for (const u of cur) inq[u] = 0;
  for (const u of cur) for (let p = st[u]; p < st[u + 1]; p++) { const e = adj[p], v = g.rawV[e], nd = phi[u] + w[e]; if (nd < phi[v]) { phi[v] = nd; relax++; if (!inq[v]) { inq[v] = 1; nxt.push(v); } } }
  cur = nxt; if (rounds > 200000) { console.log('no convergence'); process.exit(1); } }
let bad = 0, mn = 0; for (let e = 0; e < E; e++) if (phi[g.rawV[e]] > phi[g.rawU[e]] + w[e]) bad++; for (let i = 0; i < N; i++) if (phi[i] < mn) mn = phi[i];
console.log('potential found: K =', K, ' rounds', rounds, ' violated moves', bad, ' smallest value', mn);
if (pre) { fs.writeFileSync(pre + '_keys.f64', Buffer.from(new Float64Array(g.rawKeys).buffer)); fs.writeFileSync(pre + '_phi.i32', Buffer.from(phi.buffer));
  fs.writeFileSync(pre + '_words.json', JSON.stringify({ d, tight, loose, K, Lmax, words: words.map(wd => wd.map(x => x + 1)) })); console.log('certificate written:', pre + '_keys.f64', pre + '_phi.i32', pre + '_words.json'); }
