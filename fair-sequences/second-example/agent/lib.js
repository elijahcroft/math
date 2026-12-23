// State graph of a limit vector d: state = ages (time since last copy), age_i in 0..d_i-1.
// Step: choose symbol s; every other symbol must have age < d_i-1; then age_s=0, others +1.
'use strict';
function build(d, cap) {
  const n = d.length;
  const mul = new Array(n); let M = 1;
  for (let i = 0; i < n; i++) { mul[i] = M; M *= d[i]; }
  if (M > Number.MAX_SAFE_INTEGER) throw new Error('too big');
  const idx = new Map(); const keys = [];
  const add = k => { let v = idx.get(k); if (v === undefined) { v = keys.length; idx.set(k, v); keys.push(k); } return v; };
  add(0);
  const eu = [], ev = [], es = [];
  const age = new Array(n);
  for (let u = 0; u < keys.length; u++) {
    if (keys.length > cap) return null;
    let k = keys[u];
    let forced = -1, nf = 0, base = 0;
    for (let i = 0; i < n; i++) { age[i] = k % d[i]; k = (k - age[i]) / d[i]; if (age[i] === d[i] - 1) { forced = i; nf++; } base += (age[i] + 1) * mul[i]; }
    if (nf > 1) continue;
    for (let s = 0; s < n; s++) {
      if (nf === 1 && s !== forced) continue;
      const k2 = base - (age[s] + 1) * mul[s];
      const v = add(k2);
      eu.push(u); ev.push(v); es.push(s);
    }
  }
  // prune dead ends
  const N = keys.length, E = eu.length;
  const outdeg = new Int32Array(N);
  for (let e = 0; e < E; e++) outdeg[eu[e]]++;
  // reverse adjacency
  const rstart = new Int32Array(N + 1);
  for (let e = 0; e < E; e++) rstart[ev[e] + 1]++;
  for (let i = 0; i < N; i++) rstart[i + 1] += rstart[i];
  const rpos = rstart.slice(0, N), radj = new Int32Array(E);
  for (let e = 0; e < E; e++) radj[rpos[ev[e]]++] = e;
  const alive = new Uint8Array(N).fill(1);
  const stack = [];
  for (let i = 0; i < N; i++) if (outdeg[i] === 0) { alive[i] = 0; stack.push(i); }
  while (stack.length) {
    const v = stack.pop();
    for (let p = rstart[v]; p < rstart[v + 1]; p++) { const u = eu[radj[p]]; if (alive[u] && --outdeg[u] === 0) { alive[u] = 0; stack.push(u); } }
  }
  const nid = new Int32Array(N).fill(-1); let nn = 0; const nkeys = [];
  for (let i = 0; i < N; i++) if (alive[i]) { nid[i] = nn++; nkeys.push(keys[i]); }
  const U = [], V = [], S = [];
  for (let e = 0; e < E; e++) if (alive[eu[e]] && alive[ev[e]]) { U.push(nid[eu[e]]); V.push(nid[ev[e]]); S.push(es[e]); }
  return { n, d, N: nn, keys: nkeys, U, V, S, raw: N };
}
function adj(g) {
  const st = new Int32Array(g.N + 1), E = g.U.length;
  for (let e = 0; e < E; e++) st[g.U[e] + 1]++;
  for (let i = 0; i < g.N; i++) st[i + 1] += st[i];
  const pos = st.slice(0, g.N), a = new Int32Array(E);
  for (let e = 0; e < E; e++) a[pos[g.U[e]]++] = e;
  return { st, a };
}
function scc(g) { // iterative Tarjan; returns comp[] and count; 
  const { st, a } = adj(g); const N = g.N;
  const index = new Int32Array(N).fill(-1), low = new Int32Array(N), comp = new Int32Array(N).fill(-1), on = new Uint8Array(N);
  const stk = []; let ci = 0, c = 0;
  const ptr = new Int32Array(N);
  for (let r = 0; r < N; r++) {
    if (index[r] !== -1) continue;
    const call = [r]; index[r] = low[r] = ci++; stk.push(r); on[r] = 1; ptr[r] = st[r];
    while (call.length) {
      const u = call[call.length - 1];
      if (ptr[u] < st[u + 1]) {
        const v = g.V[a[ptr[u]++]];
        if (index[v] === -1) { index[v] = low[v] = ci++; stk.push(v); on[v] = 1; ptr[v] = st[v]; call.push(v); }
        else if (on[v] && index[v] < low[u]) low[u] = index[v];
      } else {
        call.pop();
        if (call.length) { const p = call[call.length - 1]; if (low[u] < low[p]) low[p] = low[u]; }
        if (low[u] === index[u]) { let w; do { w = stk.pop(); on[w] = 0; comp[w] = c; } while (w !== u); c++; }
      }
    }
  }
  return { comp, c };
}
// Is there a cycle (within edges where inC[e]) with sum w <= 0 ? w integer per edge. Returns potentials if none.
// Uses weights W = w*BIG - 1 and Bellman-Ford (queue) ; negative cycle <=> sum w <= 0 on a simple cycle.
function forced(N, U, V, w, BIG) {
  const E = U.length;
  const st = new Int32Array(N + 1);
  for (let e = 0; e < E; e++) st[U[e] + 1]++;
  for (let i = 0; i < N; i++) st[i + 1] += st[i];
  const pos = st.slice(0, N), a = new Int32Array(E);
  for (let e = 0; e < E; e++) a[pos[U[e]]++] = e;
  const dist = new Float64Array(N), inq = new Uint8Array(N).fill(1), pred = new Int32Array(N).fill(-1);
  const mark = new Int32Array(N); let stamp = 0;
  function predCycle() {
    for (let s = 0; s < N; s++) { if (mark[s]) continue; stamp++; let u = s;
      while (u !== -1 && mark[u] === 0) { mark[u] = stamp; u = pred[u]; }
      if (u !== -1 && mark[u] === stamp) { mark.fill(0); return true; } }
    mark.fill(0); return false;
  }
  let q = []; for (let i = 0; i < N; i++) q.push(i);
  let head = 0, pops = 0;
  while (head < q.length) {
    const u = q[head++]; inq[u] = 0;
    for (let p = st[u]; p < st[u + 1]; p++) {
      const e = a[p], v = V[e], nd = dist[u] + w[e] * BIG - 1;
      if (nd < dist[v]) { dist[v] = nd; pred[v] = u; if (!inq[v]) { inq[v] = 1; q.push(v); } }
    }
    if (++pops % N === 0) { if (predCycle()) return null; if (head > 1e6) { q = q.slice(head); head = 0; } }
  }
  return dist;
}
module.exports = { build, scc, forced, adj };
