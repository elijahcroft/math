// Separate check, written without the Java code. State = ages (slots since last copy, 0 = just placed), sorted inside each class of
// equal limits; ANY symbol may be placed next (no "most urgent first" rule), so every timetable is a path here.
// usage: node cert.js lo hi P Q d1 d2 ...   claim: on every closed walk  (mean count of limit-lo symbols) <= (P/Q) * (mean count of limit-hi symbols)
const [lo, hi, P, Q, ...d] = process.argv.slice(2).map(Number); const n = d.length;
const same = i => i > 0 && d[i] === d[i - 1];
const qlo = d.filter(x => x === lo).length, qhi = d.filter(x => x === hi).length;
const w = d.map(x => x === lo ? Q * qhi : x === hi ? -P * qlo : 0);
const idx = new Map(), S = []; const head = [0], to = [], sym = [];

function add(a) { const k = String.fromCharCode(...a); let t = idx.get(k); if (t === undefined) { t = S.length; idx.set(k, t); S.push(k); } return t; }
function fits(a) { // slots that may still pass before symbol i is due: d-1-a ; k-th smallest must be >= k
  const r = a.map((x, i) => d[i] - 1 - x).sort((x, y) => x - y); for (let k = 0; k < n; k++) if (r[k] < k) return false; return true; }
add(d.map(() => 0));
for (let q = 0; q < S.length; q++) { const a = Array.from(S[q], c => c.charCodeAt(0)); const seen = new Set();
  for (let s = 0; s < n; s++) { const b = a.map(x => x + 1); b[s] = 0; // sort inside classes
    for (let i = 0; i < n;) { let j = i; while (j < n && d[j] === d[i]) j++; if (j - i > 1) { const c = b.slice(i, j).sort((x, y) => x - y); for (let k = i; k < j; k++) b[k] = c[k - i]; } i = j; }
    if (!fits(b)) continue; const t = add(b); if (seen.has(t)) continue; seen.add(t); to.push(t); sym.push(s); }
  head.push(to.length); if (S.length > 9e6) { console.log('too many states'); process.exit(1); } }
const N = S.length; console.log('states reached', N, 'edges', to.length);
// remove states without a way on
const deg = new Int32Array(N), alive = new Uint8Array(N).fill(1); const inH = new Int32Array(N + 1); for (const t of to) inH[t + 1]++; for (let i = 0; i < N; i++) inH[i + 1] += inH[i]; const p = inH.slice(), src = new Int32Array(to.length);
for (let s = 0; s < N; s++) for (let e = head[s]; e < head[s + 1]; e++) { deg[s]++; src[p[to[e]]++] = s; }
const st = []; for (let s = 0; s < N; s++) if (!deg[s]) { alive[s] = 0; st.push(s); } while (st.length) { const s = st.pop(); for (let x = inH[s]; x < inH[s + 1]; x++) { const u = src[x]; if (alive[u] && --deg[u] === 0) { alive[u] = 0; st.push(u); } } }
let A = 0; for (const x of alive) A += x; console.log('states with an infinite future', A); if (!A) process.exit(0);
// potential phi >= 0 with phi(s) >= w + phi(t) on every edge s->t between states with an infinite future: then every closed walk has total w <= 0
const phi = new Int32Array(N); let ch = true, sweeps = 0; while (ch) { ch = false; sweeps++; for (let s = N - 1; s >= 0; s--) if (alive[s]) for (let e = head[s]; e < head[s + 1]; e++) if (alive[to[e]] && w[sym[e]] + phi[to[e]] > phi[s]) { phi[s] = w[sym[e]] + phi[to[e]]; ch = true; if (phi[s] > 1e8) { console.log('diverges: claim false'); process.exit(1); } } }
let edges = 0, bad = 0, mx = 0; for (let s = 0; s < N; s++) if (alive[s]) { if (phi[s] > mx) mx = phi[s]; for (let e = head[s]; e < head[s + 1]; e++) if (alive[to[e]]) { edges++; if (phi[s] < w[sym[e]] + phi[to[e]]) bad++; } }
console.log('potential: sweeps', sweeps, 'largest value', mx, 'edges checked', edges, 'edges violating', bad, '=> mean(' + lo + ') <= ' + P + '/' + Q + ' mean(' + hi + ') on every circular word');
