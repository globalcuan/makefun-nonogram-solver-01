import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const U = 0, F = 1, E = 2; // unknown, filled, empty

const ML = 128;
const sF = new Uint8Array(ML * ML), sB = new Uint8Array(ML * ML);
const sNF = new Int32Array(ML), sNE = new Int32Array(ML), sMark = new Int32Array(ML);
function solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
  const L = line.length, k = clue.length, W1 = L + 1, W2 = L + 2;
  const nf = sNF, ne = sNE, fwd = sF, bwd = sB;
  nf[0] = 0; ne[0] = 0;
  for (let i = 0; i < L; i++) { nf[i + 1] = nf[i] + (line[i] === F ? 1 : 0); ne[i + 1] = ne[i] + (line[i] === E ? 1 : 0); }
  for (let i = 0; i <= L; i++) fwd[i] = nf[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1]!;
    for (let i = 0; i <= L; i++) {
      let ok = i > 0 && fwd[j * W1 + i - 1] === 1 && line[i - 1] !== F;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && ne[i] - ne[s] === 0) ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W1 + s - 1] === 1;
      }
      fwd[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = nf[L] - nf[i] === 0 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j]!;
    for (let i = L; i >= 0; i--) {
      let ok = i < L && line[i] !== F && bwd[j * W2 + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && ne[e] - ne[i] === 0) ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  const mark = sMark;
  for (let i = 0; i <= L; i++) mark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    for (let s = 0; s + len <= L; s++) {
      if (ne[s + len] - ne[s] !== 0) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      mark[s]++; mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += mark[c];
    const canF = run > 0;
    let canE = false;
    if (line[c] !== F) for (let j = 0; j <= k && !canE; j++) canE = fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1;
    if (!canF && !canE) return false;
    out[c] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

interface Pz { w: number; h: number; rows: number[][]; cols: number[][] }

class Solver {
  p: Pz; ans = new Int8Array(0);
  lb = new Int8Array(0); lo = new Int8Array(0);
  nodes = 0; work = 0; nodeCap: number; workCap: number;
  constructor(p: Pz, nodeCap: number, workCap: number) {
    this.p = p; this.nodeCap = nodeCap; this.workCap = workCap;
    this.lb = new Int8Array(Math.max(p.w, p.h)); this.lo = new Int8Array(Math.max(p.w, p.h));
  }

  lineOk(line: Int8Array, clue: number[]): boolean {
    let j = 0, run = 0;
    for (let i = 0; i <= line.length; i++) {
      if (i < line.length && line[i] === F) run++;
      else if (run > 0) { if (clue[j++] !== run) return false; run = 0; }
    }
    return j === clue.length;
  }

  prop(g: Int8Array, dRow: Uint8Array, dCol: Uint8Array): number {
    const { w, h, rows, cols } = this.p, lb = this.lb, lo = this.lo;
    for (;;) {
      let any = false;
      for (let y = 0; y < h; y++) {
        if (!dRow[y]) continue; dRow[y] = 0; any = true;
        let un = 0;
        for (let x = 0; x < w; x++) { const v = g[y * w + x]!; lb[x] = v; if (v === U) un++; }
        if (!un) { if (!this.lineOk(lb.subarray(0, w), rows[y]!)) return 1; continue; }
        if (++this.work > this.workCap) return 0;
        if (!solveLine(lb.subarray(0, w), rows[y]!, lo)) return 1;
        for (let x = 0; x < w; x++) if (lo[x] !== lb[x]) { g[y * w + x] = lo[x]!; dCol[x] = 1; }
      }
      for (let x = 0; x < w; x++) {
        if (!dCol[x]) continue; dCol[x] = 0; any = true;
        let un = 0;
        for (let y = 0; y < h; y++) { const v = g[y * w + x]!; lb[y] = v; if (v === U) un++; }
        if (!un) { if (!this.lineOk(lb.subarray(0, h), cols[x]!)) return 1; continue; }
        if (++this.work > this.workCap) return 0;
        if (!solveLine(lb.subarray(0, h), cols[x]!, lo)) return 1;
        for (let y = 0; y < h; y++) if (lo[y] !== lb[y]) { g[y * w + x] = lo[y]!; dRow[y] = 1; }
      }
      if (!any) break;
    }
    for (let i = 0; i < g.length; i++) if (g[i] === U) return 0;
    return 2;
  }

  aA = new Float64Array(ML * ML); aB = new Float64Array(ML * ML);
  pf = new Float64Array(ML); zf = new Int32Array(ML);
  lineMarginal(line: Int8Array, clue: number[], wF: Float64Array, wE: Float64Array, marg: Float64Array): number {
    const L = line.length, k = clue.length, W1 = L + 1, W2 = L + 2;
    const A = this.aA, B = this.aB, pf = this.pf, zf = this.zf;
    pf[0] = 1; zf[0] = 0;
    for (let i = 0; i < L; i++) { pf[i + 1] = pf[i]! * (wF[i] === 0 ? 1 : wF[i]!); zf[i + 1] = zf[i]! + (wF[i] === 0 ? 1 : 0); }
    const prodF = (s: number, e: number) => (zf[e]! - zf[s]! > 0 ? 0 : pf[e]! / pf[s]!);
    A[0] = 1;
    for (let i = 1; i <= L; i++) A[i] = A[i - 1]! * wE[i - 1]!;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      for (let i = 0; i <= L; i++) {
        let v = i > 0 ? A[j * W1 + i - 1]! * wE[i - 1]! : 0;
        const s = i - len;
        if (s >= 0) {
          const left = j === 1 ? A[s]! : s >= 1 ? A[(j - 1) * W1 + s - 1]! * wE[s - 1]! : 0;
          if (left !== 0) v += left * prodF(s, i);
        }
        A[j * W1 + i] = v;
      }
    }
    const Z = A[k * W1 + L]!;
    if (Z === 0) return 0;
    B[k * W2 + L] = 1;
    for (let i = L - 1; i >= 0; i--) B[k * W2 + i] = B[k * W2 + i + 1]! * wE[i]!;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!;
      for (let i = L; i >= 0; i--) {
        let v = i < L ? B[j * W2 + i + 1]! * wE[i]! : 0;
        const e = i + len;
        if (e <= L) {
          const right = j === k - 1 ? B[k * W2 + e]! : e < L ? wE[e]! * B[(j + 1) * W2 + e + 1]! : 0;
          if (right !== 0) v += prodF(i, e) * right;
        }
        B[j * W2 + i] = v;
      }
    }
    marg.fill(0);
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= L; s++) {
        const left = j === 0 ? A[s]! : s >= 1 ? A[j * W1 + s - 1]! * wE[s - 1]! : 0;
        if (left === 0) continue;
        const e = s + len;
        const right = j === k - 1 ? B[k * W2 + e]! : e < L ? wE[e]! * B[(j + 1) * W2 + e + 1]! : 0;
        if (right === 0) continue;
        const wgt = (left * prodF(s, e) * right) / Z;
        if (wgt === 0) continue;
        for (let c = s; c < e; c++) marg[c] = marg[c]! + wgt;
      }
    }
    return Z;
  }

  mr = new Float64Array(0); mc = new Float64Array(0); bel = new Float64Array(0); warm = false; bpCalls = 0; jitter = 0; lastBest: Int8Array | null = null; lastBestE = Infinity;
  bp(g: Int8Array, sweeps: number): Float64Array | null {
    const { w, h, rows, cols } = this.p;
    const n = w * h;
    if (this.mr.length !== n) { this.mr = new Float64Array(n).fill(0.5); this.mc = new Float64Array(n).fill(0.5); this.bel = new Float64Array(n); }
    const mr = this.mr, mc = this.mc;
    if (!this.warm) {
      mr.fill(0.5); mc.fill(0.5);
      if (this.jitter > 0) {
        let s = this.jitter;
        for (let c = 0; c < mr.length; c++) {
          s = (s * 1103515245 + 12345) & 0x7fffffff;
          mr[c] = 0.5 + ((s / 0x7fffffff) - 0.5) * 0.24;
          s = (s * 1103515245 + 12345) & 0x7fffffff;
          mc[c] = 0.5 + ((s / 0x7fffffff) - 0.5) * 0.24;
        }
      }
    }
    const wF = new Float64Array(Math.max(w, h)), wE = new Float64Array(Math.max(w, h)), marg = new Float64Array(Math.max(w, h));
    const line = new Int8Array(Math.max(w, h));
    const clamp = (v: number) => Math.min(1 - 1e-4, Math.max(1e-4, v));
    for (let sw = 0; sw < sweeps; sw++) {
      let delta = 0;
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
          const c = y * w + x, gv = g[c]!;
          line[x] = gv;
          if (gv === F) { wF[x] = 1; wE[x] = 0; } else if (gv === E) { wF[x] = 0; wE[x] = 1; }
          else { wF[x] = mc[c]!; wE[x] = 1 - mc[c]!; }
        }
        this.work++;
        if (this.lineMarginal(line.subarray(0, w), rows[y]!, wF, wE, marg) === 0) return null;
        for (let x = 0; x < w; x++) {
          const c = y * w + x;
          if (g[c] !== U) continue;
          const inF = mc[c]!, inE = 1 - inF;
          const mF = marg[x]! / inF, mE = (1 - marg[x]!) / inE;
          const p = clamp(mF / (mF + mE));
          const o = (p / (1 - p)) * (mr[c]! / (1 - mr[c]!));
          const nv = clamp(Math.sqrt(o) / (1 + Math.sqrt(o)));
          delta = Math.max(delta, Math.abs(nv - mr[c]!));
          mr[c] = nv;
        }
      }
      for (let x = 0; x < w; x++) {
        for (let y = 0; y < h; y++) {
          const c = y * w + x, gv = g[c]!;
          line[y] = gv;
          if (gv === F) { wF[y] = 1; wE[y] = 0; } else if (gv === E) { wF[y] = 0; wE[y] = 1; }
          else { wF[y] = mr[c]!; wE[y] = 1 - mr[c]!; }
        }
        this.work++;
        if (this.lineMarginal(line.subarray(0, h), cols[x]!, wF, wE, marg) === 0) return null;
        for (let y = 0; y < h; y++) {
          const c = y * w + x;
          if (g[c] !== U) continue;
          const inF = mr[c]!, inE = 1 - inF;
          const mF = marg[y]! / inF, mE = (1 - marg[y]!) / inE;
          const p = clamp(mF / (mF + mE));
          const o = (p / (1 - p)) * (mc[c]! / (1 - mc[c]!));
          const nv = clamp(Math.sqrt(o) / (1 + Math.sqrt(o)));
          delta = Math.max(delta, Math.abs(nv - mc[c]!));
          mc[c] = nv;
        }
      }
      if (delta < 1e-3) break;
    }
    const bel = this.bel;
    for (let c = 0; c < n; c++) {
      if (g[c] === F) bel[c] = 1;
      else if (g[c] === E) bel[c] = 0;
      else { const a = mr[c]! * mc[c]!, b = (1 - mr[c]!) * (1 - mc[c]!); bel[c] = a / (a + b); }
    }
    return bel;
  }

  trial(g: Int8Array, cell: number, v: number): [Int8Array, number] {
    const { w, h } = this.p;
    const tg = g.slice(); tg[cell] = v;
    const dR = new Uint8Array(h), dC = new Uint8Array(w);
    dR[(cell / w) | 0] = 1; dC[cell % w] = 1;
    return [tg, this.prop(tg, dR, dC)];
  }

  probeAll(g: Int8Array): number {
    const { w, h } = this.p;
    for (let pass = 0; pass < 40; pass++) {
      let progress = false;
      for (let cell = 0; cell < g.length; cell++) {
        if (g[cell] !== U) continue;
        if (this.work > this.workCap) return 0;
        const [tF, sF] = this.trial(g, cell, F);
        if (sF === 2) { g.set(tF); return 2; }
        if (sF === 1) {
          const [tE, sE] = this.trial(g, cell, E);
          if (sE === 1) return 1;
          if (sE === 2) { g.set(tE); return 2; }
          g.set(tE); progress = true; continue;
        }
        const [tE, sE] = this.trial(g, cell, E);
        if (sE === 2) { g.set(tE); return 2; }
        if (sE === 1) { g.set(tF); progress = true; continue; }
        const dR = new Uint8Array(h), dC = new Uint8Array(w);
        let agreed = false;
        for (let c = 0; c < g.length; c++) {
          if (g[c] === U && tF[c] !== U && tF[c] === tE[c]) { g[c] = tF[c]!; dR[(c / w) | 0] = 1; dC[c % w] = 1; agreed = true; }
        }
        if (agreed) {
          const st = this.prop(g, dR, dC);
          if (st !== 0) return st;
          progress = true;
        }
      }
      if (!progress) return 0;
    }
    return 0;
  }

  branchCell(g: Int8Array): number {
    const { w, h } = this.p;
    let best = -1, bestN = Infinity;
    for (let y = 0; y < h; y++) {
      let n = 0, first = -1;
      for (let x = 0; x < w; x++) if (g[y * w + x] === U) { n++; if (first < 0) first = y * w + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    for (let x = 0; x < w; x++) {
      let n = 0, first = -1;
      for (let y = 0; y < h; y++) if (g[y * w + x] === U) { n++; if (first < 0) first = y * w + x; }
      if (n > 0 && n < bestN) { bestN = n; best = first; }
    }
    return best;
  }

  search(g: Int8Array, dR: Uint8Array, dC: Uint8Array): boolean {
    const { w, h } = this.p;
    const st = this.prop(g, dR, dC);
    if (st === 1) return false;
    if (st === 2) { this.ans = g; return true; }
    if (++this.nodes > this.nodeCap || this.work > this.workCap) return false;
    const ps = this.probeAll(g);
    if (ps === 1) return false;
    if (ps === 2) { this.ans = g; return true; }
    if (this.work > this.workCap) return false;
    const cell = this.branchCell(g);
    if (cell < 0) return false;
    for (const v of [F, E]) {
      const ng = g.slice(); ng[cell] = v;
      const nR = new Uint8Array(h), nC = new Uint8Array(w);
      nR[(cell / w) | 0] = 1; nC[cell % w] = 1;
      if (this.search(ng, nR, nC)) return true;
      if (this.nodes > this.nodeCap || this.work > this.workCap) return false;
    }
    return false;
  }

  verifyAll(g: Int8Array): boolean {
    const { w, h, rows, cols } = this.p;
    for (let y = 0; y < h; y++) if (!this.lineOk(g.subarray(y * w, (y + 1) * w), rows[y]!)) return false;
    const col = new Int8Array(h);
    for (let x = 0; x < w; x++) { for (let y = 0; y < h; y++) col[y] = g[y * w + x]!; if (!this.lineOk(col, cols[x]!)) return false; }
    return true;
  }

  decSolve(g: Int8Array): Int8Array | null {
    const { w, h } = this.p;
    const st = this.prop(g, new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
    if (st === 2) return g;
    if (st === 1) return null;
    let un = 0;
    for (let c = 0; c < g.length; c++) if (g[c] === U) un++;
    if (un <= 350) {
      const saveN = this.nodeCap, saveW = this.workCap;
      this.nodeCap = this.nodes + 3000; this.workCap = Math.min(this.workCap, this.work + 150000);
      const ok = this.search(g.slice(), new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
      this.nodeCap = saveN; this.workCap = saveW;
      return ok ? this.ans : null;
    }
    if (this.bpCalls > 140 || this.work > this.workCap) return null;
    this.bpCalls++;
    const bel = this.bp(g, 40);
    if (!bel) return null;
    this.warm = true;
    const full = g.slice();
    for (let c = 0; c < full.length; c++) if (full[c] === U) full[c] = bel[c]! > 0.5 ? F : E;
    if (this.verifyAll(full)) return full;
    const cand: [number, number][] = [];
    for (let c = 0; c < g.length; c++) if (g[c] === U) cand.push([Math.abs(bel[c]! - 0.5), c]);
    cand.sort((a, b) => b[0] - a[0]);
    const batch: number[] = [];
    for (const [conf, c] of cand) { if (conf < 0.49 || batch.length >= 500) break; batch.push(c); }
    if (batch.length) {
      const ng = g.slice();
      for (const c of batch) ng[c] = bel[c]! > 0.5 ? F : E;
      const r = this.decSolve(ng);
      if (r) return r;
      if (this.bpCalls > 140 || this.work > this.workCap) return null;
    }
    const cell = cand[0]![1];
    const order = bel[cell]! > 0.5 ? [F, E] : [E, F];
    for (const v of order) {
      const bg = g.slice(); bg[cell] = v;
      const r = this.decSolve(bg);
      if (r) return r;
      if (this.bpCalls > 140 || this.work > this.workCap) return null;
    }
    return null;
  }

  leE = new Int32Array(ML + 1); leF = new Int32Array(ML + 1); leA = new Int32Array(ML + 1); leB = new Int32Array(ML + 1);
  lineEnergy(line: Int8Array, clue: number[]): number {
    const L = line.length, k = clue.length;
    const pE = this.leE, pF = this.leF;
    pE[0] = 0; pF[0] = 0;
    for (let i = 0; i < L; i++) { const v = line[i]; pE[i + 1] = pE[i]! + (v === F ? 1 : 0); pF[i + 1] = pF[i]! + (v === E ? 1 : 0); }
    let prev = this.leA, cur = this.leB;
    for (let i = 0; i <= L; i++) prev[i] = pE[i]!;
    const INF = 1e9;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      cur[0] = INF;
      for (let i = 1; i <= L; i++) cur[i] = INF;
      for (let i = 0; i <= L; i++) {
        if (i > 0) { const a = cur[i - 1]! + (line[i - 1] === F ? 1 : 0); if (a < cur[i]!) cur[i] = a; }
        if (i >= len) {
          const s = i - len;
          const base = j === 1 ? pE[s]! : (s >= 1 ? prev[s - 1]! + (line[s - 1] === F ? 1 : 0) : INF);
          if (base < INF) { const cand = base + (pF[i]! - pF[s]!); if (cand < cur[i]!) cur[i] = cand; }
        }
      }
      const t = prev; prev = cur; cur = t;
    }
    return prev[L]!;
  }

  fdT = new Int32Array((ML + 1) * (ML + 1)); bdT = new Int32Array((ML + 1) * (ML + 1));
  lineFlip(line: Int8Array, clue: number[], costF: Int32Array, costE: Int32Array): number {
    const L = line.length, k = clue.length, W = ML + 1, INF = 1e9;
    const pE = this.leE, pF = this.leF;
    pE[0] = 0; pF[0] = 0;
    for (let i = 0; i < L; i++) { const v = line[i]; pE[i + 1] = pE[i]! + (v === F ? 1 : 0); pF[i + 1] = pF[i]! + (v === E ? 1 : 0); }
    const FD = this.fdT, BD = this.bdT;
    for (let i = 0; i <= L; i++) FD[i] = pE[i]!;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!, base = j * W;
      FD[base] = INF;
      for (let i = 1; i <= L; i++) {
        let best = FD[base + i - 1]! + (line[i - 1] === F ? 1 : 0);
        if (i >= len) {
          const s = i - len;
          const b = j === 1 ? pE[s]! : (s >= 1 ? FD[(j - 1) * W + s - 1]! + (line[s - 1] === F ? 1 : 0) : INF);
          if (b < INF) { const cand = b + (pF[i]! - pF[s]!); if (cand < best) best = cand; }
        }
        FD[base + i] = best;
      }
    }
    for (let i = 0; i <= L; i++) BD[k * W + i] = pE[L]! - pE[i]!;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!, base = j * W;
      BD[base + L] = j === k ? pE[L]! - pE[L]! : INF;
      for (let i = L - 1; i >= 0; i--) {
        let best = BD[base + i + 1]! + (line[i] === F ? 1 : 0);
        if (i + len <= L) {
          const e = i + len;
          const after = j === k - 1 ? (pE[L]! - pE[e]!) : (e < L ? (line[e] === F ? 1 : 0) + BD[(j + 1) * W + e + 1]! : INF);
          if (after < INF) { const cand = (pF[e]! - pF[i]!) + after; if (cand < best) best = cand; }
        }
        BD[base + i] = best;
      }
    }
    const energy = FD[k * W + L]!;
    for (let i = 0; i < L; i++) {
      let bE = INF;
      for (let j = 0; j <= k; j++) {
        const pre = FD[j * W + i]!;
        const post = BD[j * W + i + 1]!;
        if (pre < INF && post < INF) { const cand = pre + (line[i] === F ? 1 : 0) + post; if (cand < bE) bE = cand; }
      }
      costE[i] = bE;
      let bF = INF;
      for (let j = 0; j < k; j++) {
        const len = clue[j]!;
        for (let s = Math.max(0, i - len + 1); s <= i && s + len <= L; s++) {
          const pre = j === 0 ? pE[s]! : (s >= 1 ? FD[j * W + s - 1]! + (line[s - 1] === F ? 1 : 0) : INF);
          if (pre >= INF) continue;
          const e = s + len;
          const after = j === k - 1 ? (pE[L]! - pE[e]!) : (e < L ? (line[e] === F ? 1 : 0) + BD[(j + 1) * W + e + 1]! : INF);
          if (after >= INF) continue;
          const cand = pre + (pF[e]! - pF[s]!) + after;
          if (cand < bF) bF = cand;
        }
      }
      costF[i] = bF;
    }
    return energy;
  }

  lfF = new Int32Array(ML + 1); lfE = new Int32Array(ML + 1);
  repair(full: Int8Array, free: Uint8Array, seed: number, stepCap: number): Int8Array | null {
    const { w, h, rows, cols } = this.p;
    const g = full.slice();
    const rowE = new Float64Array(h), colE = new Float64Array(w);
    const line = new Int8Array(Math.max(w, h));
    let total = 0;
    for (let y = 0; y < h; y++) { rowE[y] = this.lineEnergy(g.subarray(y * w, (y + 1) * w), rows[y]!); total += rowE[y]!; }
    for (let x = 0; x < w; x++) { for (let y = 0; y < h; y++) line[y] = g[y * w + x]!; colE[x] = this.lineEnergy(line.subarray(0, h), cols[x]!); total += colE[x]!; }
    let s = seed >>> 0;
    const rnd = () => (s = (s * 1103515245 + 12345) & 0x7fffffff) / 0x7fffffff;
    let best = total, stale = 0;
    const bestG = g.slice();
    this.lastBest = g.slice(); this.lastBestE = total;
    const cF = this.lfF, cE = this.lfE;
    for (let step = 0; step < stepCap; step++) {
      if (total === 0) return this.verifyAll(g) ? g : null;
      let isRow = rnd() < 0.5, li = -1;
      for (let t = 0; t < 10 && li < 0; t++) {
        if (isRow) { const y = (rnd() * h) | 0; if (rowE[y]! > 0) li = y; } else { const x = (rnd() * w) | 0; if (colE[x]! > 0) li = x; }
        if (li < 0) isRow = !isRow;
      }
      if (li < 0) {
        for (let y = 0; y < h && li < 0; y++) if (rowE[y]! > 0) { li = y; isRow = true; }
        for (let x = 0; x < w && li < 0; x++) if (colE[x]! > 0) { li = x; isRow = false; }
        if (li < 0) return null;
      }
      const n = isRow ? w : h;
      const clue = isRow ? rows[li]! : cols[li]!;
      if (isRow) { for (let i = 0; i < n; i++) line[i] = g[li * w + i]!; } else { for (let i = 0; i < n; i++) line[i] = g[i * w + li]!; }
      const eLine = this.lineFlip(line.subarray(0, n), clue, cF, cE);
      const cand: [number, number][] = [];
      for (let i = 0; i < n; i++) {
        const c = isRow ? li * w + i : i * w + li;
        if (!free[c]) continue;
        const forced = line[i] === F ? cE[i]! : cF[i]!;
        if (forced >= 1e9) continue;
        cand.push([forced - 1 - eLine, c]);
      }
      cand.sort((a, b) => a[0] - b[0]);
      let bestCell = -1, bestDelta = Infinity;
      for (let t = 0; t < Math.min(3, cand.length); t++) {
        const [dLine, c] = cand[t]!;
        const y = (c / w) | 0, x = c % w;
        const oldOther = isRow ? colE[x]! : rowE[y]!;
        g[c] = g[c] === F ? E : F;
        let newOther: number;
        if (isRow) { for (let yy = 0; yy < h; yy++) line[yy] = g[yy * w + x]!; newOther = this.lineEnergy(line.subarray(0, h), cols[x]!); }
        else { newOther = this.lineEnergy(g.subarray(y * w, (y + 1) * w), rows[y]!); }
        g[c] = g[c] === F ? E : F;
        const dTot = dLine + (newOther - oldOther);
        if (dTot < bestDelta) { bestDelta = dTot; bestCell = c; }
      }
      if (bestCell < 0) { stale++; continue; }
      if (true) { // classic min-conflicts: always move to the best neighbour
        const y = (bestCell / w) | 0, x = bestCell % w;
        g[bestCell] = g[bestCell] === F ? E : F;
        rowE[y] = this.lineEnergy(g.subarray(y * w, (y + 1) * w), rows[y]!);
        for (let yy = 0; yy < h; yy++) line[yy] = g[yy * w + x]!;
        colE[x] = this.lineEnergy(line.subarray(0, h), cols[x]!);
        total += bestDelta;
        if (total < best) { best = total; stale = 0; bestG.set(g); this.lastBest = bestG.slice(); this.lastBestE = best; } else stale++;
      } else stale++;
      if (stale > 4000) {
        g.set(bestG);
        for (let k = 0; k < 40; k++) { const c = (rnd() * g.length) | 0; if (free[c]) g[c] = g[c] === F ? E : F; }
        total = 0;
        for (let y = 0; y < h; y++) { rowE[y] = this.lineEnergy(g.subarray(y * w, (y + 1) * w), rows[y]!); total += rowE[y]!; }
        for (let x = 0; x < w; x++) { for (let y = 0; y < h; y++) line[y] = g[y * w + x]!; colE[x] = this.lineEnergy(line.subarray(0, h), cols[x]!); total += colE[x]!; }
        if (total < best) { best = total; bestG.set(g); }
        stale = 0;
      }
      this.work += 15;
      if (this.work > this.workCap) return null;
    }
    return total === 0 && this.verifyAll(g) ? g : null;
  }

  ladder(base: Int8Array, bel: Float64Array): Int8Array | null {
    const { w, h } = this.p;
    for (const thr of [0.4, 0.44, 0.47, 0.49, 0.499]) {
      const g = base.slice();
      for (let c = 0; c < g.length; c++) if (g[c] === U && Math.abs(bel[c]! - 0.5) >= thr) g[c] = bel[c]! > 0.5 ? F : E;
      const stg = this.prop(g, new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
      if (stg === 2) return g;
      if (stg === 0) {
        let un = 0;
        for (let c = 0; c < g.length; c++) if (g[c] === U) un++;
        if (un <= 900) {
          const saveN = this.nodeCap, saveW = this.workCap;
          this.nodeCap = this.nodes + 4000; this.workCap = Math.min(saveW, this.work + 120000);
          const ok = this.search(g.slice(), new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
          this.nodeCap = saveN; this.workCap = saveW;
          if (ok) return this.ans;
        }
      }
      if (this.work > this.workCap) return null;
    }
    return null;
  }

  solve(): Int8Array {
    const { w, h } = this.p;
    const base = new Int8Array(w * h);
    const st = this.prop(base, new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
    if (st === 2) return base;
    if (st === 0) {
      const free = new Uint8Array(w * h);
      for (let c = 0; c < free.length; c++) free[c] = base[c] === U ? 1 : 0;
      const B = this.workCap, w0 = this.work, span = B - w0;
      this.workCap = w0 + Math.floor(span * 0.55);
      this.warm = false; this.jitter = 0;
      let r = this.decSolve(base.slice());
      this.workCap = B;
      if (r) return r;
      this.workCap = w0 + Math.floor(span * 0.78);
      this.warm = false; this.jitter = 0;
      const bel = this.bp(base, 60);
      let full: Int8Array | null = null;
      if (bel) {
        this.warm = true;
        full = base.slice();
        for (let c = 0; c < full.length; c++) if (full[c] === U) full[c] = bel[c]! > 0.5 ? F : E;
        if (this.verifyAll(full)) return full;
        const r2 = this.ladder(base, bel);
        if (r2) return r2;
      }
      this.workCap = w0 + Math.floor(span * 0.92);
      if (bel && full) {
        const rr = this.repair(full, free, (w * 911 + h * 37) >>> 0, 40000);
        if (rr) return rr;
        if (this.lastBest && this.lastBestE <= 250 && this.work <= this.workCap) {
          const lb = this.lastBest;
          for (let c = 0; c < lb.length; c++) { const v = lb[c] === F ? 0.93 : 0.07; this.mr[c] = v; this.mc[c] = v; }
          this.warm = true;
          const bel2 = this.bp(base, 40);
          if (bel2) {
            const full2 = base.slice();
            for (let c = 0; c < full2.length; c++) if (full2[c] === U) full2[c] = bel2[c]! > 0.5 ? F : E;
            if (this.verifyAll(full2)) return full2;
            const r3 = this.ladder(base, bel2);
            if (r3) return r3;
          }
        }
      }
      this.workCap = B;
      this.warm = false; this.jitter = (7919 + w * 131 + h) >>> 0; this.bpCalls = 0;
      r = this.decSolve(base.slice());
      if (r) return r;
    }
    const g2 = new Int8Array(w * h);
    if (this.search(g2, new Uint8Array(h).fill(1), new Uint8Array(w).fill(1))) return this.ans;
    const pg = new Int8Array(w * h);
    this.prop(pg, new Uint8Array(h).fill(1), new Uint8Array(w).fill(1));
    return pg;
  }
}

function parse(text: string): Pz {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0]!.trim().split(' ').map(Number) as [number, number];
  const clue = (s: string) => { const t = s.trim(); return t === '0' || t === '' ? [] : t.split(' ').map(Number); };
  const rows: number[][] = [], cols: number[][] = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]!));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]!));
  return { w, h, rows, cols };
}

let spentTotal = 0;
for (const ent of readdirSync(IN, { withFileTypes: true })) {
  if (!ent.isDirectory()) continue;
  const id = ent.name;
  const p = parse(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  const s = new Solver(p, 200000, Math.min(300000, Math.max(20000, 1600000 - spentTotal)));
  const g = s.solve();
  spentTotal += s.work;
  const out: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += g[y * p.w + x] === F ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), out.join('\n') + '\n');
}
