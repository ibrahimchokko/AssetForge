/* Asset Forge: clay sculpting engine.
   A sculpt is plain data: parts made of strokes. Strokes in one part melt together, parts sit against each other.
   The engine turns it into a dense mesh, then into a game-ready one: fewer triangles, unwrapped, with the fine
   detail baked into colour, normal, roughness, metal, shadow and glow textures. No dependencies.

   sculpt = { name, parts: [part], dirt, wear, moss, fade }
   part   = { name, strokes: [stroke], detail, mirror, + any stroke default such as color, rough, metal, blend }
   stroke = one shape + how it is used
     shape   ball:[x,y,z] r | box:[x,y,z] size round taper | cyl:[x,y,z] r r2 h round sides | ring:[x,y,z] R r (or r:[w,h])
             path:[[x,y,z],...] r:[...] flat:[side,up] up:[x,y,z] | lathe:[[r,y],...] at sides | cut:[[x,y],...] depth round edge at
     place   rot:[x,y,z] degrees, mirror, copies:{n, axis, angle} or {n, step:[x,y,z]}
     use     op: add | carve | keep | layer | groove | paint,  blend, thick
     extras  shell, slice:[[nx,ny,nz,d]], detail:[...]
     look    color, color2, vary, rough, metal, glow
   detail  = { type, scale, amount, axis, tint, tintAmount, tintRough, tintGlow, ... }  see DETAIL below. */
(function (root, make) { const api = make(); api.source = "(" + make + ")()"; if (typeof module === "object" && module.exports) module.exports = api; else root.Sculpt = api; })(typeof self !== "undefined" ? self : this, function () {
"use strict";
const { min, max, abs, sqrt, sin, cos, floor, atan2, PI, hypot } = Math, TAU = PI * 2, BIG = 1e6;
const clamp = (v, a, b) => v < a ? a : v > b ? b : v, mix = (a, b, t) => a + (b - a) * t;
const step = (a, b, x) => { const t = clamp((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); };
const num = (v, d) => typeof v === "number" && isFinite(v) ? v : d;

/* ---- noise ---- */
const PERM = new Uint8Array(512), RND = new Float32Array(256);
{ let s = 1337; const r = () => (s = Math.imul(s ^ s >>> 15, 2246822519) + 0x9e3779b9 | 0, ((s ^ s >>> 13) >>> 0) / 4294967296), p = Array.from({ length: 256 }, (_, i) => i);
  for (let i = 255; i > 0; i--) { const j = floor(r() * (i + 1)); [p[i], p[j]] = [p[j], p[i]]; } for (let i = 0; i < 512; i++) PERM[i] = p[i & 255]; for (let i = 0; i < 256; i++) RND[i] = r(); }
const grad = (h, x, y, z) => { h &= 15; const u = h < 8 ? x : y, v = h < 4 ? y : h === 12 || h === 14 ? x : z; return ((h & 1) ? -u : u) + ((h & 2) ? -v : v); };
function noise(x, y, z) {
  const X0 = floor(x), Y0 = floor(y), Z0 = floor(z); x -= X0; y -= Y0; z -= Z0; const X = X0 & 255, Y = Y0 & 255, Z = Z0 & 255;
  const u = x * x * x * (x * (x * 6 - 15) + 10), v = y * y * y * (y * (y * 6 - 15) + 10), w = z * z * z * (z * (z * 6 - 15) + 10);
  const A = PERM[X] + Y, AA = PERM[A] + Z, AB = PERM[A + 1] + Z, B = PERM[X + 1] + Y, BA = PERM[B] + Z, BB = PERM[B + 1] + Z;
  const l = (a, b, t) => a + (b - a) * t;
  return l(l(l(grad(PERM[AA], x, y, z), grad(PERM[BA], x - 1, y, z), u), l(grad(PERM[AB], x, y - 1, z), grad(PERM[BB], x - 1, y - 1, z), u), v),
    l(l(grad(PERM[AA + 1], x, y, z - 1), grad(PERM[BA + 1], x - 1, y, z - 1), u), l(grad(PERM[AB + 1], x, y - 1, z - 1), grad(PERM[BB + 1], x - 1, y - 1, z - 1), u), v), w);
}
function fbm(x, y, z, o) { let s = 0, a = .5, n = 0; for (let i = 0; i < o; i++) { s += a * noise(x, y, z); n += a; a *= .5; x = x * 2.03 + 7.1; y = y * 2.03 + 3.7; z = z * 2.03 + 1.9; } return s / n * 1.5; }
let C1 = 0, C2 = 0, CID = 0; // nearest and second nearest cell centre, and which cell it was
function cell(x, y, z) {
  const X = floor(x), Y = floor(y), Z = floor(z); C1 = C2 = 9;
  for (let k = -1; k < 2; k++) for (let j = -1; j < 2; j++) for (let i = -1; i < 2; i++) {
    const h = PERM[PERM[PERM[X + i & 255] + (Y + j & 255) & 511] + (Z + k & 255) & 511], a = X + i + RND[h] - x, b = Y + j + RND[h * 7 + 31 & 255] - y, c = Z + k + RND[h * 13 + 97 & 255] - z, d = a * a + b * b + c * c;
    if (d < C1) { C2 = C1; C1 = d; CID = RND[h * 5 + 11 & 255]; } else if (d < C2) C2 = d;
  }
  C1 = sqrt(C1); C2 = sqrt(C2);
}

/* ---- surface detail: each returns how far the surface moves out, from -1 to 1. MASK says where its tint goes. ---- */
let MASK = 0, ALONG = 0, SHADE = 0; // SHADE is a random light or dark step for one plank, brick or tile
const pick = (a, x, y, z) => a === "x" ? x : a === "z" ? z : y;
function wall(q, x, y, z) { // two coordinates on the face of a box-like thing
  if (q.axis === "x") return [z, y]; if (q.axis === "y") return [x, z]; if (q.axis === "z") return [x, y]; if (q.axis === "round") return [atan2(z, x) * num(q.radius, .5), y];
  const h = q.half || [1, 1, 1], a = abs(x) / h[0], b = abs(y) / h[1], c = abs(z) / h[2]; return a >= b && a >= c ? [z, y] : b >= c ? [x, z] : [x, y];
}
const DETAIL = {
  noise(q, x, y, z) { const v = fbm(x, y, z, q.octaves || 4); MASK = clamp(.5 + v, 0, 1); return v; },
  ridges(q, x, y, z) { const v = 1 - 2 * abs(fbm(x, y, z, q.octaves || 3)) * 1.6; MASK = clamp(v, 0, 1); return clamp(v, -1, 1); },
  cracks(q, x, y, z) { const w = num(q.warp, .35), n = noise(x * 1.7, y * 1.7, z * 1.7) * w, m = noise(x * 1.7 + 9, y * 1.7, z * 1.7 + 5) * w; cell(x + n, y + m, z - n); const g = num(q.width, .07), v = 1 - step(0, g, C2 - C1); MASK = v; SHADE = (CID - .5) * num(q.shades, 0); return -v; },
  dents(q, x, y, z) { cell(x, y, z); const v = 1 - step(0, .75, C1); MASK = v; return -v; },
  pebbles(q, x, y, z) { cell(x, y, z); const v = 1 - step(.12, .62, C1); MASK = 1 - v; SHADE = (CID - .5) * num(q.shades, .3); return v; },
  grain(q, x, y, z) { const a = q.axis || "y", s = num(q.stretch, .07); if (a === "x") x *= s; else if (a === "z") z *= s; else y *= s; const v = fbm(x, y, z, 4), r = 1 - abs(v) * 3.2; MASK = clamp(r, 0, 1); return -max(0, r) + v * .5; },
  strands(q, x, y, z) { const a = q.axis || "y", s = num(q.stretch, .05); if (a === "x") x *= s; else if (a === "z") z *= s; else y *= s; const v = fbm(x, y, z, 2) * 1.6; MASK = clamp(.45 - v, 0, 1); return clamp(v, -1, 1); },
  weave(q, x, y, z) { const v = sin(x * TAU) * sin(y * TAU) * .5 + sin(z * TAU) * sin((x + y) * PI) * .5; MASK = clamp(.5 - v, 0, 1); return v; },
  pits(q, x, y, z) { const v = step(num(q.from, .18), num(q.to, .42), fbm(x, y, z, 4)); MASK = v; return -v * (.7 + .3 * noise(x * 5, y * 5, z * 5)); },
  bricks(q, x, y, z) {
    const [u0, v0] = wall(q, x, y, z), [w, h] = q.size || [.3, .1], g = num(q.gap, .012), r = floor(v0 / h), u = u0 / w + (q.straight ? 0 : (r & 1) * .5) + 50, c = floor(u);
    const a = (.5 - abs(u - c - .5)) * w, b = (.5 - abs(v0 / h - r - .5)) * h, e = min(a, b), k = RND[(c * 57 + r * 131) & 255]; MASK = 1 - step(g * .5, g, e); SHADE = (k - .5) * num(q.shades, .35);
    return MASK ? -MASK : (k - .5) * num(q.uneven, .25) - (1 - step(g, g * 2.6, e)) * .25;
  },
  planks(q, x, y, z) {
    const w = num(q.size, .1), g = num(q.gap, .01), t = q.axis === "round" ? (atan2(z, x) / TAU + 1) * num(q.n, 16) : pick(q.axis || "x", x, y, z) / w + 50, c = floor(t), e = (.5 - abs(t - c - .5)) * (q.axis === "round" ? TAU * num(q.radius, .5) / num(q.n, 16) : w), k = RND[c * 57 & 255];
    MASK = 1 - step(g * .35, g, e); SHADE = (k - .5) * num(q.shades, .35); return -MASK + (1 - MASK) * (k - .5) * num(q.uneven, .3);
  },
  folds(q, x, y, z) { // cloth hanging from a point: soft pleats that open toward the hem
    const a = atan2(z, x), n = num(q.n, 9), hang = step(num(q.top, 0), num(q.hem, -1), y), wob = noise(x * 2, y * 1.3, z * 2) * .9, c = cos(a * n + wob + noise(cos(a) * 2, sin(a) * 2, 3) * 2.4), v = (1 - abs(c) ** num(q.soft, 1.3)) * 2 - 1;
    MASK = clamp(.5 - v * .5, 0, 1) * hang; return v * mix(num(q.start, .08), 1, hang);
  },
  rings(q, x, y, z) { const t = (q.axis === "along" ? ALONG : pick(q.axis || "y", x, y, z)) * num(q.n, 20), f = t - floor(t), v = (f < .8 ? f / .8 : (1 - f) / .2); MASK = 1 - step(0, .25, v); return v * 2 - 1; }
};
const NEAT = new Set(["bricks", "planks", "folds", "rings"]); // these measure in real units, the rest in cells
function detailAt(list, x, y, z, seed) {
  let s = 0; for (const q of list) { const k = NEAT.has(q.type) ? 1 : q.scale, o = NEAT.has(q.type) ? 0 : seed; s += DETAIL[q.type](q, x * k + o, y * k + o * .7, z * k - o) * q.amount * fadeOf(q, x, y, z); } return s;
}
const fadeOf = (q, x, y, z) => q.within ? step(q.within[1], q.within[2], pick(q.within[0], x, y, z)) : 1;

/* ---- colours: worked out in linear light ---- */
const lin = v => v <= .04045 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4, srgb = v => v <= .0031308 ? v * 12.92 : 1.055 * v ** (1 / 2.4) - .055;
function rgb(h) { h = String(h || "#999999").replace("#", ""); if (h.length === 3) h = [...h].map(c => c + c).join(""); const n = parseInt(h.slice(0, 6), 16) || 0; return [lin((n >> 16 & 255) / 255), lin((n >> 8 & 255) / 255), lin((n & 255) / 255)]; }
const lum = c => .21 * c[0] + .72 * c[1] + .07 * c[2];

/* ---- shapes, in their own space ---- */
function poly2(P, x, y) { // signed distance to a closed outline
  let d = BIG, s = 1; const n = P.length;
  for (let i = 0, j = n - 1; i < n; j = i++) { const ax = P[i][0], ay = P[i][1], ex = P[j][0] - ax, ey = P[j][1] - ay, wx = x - ax, wy = y - ay, t = clamp((wx * ex + wy * ey) / (ex * ex + ey * ey || 1e-9), 0, 1), bx = wx - ex * t, by = wy - ey * t; d = min(d, bx * bx + by * by);
    const c1 = y >= ay, c2 = y < P[j][1], c3 = ex * wy > ey * wx; if ((c1 && c2 && c3) || (!c1 && !c2 && !c3)) s = -s; }
  return s * sqrt(d);
}
function smoothPath(P, R, closed) { // a curve through the points, cut into short pieces
  const n = P.length, out = [], at = i => closed ? P[(i + n) % n] : P[clamp(i, 0, n - 1)], ra = i => R[clamp(i, 0, n - 1)]; if (n < 2) return [{ p: P[0], r: R[0] }];
  if (n === 2) return P.map((p, i) => ({ p, r: R[i] })); const N = closed ? n : n - 1, sub = clamp(Math.ceil(26 / N), 3, 8);
  for (let i = 0; i < N; i++) for (let k = 0; k < sub; k++) { const t = k / sub, a = at(i - 1), b = at(i), c = at(i + 1), d = at(i + 2), f = q => .5 * (2 * b[q] + (c[q] - a[q]) * t + (2 * a[q] - 5 * b[q] + 4 * c[q] - d[q]) * t * t + (3 * b[q] - a[q] - 3 * c[q] + d[q]) * t * t * t); out.push({ p: [f(0), f(1), f(2)], r: mix(ra(i), ra(i + 1), t) }); }
  out.push(closed ? out[0] : { p: P[n - 1], r: R[n - 1] }); return out;
}
const norm3 = v => { const l = hypot(v[0], v[1], v[2]) || 1; return [v[0] / l, v[1] / l, v[2] / l]; }, cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
function shapeOf(s) { // -> { f, c, R, at }
  const kind = ["ball", "box", "cyl", "ring", "path", "lathe", "cut"].find(k => s[k]); if (!kind) throw new Error("stroke needs a shape: ball, box, cyl, ring, path, lathe or cut");
  if (kind === "ball") {
    if (Array.isArray(s.r)) { const [a, b, c] = s.r.map(v => max(v, 1e-4)), m = max(a, b, c); return { at: s.ball, c: [0, 0, 0], R: m, f(x, y, z) { const p = x / a, q = y / b, r = z / c, k0 = sqrt(p * p + q * q + r * r); if (k0 < 1e-5) return -min(a, b, c); const u = p / a, v = q / b, w = r / c; return k0 * (k0 - 1) / sqrt(u * u + v * v + w * w); } }; }
    const r = num(s.r, .1); return { at: s.ball, c: [0, 0, 0], R: r, f: (x, y, z) => sqrt(x * x + y * y + z * z) - r };
  }
  if (kind === "box") {
    const z0 = Array.isArray(s.size) ? s.size : [num(s.size, .2), num(s.size, .2), num(s.size, .2)], a = z0[0] / 2, b = z0[1] / 2, c = z0[2] / 2, o = min(num(s.round, min(a, b, c) * .12), min(a, b, c)), tp = s.taper == null ? null : Array.isArray(s.taper) ? s.taper : [s.taper, s.taper], g = tp ? max(1, tp[0], tp[1]) : 1, sm = tp ? min(1, tp[0], tp[1]) : 1;
    return { at: s.box, half: [a, b, c], c: [0, 0, 0], R: hypot(a * g, b, c * g), f(x, y, z) { let k = 1; if (tp) { const t = clamp(y / b * .5 + .5, 0, 1), u = mix(1, tp[0], t), v = mix(1, tp[1], t); x /= u; z /= v; k = max(.3, sm); } const p = abs(x) - a + o, q = abs(y) - b + o, r = abs(z) - c + o, i = max(p, 0), j = max(q, 0), l = max(r, 0); return (sqrt(i * i + j * j + l * l) + min(max(p, q, r), 0) - o) * k; } };
  }
  const nside = num(s.sides, 0), round2 = (x, z) => { if (!nside) return sqrt(x * x + z * z); const w = TAU / nside, a = atan2(z, x), r = sqrt(x * x + z * z), k = a - w * floor(a / w + .5); return r * cos(k) / cos(PI / nside); };
  if (kind === "cyl") { const r1 = num(s.r, .1), r2 = num(s.r2, r1), h = num(s.h, .2), o = num(s.round, .006), P = [[0, -h / 2 + o], [max(r1 - o, 1e-4), -h / 2 + o], [max(r2 - o, 1e-4), h / 2 - o], [0, h / 2 - o]], m = max(r1, r2); return { at: s.cyl, half: [m, h / 2, m], c: [0, 0, 0], R: hypot(m, h / 2), f: (x, y, z) => lathe2(P, round2(x, z), y) - o }; }
  if (kind === "lathe") { const P = s.lathe, o = num(s.round, 0), ys = P.map(p => p[1]), m = max(...P.map(p => p[0])), a = min(...ys), b = max(...ys); return { at: s.at || [0, 0, 0], half: [m, (b - a) / 2, m], c: [0, (a + b) / 2, 0], R: hypot(m, (b - a) / 2) + o, f: (x, y, z) => lathe2(P, round2(x, z), y) - o }; }
  if (kind === "ring") { const R = num(s.R, .3), r = s.r; if (Array.isArray(r)) { const a = r[0] / 2, b = r[1] / 2, o = min(num(s.round, .3 * min(a, b)), a, b); return { at: s.ring, c: [0, 0, 0], R: hypot(R + a, b), f(x, y, z) { const p = abs(round2(x, z) - R) - a + o, q = abs(y) - b + o, i = max(p, 0), j = max(q, 0); ALONG = atan2(z, x) / TAU + .5; return sqrt(i * i + j * j) + min(max(p, q), 0) - o; } }; }
    const w = num(r, .05); return { at: s.ring, c: [0, 0, 0], R: R + w, f(x, y, z) { const p = round2(x, z) - R; ALONG = atan2(z, x) / TAU + .5; return sqrt(p * p + y * y) - w; } }; }
  if (kind === "cut") {
    const P = s.cut, D = num(s.depth, .05) / 2, o = num(s.round, .004), e = s.edge, xs = P.map(p => p[0]), ys = P.map(p => p[1]), c = [(min(...xs) + max(...xs)) / 2, (min(...ys) + max(...ys)) / 2, 0], h = [(max(...xs) - min(...xs)) / 2, (max(...ys) - min(...ys)) / 2, D];
    return { at: s.at || [0, 0, 0], half: h, c, R: hypot(...h) + o, f(x, y, z) { const d = poly2(P, x, y) + o, w = abs(z) - (e ? min(D, max(0, -d) * e + .0006) : D) + o; if (e) return max(d, w * .8) - o; const i = max(d, 0), j = max(w, 0); return sqrt(i * i + j * j) + min(max(d, w), 0) - o; } };
  }
  // path: a rope, limb, horn, strap or root
  const pts = s.path, rr = Array.isArray(s.r) ? s.r : [num(s.r, .03)], R = pts.map((_, i) => { const t = pts.length < 2 ? 0 : i / (pts.length - 1) * (rr.length - 1), k = min(floor(t), rr.length - 2); return rr.length < 2 ? rr[0] : mix(rr[k], rr[k + 1], t - k); });
  const S = s.sharp ? pts.map((p, i) => ({ p, r: R[i] })) : smoothPath(pts, R, s.closed), n = S.length - 1, fl = s.flat, big = max(...R) * (fl ? max(...fl) : 1), lo = [0, 1, 2].map(k => min(...S.map(q => q.p[k]))), hi = [0, 1, 2].map(k => max(...S.map(q => q.p[k])));
  const seg = []; let len = 0; for (let i = 0; i < n; i++) { const a = S[i].p, b = S[i + 1].p, d = [b[0] - a[0], b[1] - a[1], b[2] - a[2]], l = hypot(...d) || 1e-6; let U = null, V = null; if (fl) { const t = norm3(d); U = norm3(cross(t, s.up || (abs(t[1]) > .9 ? [0, 0, 1] : [0, 1, 0]))); V = cross(U, t); } seg.push({ a, d, q: 1 / (l * l), r: S[i].r, dr: S[i + 1].r - S[i].r, s0: len, l, U, V, m: [a[0] + d[0] / 2, a[1] + d[1] / 2, a[2] + d[2] / 2], h: l / 2 }); len += l; }
  const c = lo.map((v, k) => (v + hi[k]) / 2), fm = fl ? min(fl[0], fl[1]) : 1;
  if (!n) return { at: [0, 0, 0], c: pts[0], R: R[0], f: (x, y, z) => hypot(x - pts[0][0], y - pts[0][1], z - pts[0][2]) - R[0] };
  return { at: [0, 0, 0], c, R: hypot(...hi.map((v, k) => v - c[k])) + big, f(x, y, z) {
    let best = BIG, along = 0;
    for (let i = 0; i < n; i++) { const g = seg[i], mx = x - g.m[0], my = y - g.m[1], mz = z - g.m[2]; if (sqrt(mx * mx + my * my + mz * mz) - g.h - big > best) continue;
      const wx = x - g.a[0], wy = y - g.a[1], wz = z - g.a[2], t = clamp((wx * g.d[0] + wy * g.d[1] + wz * g.d[2]) * g.q, 0, 1), ex = wx - g.d[0] * t, ey = wy - g.d[1] * t, ez = wz - g.d[2] * t, r = g.r + g.dr * t; let d;
      if (fl) { const u = (ex * g.U[0] + ey * g.U[1] + ez * g.U[2]) / fl[0], v = (ex * g.V[0] + ey * g.V[1] + ez * g.V[2]) / fl[1], w = ex * ex + ey * ey + ez * ez, k = max(0, w - (u * fl[0]) ** 2 - (v * fl[1]) ** 2); d = (sqrt(u * u + v * v + k) - r) * fm; } else d = sqrt(ex * ex + ey * ey + ez * ez) - r;
      if (d < best) { best = d; along = g.s0 + g.l * t; } }
    ALONG = along; return best; } };
}
function lathe2(P, r, y) { return poly2(P, r, y); }

/* ---- turning the data into something quick to measure ---- */
const D2R = PI / 180;
function rotM([x, y, z]) { const a = cos(x * D2R), b = sin(x * D2R), c = cos(y * D2R), d = sin(y * D2R), e = cos(z * D2R), f = sin(z * D2R); return [c * e, -c * f, d, a * f + b * d * e, a * e - b * d * f, -b * c, b * f - a * d * e, b * e + a * d * f, a * c]; } // R = Rx Ry Rz
const mul3 = (A, B) => { const o = []; for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) o.push(A[i * 3] * B[j] + A[i * 3 + 1] * B[3 + j] + A[i * 3 + 2] * B[6 + j]); return o; }, app = (A, v) => [A[0] * v[0] + A[1] * v[1] + A[2] * v[2], A[3] * v[0] + A[4] * v[1] + A[5] * v[2], A[6] * v[0] + A[7] * v[1] + A[8] * v[2]];
const OPS = { add: 0, carve: 1, keep: 2, layer: 3, groove: 4, paint: 5 }, LOOK = ["color", "color2", "vary", "rough", "metal", "glow", "blend", "detail", "mirror"];
function fixDetail(list, half) { return (Array.isArray(list) ? list : list ? [list] : []).filter(q => DETAIL[q.type]).map(q => ({ ...q, half, scale: num(q.scale, 8), amount: num(q.amount, .01), tintC: q.tint && rgb(q.tint), tintGlowC: q.tintGlow && rgb(q.tintGlow) })); }
const reachOf = list => list.reduce((a, q) => a + abs(q.amount) * 1.2, 0);
function compile(sculpt) {
  const parts = []; let seed = 1;
  for (const part of sculpt.parts || []) {
    const base = {}; for (const k of LOOK) if (part[k] !== undefined && k !== "detail") base[k] = part[k]; const ops = [];
    for (const raw of part.strokes || []) {
      const s = { ...base, ...raw }, sh = shapeOf(s), op = OPS[s.op || "add"]; if (op === undefined) throw new Error("unknown op " + s.op);
      const det = fixDetail(s.detail, sh.half), R0 = s.rot ? rotM(s.rot) : [1, 0, 0, 0, 1, 0, 0, 0, 1], turns = [], cp = s.copies;
      if (cp) for (let i = 0; i < num(cp.n, 2); i++) { if (cp.step) turns.push({ M: [1, 0, 0, 0, 1, 0, 0, 0, 1], t: cp.step.map(v => v * i) }); else { const a = num(cp.start, 0) + num(cp.angle, 360 / cp.n) * i, ax = cp.axis || "y"; turns.push({ M: rotM(ax === "x" ? [a, 0, 0] : ax === "z" ? [0, 0, a] : [0, a, 0]), t: [0, 0, 0], about: cp.about }); } } else turns.push({ M: [1, 0, 0, 0, 1, 0, 0, 0, 1], t: [0, 0, 0] });
      for (const T of turns) for (const flip of s.mirror ? [1, -1] : [1]) {
        // world -> local: undo the mirror, the copy's turn, then the stroke's own place and rotation
        const ab = T.about || [0, 0, 0], G = mul3(T.M, R0), o0 = app(T.M, [sh.at[0] - ab[0], sh.at[1] - ab[1], sh.at[2] - ab[2]]), org = [o0[0] + T.t[0] + ab[0], o0[1] + T.t[1] + ab[1], o0[2] + T.t[2] + ab[2]], bc = app(G, sh.c), k = num(s.blend, 0), look = lookOf(s);
        ops.push({ op, k, f: sh.f, flip, ox: org[0], oy: org[1], oz: org[2], m: [G[0], G[3], G[6], G[1], G[4], G[7], G[2], G[5], G[8]], bx: flip * (org[0] + bc[0]), by: org[1] + bc[1], bz: org[2] + bc[2], bR: sh.R, det, reach: reachOf(det), shell: num(s.shell, 0), slice: s.slice || null, thick: num(s.thick, .01), look, seed: seed = (seed * 1.37 + 3.1) % 97, soft: num(s.soft, .01), tinted: !!(raw.color || raw.glow) });
      }
    }
    const det = fixDetail(part.detail); parts.push({ name: part.name || "part", ops, det, reach: reachOf(det) });
  }
  const adds = parts.flatMap(p => p.ops.filter(o => o.op === 0 || o.op === 3)); if (!adds.length) throw new Error("the sculpt is empty");
  const lo = [BIG, BIG, BIG], hi = [-BIG, -BIG, -BIG]; for (const o of adds) if (o.op === 0) [o.bx, o.by, o.bz].forEach((v, i) => { lo[i] = min(lo[i], v - o.bR - o.reach); hi[i] = max(hi[i], v + o.bR + o.reach); });
  return { parts, lo, hi, dirt: sculpt.dirt && { c: rgb(sculpt.dirt.color || "#1c1410"), a: num(sculpt.dirt.amount, .7) }, wear: sculpt.wear && { c: sculpt.wear.color && rgb(sculpt.wear.color), a: num(sculpt.wear.amount, .6), rough: sculpt.wear.rough }, moss: sculpt.moss && { c: rgb(sculpt.moss.color || "#4d6b2a"), a: num(sculpt.moss.amount, .6), scale: num(sculpt.moss.scale, 5) }, fade: sculpt.fade && { c: rgb(sculpt.fade.color || "#000"), from: sculpt.fade.from, to: sculpt.fade.to, a: num(sculpt.fade.amount, .6) } };
}
function lookOf(s) { return { c: rgb(s.color || "#9a948c"), c2: s.color2 && rgb(s.color2), vary: num(s.vary, 5), rough: num(s.rough, .7), metal: num(s.metal, 0), glow: s.glow && rgb(s.glow) }; }
// Only the strokes that can matter inside a ball round c. Everything else costs nothing.
function near(C, x, y, z, r) {
  const out = []; for (const p of C.parts) { const ops = []; let any = false; for (const o of p.ops) { const d = hypot(x - o.bx, y - o.by, z - o.bz) - o.bR - o.reach - o.k - (o.op === 3 ? o.thick : 0); if (o.op === 2 || d < r + p.reach) { ops.push(o); if (o.op === 0) any = true; } } if (any) out.push({ ops, det: p.det, reach: p.reach }); } return out;
}
let LX = 0, LY = 0, LZ = 0;
function local(o, x, y, z) { x = x * o.flip - o.ox; y -= o.oy; z -= o.oz; const m = o.m; LX = m[0] * x + m[1] * y + m[2] * z; LY = m[3] * x + m[4] * y + m[5] * z; LZ = m[6] * x + m[7] * y + m[8] * z; }
function strokeD(o, x, y, z) {
  local(o, x, y, z); const lx = LX, ly = LY, lz = LZ; let d = o.f(lx, ly, lz);
  if (o.shell) d = abs(d + o.shell / 2) - o.shell / 2; if (o.slice) for (const c of o.slice) d = max(d, lx * c[0] + ly * c[1] + lz * c[2] - c[3]);
  if (o.det.length && abs(d) < o.reach * 3) d -= detailAt(o.det, lx, ly, lz, o.seed); return d;
}
function partD(p, x, y, z) {
  let d = BIG; for (const o of p.ops) { if (o.op === 5) continue; const s = strokeD(o, x, y, z), k = o.k;
    if (o.op === 0) { if (d === BIG || k <= 0) d = min(d, s); else { const h = clamp(.5 + .5 * (d - s) / k, 0, 1); d = mix(d, s, h) - k * h * (1 - h); } }
    else if (o.op === 1) { if (k <= 0) d = max(d, -s); else { const h = clamp(.5 - .5 * (d + s) / k, 0, 1); d = mix(d, -s, h) + k * h * (1 - h); } }
    else if (o.op === 2) { if (k <= 0) d = max(d, s); else { const h = clamp(.5 - .5 * (s - d) / k, 0, 1); d = mix(s, d, h) + k * h * (1 - h); } }
    else if (o.op === 3) d = min(d, smax(d - o.thick, s, max(k, o.thick * .5)));
    else if (o.op === 4) d = max(d, -smax(s, -(d + o.thick), max(k, o.thick * .4))); }
  if (p.det.length && abs(d) < p.reach * 3) d -= detailAt(p.det, x, y, z, 0); return d;
}
const smax = (a, b, k) => { const h = clamp(.5 - .5 * (b - a) / k, 0, 1); return mix(b, a, h) + k * h * (1 - h); };
function dist(L, x, y, z) { let d = BIG; for (const p of L) d = min(d, partD(p, x, y, z)); return d; }
const G = [0, 0, 0];
function gradient(L, x, y, z, e) { const a = dist(L, x + e, y - e, z - e), b = dist(L, x - e, y - e, z + e), c = dist(L, x - e, y + e, z - e), d = dist(L, x + e, y + e, z + e); G[0] = a - b - c + d; G[1] = -a - b + c + d; G[2] = -a + b - c + d; const l = sqrt(G[0] * G[0] + G[1] * G[1] + G[2] * G[2]) || 1; G[0] /= l; G[1] /= l; G[2] /= l; }

/* ---- what the surface looks like at a point ---- */
const M = { r: 0, g: 0, b: 0, rough: 0, metal: 0, er: 0, eg: 0, eb: 0, ao: 1 };
const T = { r: 0, g: 0, b: 0, rough: 0, metal: 0, er: 0, eg: 0, eb: 0 };
function tintBy(o, list, x, y, z, seed) {
  for (const q of list) { const k = NEAT.has(q.type) ? 1 : q.scale, s = NEAT.has(q.type) ? 0 : seed; SHADE = 0; DETAIL[q.type](q, x * k + s, y * k + s * .7, z * k - s); const f = fadeOf(q, x, y, z), sh = 1 + SHADE * f; o.r *= sh; o.g *= sh; o.b *= sh;
    if (q.tintC) { const m = clamp(MASK * num(q.tintAmount, .7) * f, 0, 1); o.r = mix(o.r, q.tintC[0], m); o.g = mix(o.g, q.tintC[1], m); o.b = mix(o.b, q.tintC[2], m); if (q.tintRough != null) o.rough = mix(o.rough, q.tintRough, m); if (q.tintMetal != null) o.metal = mix(o.metal, q.tintMetal, m); }
    if (q.tintGlowC) { const m = clamp(MASK * f, 0, 1) ** 1.6; o.er += q.tintGlowC[0] * m; o.eg += q.tintGlowC[1] * m; o.eb += q.tintGlowC[2] * m; } }
}
function lookAt(o, x, y, z) { const k = o.look; let c = k.c, r = c[0], g = c[1], b = c[2]; if (k.c2) { const t = clamp(.5 + fbm(LX * k.vary + o.seed, LY * k.vary, LZ * k.vary - o.seed, 4) * 1.1, 0, 1); r = mix(r, k.c2[0], t); g = mix(g, k.c2[1], t); b = mix(b, k.c2[2], t); }
  T.r = r; T.g = g; T.b = b; T.rough = k.rough; T.metal = k.metal; T.er = k.glow ? k.glow[0] : 0; T.eg = k.glow ? k.glow[1] : 0; T.eb = k.glow ? k.glow[2] : 0; if (o.det.length) { const a = LX, d = LY, e = LZ; tintBy(T, o.det, a, d, e, o.seed); } }
const KEYS = Object.keys(T);
function surface(C, L, x, y, z, nx, ny, nz, size) {
  let bp = null, bd = BIG; for (const p of L) { const d = partD(p, x, y, z); if (d < bd) { bd = d; bp = p; } }
  M.r = M.g = M.b = .5; M.rough = .7; M.metal = M.er = M.eg = M.eb = 0; let d = BIG;
  if (bp) { for (const o of bp.ops) { const s = strokeD(o, x, y, z), k = o.k; let w = 0;
      if (o.op === 0) { if (d === BIG) { w = 1; d = s; } else if (k <= 0) { if (s < d) { w = 1; d = s; } } else { const h = clamp(.5 + .5 * (d - s) / k, 0, 1); w = h; d = mix(d, s, h) - k * h * (1 - h); } }
      else if (o.op === 1) { const h = k > 0 ? clamp(.5 - .5 * (d + s) / k, 0, 1) : -s > d ? 1 : 0; d = max(d, -s); w = o.tinted ? h : 0; }
      else if (o.op === 2) d = max(d, s);
      else if (o.op === 3) { const t = smax(d - o.thick, s, max(k, o.thick * .5)); w = step(o.thick * .25, -o.thick * .1, t - d); d = min(d, t); }
      else if (o.op === 4) { d = max(d, -smax(s, -(d + o.thick), max(k, o.thick * .4))); w = o.tinted ? step(o.soft, -o.soft * .3, s) : 0; }
      else w = step(o.soft, -o.soft, s);
      if (w > 0) { local(o, x, y, z); lookAt(o, x, y, z); for (const q of KEYS) M[q] = mix(M[q], T[q], w); } }
    if (bp.det.length) tintBy(M, bp.det, x, y, z, 0); }
  // Soft shadow in the hollows, and how sharply the surface bends here.
  let occ = 0, e = size * .012; for (let i = 0, w = .5; i < 4; i++) { occ += w * max(0, e - dist(L, x + nx * e, y + ny * e, z + nz * e)) / e; e *= 1.9; w *= .72; }
  M.ao = clamp(1 - occ * .95, .12, 1); const q = size * .006, bend = (dist(L, x + nx * q, y + ny * q, z + nz * q) + dist(L, x - nx * q, y - ny * q, z - nz * q)) / q;
  if (C.fade) { const t = step(C.fade.from, C.fade.to, y) * C.fade.a; M.r = mix(M.r, C.fade.c[0], t); M.g = mix(M.g, C.fade.c[1], t); M.b = mix(M.b, C.fade.c[2], t); }
  if (C.wear) { const w = step(.12, .75, bend + noise(x * 9 / size, y * 9 / size, z * 9 / size) * .22) * C.wear.a; if (C.wear.c && !M.metal) { M.r = mix(M.r, C.wear.c[0], w); M.g = mix(M.g, C.wear.c[1], w); M.b = mix(M.b, C.wear.c[2], w); } else { const g = 1 + w * .9; M.r = min(.96, M.r * g + w * .03); M.g = min(.96, M.g * g + w * .03); M.b = min(.96, M.b * g + w * .03); } M.rough = mix(M.rough, num(C.wear.rough, M.metal > .5 ? M.rough * .6 : M.rough * .85), w); }
  if (C.dirt) { const w = clamp(step(.92, .35, M.ao) * .75 + step(-.05, -.7, bend) * .7 + fbm(x * 5 / size, y * 5 / size, z * 5 / size, 3) * .22 - .04, 0, 1) * C.dirt.a; const gl = clamp(1 - (M.er + M.eg + M.eb), 0, 1); M.r = mix(M.r, C.dirt.c[0], w * gl); M.g = mix(M.g, C.dirt.c[1], w * gl); M.b = mix(M.b, C.dirt.c[2], w * gl); M.rough = mix(M.rough, .92, w * .8); M.metal *= 1 - w * .55; }
  if (C.moss) { const s = C.moss.scale / size, w = step(.42, .72, ny * .55 + .22 + fbm(x * s, y * s, z * s, 4) * .55 + (1 - M.ao) * .25) * C.moss.a, t = .75 + noise(x * s * 9, y * s * 9, z * s * 9) * .5; M.r = mix(M.r, C.moss.c[0] * t, w); M.g = mix(M.g, C.moss.c[1] * t, w); M.b = mix(M.b, C.moss.c[2] * t, w); M.rough = mix(M.rough, .95, w); M.metal *= 1 - w; }
}

/* ---- the dense mesh ---- */
function mesh(sculpt, { res = 160, progress } = {}) {
  const C = sculpt.parts[0] && sculpt.parts[0].ops ? sculpt : compile(sculpt), size = max(...C.hi.map((v, i) => v - C.lo[i])), h = size / res, B = 8, lo = C.lo.map(v => v - h * 2.5);
  const nb = C.hi.map((v, i) => Math.ceil((v + h * 2.5 - lo[i]) / h / B)), nx = nb[0] * B + 1, ny = nb[1] * B + 1, nz = nb[2] * B + 1, F = new Float32Array(nx * ny * nz).fill(1), id = (x, y, z) => x + nx * (y + ny * z), live = [], half = B * h * .8661;
  for (let k = 0; k < nb[2]; k++) { if (progress) progress(k / nb[2] * .6); for (let j = 0; j < nb[1]; j++) for (let i = 0; i < nb[0]; i++) {
    const cx = lo[0] + (i + .5) * B * h, cy = lo[1] + (j + .5) * B * h, cz = lo[2] + (k + .5) * B * h, L = near(C, cx, cy, cz, half * 1.3 + h * 2), d = L.length ? dist(L, cx, cy, cz) : 1, reach = L.reduce((a, p) => max(a, p.reach + p.ops.reduce((q, o) => max(q, o.reach), 0)), 0);
    const x1 = i * B, y1 = j * B, z1 = k * B; if (!L.length) continue;
    if (abs(d) > half * 1.7 + reach) { if (d < 0) for (let z = 0; z <= B; z++) for (let y = 0; y <= B; y++) { const o = id(x1, y1 + y, z1 + z); F.fill(-1, o, o + B + 1); } continue; }
    for (let z = 0; z <= B; z++) for (let y = 0; y <= B; y++) for (let x = 0; x <= B; x++) F[id(x1 + x, y1 + y, z1 + z)] = dist(L, lo[0] + (x1 + x) * h, lo[1] + (y1 + y) * h, lo[2] + (z1 + z) * h);
    live.push([x1, y1, z1, L]);
  } }
  const V = new Int32Array(F.length).fill(-1), pos = [], nor = [], from = [], O = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1], [1, 1, 1]], E = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 2], [1, 3], [4, 6], [5, 7], [0, 4], [1, 5], [2, 6], [3, 7]], v = new Float32Array(8);
  live.forEach(([x1, y1, z1, L], q) => { for (let z = z1; z < z1 + B; z++) for (let y = y1; y < y1 + B; y++) for (let x = x1; x < x1 + B; x++) {
    let m = 0; for (let c = 0; c < 8; c++) { v[c] = F[id(x + O[c][0], y + O[c][1], z + O[c][2])]; if (v[c] < 0) m |= 1 << c; } if (!m || m === 255) continue;
    let sx = 0, sy = 0, sz = 0, n = 0; for (const [a, b] of E) if ((v[a] < 0) !== (v[b] < 0)) { const t = v[a] / (v[a] - v[b]); sx += x + O[a][0] + (O[b][0] - O[a][0]) * t; sy += y + O[a][1] + (O[b][1] - O[a][1]) * t; sz += z + O[a][2] + (O[b][2] - O[a][2]) * t; n++; }
    let X = lo[0] + sx / n * h, Y = lo[1] + sy / n * h, Z = lo[2] + sz / n * h; const x0 = X, y0 = Y, z0 = Z;
    for (let r = 0; r < 2; r++) { const d = dist(L, X, Y, Z); gradient(L, X, Y, Z, h * .3); const w = clamp(d, -h * .45, h * .45); X -= G[0] * w; Y -= G[1] * w; Z -= G[2] * w; }
    X = clamp(X, x0 - h * .7, x0 + h * .7); Y = clamp(Y, y0 - h * .7, y0 + h * .7); Z = clamp(Z, z0 - h * .7, z0 + h * .7); gradient(L, X, Y, Z, h * .4); V[id(x, y, z)] = pos.length / 3; pos.push(X, Y, Z); nor.push(G[0], G[1], G[2]); from.push(q);
  } });
  if (progress) progress(.85); const tri = [], quad = (a, b, c, d, flip) => { if (a < 0 || b < 0 || c < 0 || d < 0) return; const f = (p, q) => (pos[p * 3] - pos[q * 3]) ** 2 + (pos[p * 3 + 1] - pos[q * 3 + 1]) ** 2 + (pos[p * 3 + 2] - pos[q * 3 + 2]) ** 2; if (f(a, c) <= f(b, d)) flip ? tri.push(a, c, b, a, d, c) : tri.push(a, b, c, a, c, d); else flip ? tri.push(a, d, b, b, d, c) : tri.push(a, b, d, b, c, d); };
  for (const [x1, y1, z1] of live) for (let z = z1; z < z1 + B; z++) for (let y = y1; y < y1 + B; y++) for (let x = x1; x < x1 + B; x++) { const i = F[id(x, y, z)] < 0;
    if (y && z && (F[id(x + 1, y, z)] < 0) !== i) quad(V[id(x, y - 1, z - 1)], V[id(x, y, z - 1)], V[id(x, y, z)], V[id(x, y - 1, z)], !i);
    if (x && z && (F[id(x, y + 1, z)] < 0) !== i) quad(V[id(x - 1, y, z - 1)], V[id(x - 1, y, z)], V[id(x, y, z)], V[id(x, y, z - 1)], !i);
    if (x && y && (F[id(x, y, z + 1)] < 0) !== i) quad(V[id(x - 1, y - 1, z)], V[id(x, y - 1, z)], V[id(x, y, z)], V[id(x - 1, y, z)], !i); }
  return { C, size, h, position: new Float32Array(pos), normal: new Float32Array(nor), index: new Uint32Array(tri), color(progress) { // colour for every point, for working in the viewport
    const c = new Float32Array(pos.length), g = new Float32Array(pos.length); for (let i = 0; i < pos.length / 3; i++) { const L = live[from[i]][3]; surface(C, L, pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2], nor[i * 3], nor[i * 3 + 1], nor[i * 3 + 2], size); const k = mix(.45, 1, M.ao); c[i * 3] = M.r * k + M.er; c[i * 3 + 1] = M.g * k + M.eg; c[i * 3 + 2] = M.b * k + M.eb; } return c; } };
}

/* ---- keep the big pieces: loose crumbs smaller than a few triangles are dropped ---- */
function tidy(index, count, least = 40) {
  const p = Int32Array.from({ length: count }, (_, i) => i), f = i => { while (p[i] !== i) i = p[i] = p[p[i]]; return i; }; for (let i = 0; i < index.length; i += 3) { const a = f(index[i]); p[f(index[i + 1])] = a; p[f(index[i + 2])] = a; }
  const n = new Int32Array(count); for (let i = 0; i < index.length; i += 3) n[f(index[i])]++; const out = []; for (let i = 0; i < index.length; i += 3) if (n[f(index[i])] >= least) out.push(index[i], index[i + 1], index[i + 2]); return new Uint32Array(out);
}

/* ---- unwrapping: neighbouring triangles that face the same way share a flat piece of the texture ---- */
const WAYS = (() => { const a = []; for (let x = -1; x < 2; x++) for (let y = -1; y < 2; y++) for (let z = -1; z < 2; z++) if (abs(x) + abs(y) + abs(z) === 1 || abs(x) + abs(y) + abs(z) === 3) a.push(norm3([x, y, z])); return a; })();
function unwrap(pos, idx, size, texture = 1024, pad = 4) {
  const nt = idx.length / 3, N = new Float32Array(nt * 3), A = new Float32Array(nt), edge = new Map(), adj = new Int32Array(nt * 3).fill(-1), P = i => [pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]]; let area = 0;
  for (let t = 0; t < nt; t++) { const a = P(idx[t * 3]), b = P(idx[t * 3 + 1]), c = P(idx[t * 3 + 2]), n = cross([b[0] - a[0], b[1] - a[1], b[2] - a[2]], [c[0] - a[0], c[1] - a[1], c[2] - a[2]]), l = hypot(...n) || 1e-12; A[t] = l / 2; area += l / 2; N[t * 3] = n[0] / l; N[t * 3 + 1] = n[1] / l; N[t * 3 + 2] = n[2] / l;
    for (let e = 0; e < 3; e++) { const p = idx[t * 3 + e], q = idx[t * 3 + (e + 1) % 3], k = p < q ? p * 4194304 + q : q * 4194304 + p, o = edge.get(k); if (o === undefined) edge.set(k, t * 3 + e); else { adj[t * 3 + e] = o / 3 | 0; adj[o] = t; } } }
  const chart = new Int32Array(nt).fill(-1), way = []; const order = [...Array(nt).keys()].sort((a, b) => A[b] - A[a]);
  const facing = (t, w) => N[t * 3] * w[0] + N[t * 3 + 1] * w[1] + N[t * 3 + 2] * w[2];
  for (const s of order) { if (chart[s] >= 0) continue; const c = way.length; let sn = [0, 0, 0]; const st = [s], took = []; let w = WAYS.reduce((a, b) => facing(s, b) > facing(s, a) ? b : a); chart[s] = c; way.push(w);
    while (st.length) { const t = st.pop(); took.push(t); for (let e = 0; e < 3; e++) { const u = adj[t * 3 + e]; if (u >= 0 && chart[u] < 0 && facing(u, w) > .52) { chart[u] = c; st.push(u); } } } }
  // Slivers join the neighbour they share most edges with.
  for (let r = 0; r < 4; r++) { const n = new Int32Array(way.length); for (let t = 0; t < nt; t++) n[chart[t]]++; for (let t = 0; t < nt; t++) if (n[chart[t]] < 14) { const v = new Map(); for (let e = 0; e < 3; e++) { const u = adj[t * 3 + e]; if (u >= 0 && chart[u] !== chart[t] && facing(t, way[chart[u]]) > .2) v.set(chart[u], (v.get(chart[u]) || 0) + n[chart[u]]); } let b = -1, m = 0; v.forEach((q, k) => { if (q > m) { m = q; b = k; } }); if (b >= 0) { n[chart[t]]--; n[b]++; chart[t] = b; } } }
  const groups = new Map(); for (let t = 0; t < nt; t++) { if (!groups.has(chart[t])) groups.set(chart[t], []); groups.get(chart[t]).push(t); }
  const flat = []; for (const [c, list] of groups) flat.push({ list, w: way[c] });
  // Lay a chart flat. Triangles that would land on top of others go into a chart of their own.
  const laid = []; const cellSize = sqrt(area) / 260;
  while (flat.length) { const { list, w } = flat.pop(), U = norm3(cross(abs(w[1]) > .9 ? [0, 0, 1] : [0, 1, 0], w)), W = cross(w, U), uv = new Map(), own = new Map(), clash = []; const put = i => { if (!uv.has(i)) { const p = P(i); uv.set(i, [dot(p, U), dot(p, W)]); } return uv.get(i); };
    const seen = new Set(list), q = [], done = new Set(), keep = []; for (const s of list) { if (done.has(s)) continue; q.push(s); done.add(s); while (q.length) { const t = q.shift(), a = put(idx[t * 3]), b = put(idx[t * 3 + 1]), c = put(idx[t * 3 + 2]); let hit = 0; const mine = [];
        const x0 = floor(min(a[0], b[0], c[0]) / cellSize), x1 = floor(max(a[0], b[0], c[0]) / cellSize), y0 = floor(min(a[1], b[1], c[1]) / cellSize), y1 = floor(max(a[1], b[1], c[1]) / cellSize), ar = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
        for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) { const px = (x + .5) * cellSize, py = (y + .5) * cellSize, u = ((b[0] - a[0]) * (py - a[1]) - (b[1] - a[1]) * (px - a[0])) / ar, v = ((c[0] - b[0]) * (py - b[1]) - (c[1] - b[1]) * (px - b[0])) / ar; if (u < 0 || v < 0 || u + v > 1) continue; const k = x * 100003 + y; if (own.has(k)) hit++; else mine.push(k); }
        if (hit > 0 && hit >= mine.length * .5) clash.push(t); else { keep.push(t); mine.forEach(k => own.set(k, t)); }
        for (let e = 0; e < 3; e++) { const u = adj[t * 3 + e]; if (u >= 0 && seen.has(u) && !done.has(u)) { done.add(u); q.push(u); } } } }
    if (clash.length && clash.length < list.length) flat.push({ list: clash, w }); const used = new Set(keep.flatMap(t => [idx[t * 3], idx[t * 3 + 1], idx[t * 3 + 2]])), pts = [...used].map(i => [i, ...uv.get(i)]);
    if (!pts.length) continue; let bestA = 1e9, rot = 0; for (let k = 0; k < 12; k++) { const a = k * PI / 24, c = cos(a), s = sin(a); let a0 = BIG, a1 = -BIG, b0 = BIG, b1 = -BIG; for (const p of pts) { const x = p[1] * c - p[2] * s, y = p[1] * s + p[2] * c; a0 = min(a0, x); a1 = max(a1, x); b0 = min(b0, y); b1 = max(b1, y); } const q = (a1 - a0) * (b1 - b0); if (q < bestA) { bestA = q; rot = a; } }
    let c = cos(rot), s = sin(rot), Q = pts.map(p => [p[0], p[1] * c - p[2] * s, p[1] * s + p[2] * c]); let a0 = min(...Q.map(p => p[1])), b0 = min(...Q.map(p => p[2])), wd = max(...Q.map(p => p[1])) - a0, ht = max(...Q.map(p => p[2])) - b0; if (ht > wd) { Q = Q.map(p => [p[0], -p[2], p[1]]); a0 = min(...Q.map(p => p[1])); b0 = min(...Q.map(p => p[2])); [wd, ht] = [ht, wd]; }
    laid.push({ keep, map: new Map(Q.map(p => [p[0], [p[1] - a0, p[2] - b0]])), w: wd, h: ht }); }
  // Pack the pieces on a skyline, trying smaller scales until everything fits.
  laid.sort((a, b) => b.h - a.h || b.w - a.w); let scale = texture / sqrt(area) * .98; const fit = k => { const sky = new Int32Array(texture); for (const c of laid) { const w = Math.ceil(c.w * k) + pad * 2, h = Math.ceil(c.h * k) + pad * 2; if (w > texture) return false; let by = BIG, bx = 0; for (let x = 0; x + w <= texture; x += 2) { let y = 0; for (let i = x; i < x + w; i++) if (sky[i] > y) { y = sky[i]; if (y >= by) break; } if (y < by) { by = y; bx = x; } } if (by + h > texture) return false; for (let i = bx; i < bx + w; i++) sky[i] = by + h; c.x = bx + pad; c.y = by + pad; } return true; };
  // Hundreds of tiny pieces can never fit with wide gaps between them, so narrow the gaps rather than shrink for ever.
  const first = scale; while (!fit(scale)) { scale *= .965; if (scale < first * .35 && pad > 1) { pad--; scale = first; } if (scale < first * .02) throw new Error("This sculpt has too many tiny separate pieces for its texture. Use a larger texture or fewer pieces."); }
  const oP = [], oU = [], oI = new Uint32Array(nt * 3), src = []; let ti = 0, oc = []; laid.forEach((c, ci) => { const m = new Map(); for (const t of c.keep) for (let e = 0; e < 3; e++) { const i = idx[t * 3 + e]; if (!m.has(i)) { m.set(i, src.length); src.push(i); const q = c.map.get(i); oU.push((c.x + q[0] * scale) / texture, (c.y + q[1] * scale) / texture); oP.push(pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]); } oI[ti++] = m.get(i); } });
  return { position: new Float32Array(oP), uv: new Float32Array(oU), index: oI.slice(0, ti), from: new Uint32Array(src), charts: laid.length, scale };
}

/* ---- baking: every texel looks up the real sculpt, so detail does not depend on the triangle count ---- */
function bake(C, low, normal, texture, { progress } = {}) {
  const n = texture * texture, col = new Uint8ClampedArray(n * 4), nrm = new Uint8ClampedArray(n * 4), orm = new Uint8ClampedArray(n * 4), emi = new Uint8ClampedArray(n * 4), full = new Uint8Array(n), size = max(...C.hi.map((v, i) => v - C.lo[i])), { position: P, uv: U, index: I } = low, cs = size / 26, cache = new Map(); let glows = false;
  const nearest = (x, y, z) => { const a = floor(x / cs), b = floor(y / cs), c = floor(z / cs), k = (a + 512) * 1048576 + (b + 512) * 1024 + c + 512; let L = cache.get(k); if (!L) { L = near(C, (a + .5) * cs, (b + .5) * cs, (c + .5) * cs, cs * .87 + size * .11); cache.set(k, L); } return L; };
  const eps = max(size / texture * .55, size * .0004), nt = I.length / 3, reach = size * .012;
  for (let t = 0; t < nt; t++) { if (progress && !(t & 511)) progress(t / nt);
    const a = I[t * 3], b = I[t * 3 + 1], c = I[t * 3 + 2], ax = U[a * 2] * texture, ay = U[a * 2 + 1] * texture, bx = U[b * 2] * texture, by = U[b * 2 + 1] * texture, cx = U[c * 2] * texture, cy = U[c * 2 + 1] * texture, ar = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax); if (abs(ar) < 1e-9) continue;
    const e1 = [0, 1, 2].map(k => P[b * 3 + k] - P[a * 3 + k]), e2 = [0, 1, 2].map(k => P[c * 3 + k] - P[a * 3 + k]), du1 = U[b * 2] - U[a * 2], dv1 = U[b * 2 + 1] - U[a * 2 + 1], du2 = U[c * 2] - U[a * 2], dv2 = U[c * 2 + 1] - U[a * 2 + 1];
    const x0 = max(0, floor(min(ax, bx, cx) - 1)), x1 = min(texture - 1, Math.ceil(max(ax, bx, cx) + 1)), y0 = max(0, floor(min(ay, by, cy) - 1)), y1 = min(texture - 1, Math.ceil(max(ay, by, cy) + 1)), slack = 1.1 * max(hypot(bx - ax, by - ay), hypot(cx - ax, cy - ay), hypot(cx - bx, cy - by)) / abs(ar);
    for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) {
      const px = x + .5, py = y + .5; let w2 = ((bx - ax) * (py - ay) - (by - ay) * (px - ax)) / ar, w0 = ((cx - bx) * (py - by) - (cy - by) * (px - bx)) / ar, w1 = 1 - w0 - w2; const inside = w0 >= 0 && w1 >= 0 && w2 >= 0, o = y * texture + x; if (!inside && (w0 < -slack || w1 < -slack || w2 < -slack || full[o])) continue; if (full[o] === 2) continue; full[o] = inside ? 2 : 1;
      let X = P[a * 3] * w0 + P[b * 3] * w1 + P[c * 3] * w2, Y = P[a * 3 + 1] * w0 + P[b * 3 + 1] * w1 + P[c * 3 + 1] * w2, Z = P[a * 3 + 2] * w0 + P[b * 3 + 2] * w1 + P[c * 3 + 2] * w2; const nn = norm3([0, 1, 2].map(k => normal[a * 3 + k] * w0 + normal[b * 3 + k] * w1 + normal[c * 3 + k] * w2)), L = nearest(X, Y, Z); if (!L.length) continue;
      for (let r = 0; r < 3; r++) { const d = dist(L, X, Y, Z); if (abs(d) < eps * .3) break; gradient(L, X, Y, Z, eps); const w = clamp(d, -reach, reach); X -= G[0] * w; Y -= G[1] * w; Z -= G[2] * w; }
      gradient(L, X, Y, Z, eps); let gx = G[0], gy = G[1], gz = G[2]; if (gx * nn[0] + gy * nn[1] + gz * nn[2] < .05) { gx = mix(gx, nn[0], .75); gy = mix(gy, nn[1], .75); gz = mix(gz, nn[2], .75); const l = hypot(gx, gy, gz) || 1; gx /= l; gy /= l; gz /= l; }
      surface(C, L, X, Y, Z, gx, gy, gz, size);
      // The same frame the renderer builds from the UVs, so the light falls the right way.
      const c1 = cross(e2, nn), c2 = cross(nn, e1); let Tx = [0, 1, 2].map(k => c1[k] * du1 + c2[k] * du2), Bx = [0, 1, 2].map(k => -(c1[k] * dv1 + c2[k] * dv2)); const q = 1 / sqrt(max(dot(Tx, Tx), dot(Bx, Bx), 1e-30)); Tx = Tx.map(v => v * q); Bx = Bx.map(v => v * q);
      const g = [gx, gy, gz], nz = dot(g, nn), tt = dot(Tx, Tx), bb = dot(Bx, Bx), tb = dot(Tx, Bx), gt = dot(g, Tx), gb = dot(g, Bx), det = tt * bb - tb * tb || 1e-9; let nx = (gt * bb - gb * tb) / det, ny = (gb * tt - gt * tb) / det; const l = hypot(nx, ny, nz) || 1, k = o * 4;
      nrm[k] = (nx / l * .5 + .5) * 255; nrm[k + 1] = (ny / l * .5 + .5) * 255; nrm[k + 2] = (max(nz, .02) / l * .5 + .5) * 255; nrm[k + 3] = 255; const sh = mix(.62, 1, M.ao);
      col[k] = srgb(clamp(M.r * sh, 0, 1)) * 255; col[k + 1] = srgb(clamp(M.g * sh, 0, 1)) * 255; col[k + 2] = srgb(clamp(M.b * sh, 0, 1)) * 255; col[k + 3] = 255; orm[k] = M.ao * 255; orm[k + 1] = clamp(M.rough, .04, 1) * 255; orm[k + 2] = clamp(M.metal, 0, 1) * 255; orm[k + 3] = 255;
      if (M.er + M.eg + M.eb > .004) glows = true; emi[k] = srgb(clamp(M.er, 0, 1)) * 255; emi[k + 1] = srgb(clamp(M.eg, 0, 1)) * 255; emi[k + 2] = srgb(clamp(M.eb, 0, 1)) * 255; emi[k + 3] = 255;
    } }
  // Spread the colours past the edges of each piece, so no seam shows when the texture is scaled down.
  const maps = [col, nrm, orm, emi]; let edge = []; for (let i = 0; i < n; i++) if (full[i]) { const x = i % texture; if ((x && !full[i - 1]) || (x < texture - 1 && !full[i + 1]) || (i >= texture && !full[i - texture]) || (i < n - texture && !full[i + texture])) edge.push(i); }
  while (edge.length) { const next = []; for (const i of edge) { const x = i % texture; for (const j of [x ? i - 1 : -1, x < texture - 1 ? i + 1 : -1, i - texture, i + texture]) if (j >= 0 && j < n && !full[j]) { full[j] = 1; for (const m of maps) { m[j * 4] = m[i * 4]; m[j * 4 + 1] = m[i * 4 + 1]; m[j * 4 + 2] = m[i * 4 + 2]; m[j * 4 + 3] = 255; } next.push(j); } } edge = next; }
  return { color: col, normal: nrm, orm, glow: glows ? emi : null, texture };
}

/* The whole road from clay to game asset. simplify is meshoptimizer's MeshoptSimplifier, if there is one. */
function gameReady(sculpt, { res = 200, tris = 16000, texture = 1024, simplify, progress, error = .012 } = {}) {
  const say = (a, b) => v => progress && progress(a + (b - a) * v), m = mesh(sculpt, { res, progress: say(0, .3) }); let idx = tidy(m.index, m.position.length / 3);
  if (simplify && idx.length > tris * 3) idx = simplify.simplify(idx, m.position, 3, tris * 3, error, ["Prune"].filter(() => simplify.useExperimentalFeatures))[0];
  const map = new Map(), pos = [], nor = [], out = new Uint32Array(idx.length); idx.forEach((v, i) => { if (!map.has(v)) { map.set(v, pos.length / 3); pos.push(m.position[v * 3], m.position[v * 3 + 1], m.position[v * 3 + 2]); nor.push(m.normal[v * 3], m.normal[v * 3 + 1], m.normal[v * 3 + 2]); } out[i] = map.get(v); });
  const low = unwrap(pos, out, m.size, texture), normal = shade(low, pos, out, nor); low.normal = normal; const maps = bake(m.C, low, normal, texture, { progress: say(.35, 1) });
  return { ...low, maps, tris: low.index.length / 3, dense: m.index.length / 3, size: m.size };
}
// Point normals from the triangles round each point, so the baked detail has a calm base to sit on.
function shade(low, pos, idx, ref) {
  const N = new Float32Array(pos.length); for (let t = 0; t < idx.length; t += 3) { const p = [0, 1, 2].map(k => idx[t + k]), v = p.map(i => [pos[i * 3], pos[i * 3 + 1], pos[i * 3 + 2]]), n = cross([v[1][0] - v[0][0], v[1][1] - v[0][1], v[1][2] - v[0][2]], [v[2][0] - v[0][0], v[2][1] - v[0][1], v[2][2] - v[0][2]]), l = hypot(...n) || 1e-12;
    for (let k = 0; k < 3; k++) { const a = v[k], b = v[(k + 1) % 3], c = v[(k + 2) % 3], u = norm3([b[0] - a[0], b[1] - a[1], b[2] - a[2]]), w = norm3([c[0] - a[0], c[1] - a[1], c[2] - a[2]]), ang = Math.acos(clamp(dot(u, w), -1, 1)); for (let q = 0; q < 3; q++) N[p[k] * 3 + q] += n[q] / l * ang; } }
  const o = new Float32Array(low.from.length * 3); low.from.forEach((s, i) => { let n = [N[s * 3], N[s * 3 + 1], N[s * 3 + 2]]; if (hypot(...n) < 1e-6) n = [ref[s * 3], ref[s * 3 + 1], ref[s * 3 + 2]]; n = norm3(n); o[i * 3] = n[0]; o[i * 3 + 1] = n[1]; o[i * 3 + 2] = n[2]; }); return o;
}
return { compile, mesh, tidy, unwrap, bake, gameReady, noise, fbm, rgb, srgb, details: Object.keys(DETAIL), version: 1 };
});
