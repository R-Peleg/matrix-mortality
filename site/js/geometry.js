// Cone certificates on the circle of directions.
//
// A certificate piece is a conjunction of atoms [cx, cy, rel], meaning  cx·x + cy·y rel 0
// with rel in  >=, >, =, != .  P is the union of the pieces.  Here a piece becomes
// drawable features on the unit circle S¹ (directions, not lines):
//   {kind: "sector", a, b}   the directions from angle a counter-clockwise to b
//   {kind: "ray", a}         a single direction
//   {kind: "hole", a}        a direction cut out of the surrounding sectors

const TAU = 2 * Math.PI;
export const norm = (a) => ((a % TAU) + TAU) % TAU;
const ang = ([x, y]) => norm(Math.atan2(y, x));

function holds([cx, cy, rel], [x, y]) {
  const f = cx * x + cy * y;
  if (rel === ">=") return f >= 0;
  if (rel === ">") return f > 0;
  if (rel === "=") return f === 0;
  return f !== 0;
}

function holdsStrict([cx, cy, rel], theta) {
  const f = cx * Math.cos(theta) + cy * Math.sin(theta);
  if (rel === "=") return false;
  if (rel === "!=") return true; // strictly between boundary rays, f != 0
  return f > 0;
}

export function pieceFeatures(atoms) {
  const eq = atoms.find((a) => a[2] === "=");
  if (eq) {
    const r = [eq[1], -eq[0]];
    return [r, [-r[0], -r[1]]].filter((v) => atoms.every((a) => holds(a, v))).map((v) => ({ kind: "ray", a: ang(v), v }));
  }
  // boundary rays, exact integer vectors
  const rays = [];
  for (const [cx, cy] of atoms) for (const v of [[cy, -cx], [-cy, cx]]) rays.push({ v, a: ang(v) });
  if (!rays.length) return [{ kind: "sector", a: 0, b: TAU }];
  rays.sort((p, q) => p.a - q.a);
  const uniq = rays.filter((r, i) => i === 0 || Math.abs(r.a - rays[i - 1].a) > 1e-12);
  const out = [];
  uniq.forEach((r, i) => {
    const next = uniq[(i + 1) % uniq.length];
    const b = i + 1 < uniq.length ? next.a : next.a + TAU;
    const mid = (r.a + b) / 2;
    if (atoms.every((at) => holdsStrict(at, mid))) out.push({ kind: "sector", a: r.a, b });
  });
  // boundary directions that are excluded although a neighbouring sector is in P
  for (const r of uniq) {
    if (!atoms.every((at) => holds(at, r.v)) && out.some((s) => near(s.a, r.a) || near(s.b, r.a))) out.push({ kind: "hole", a: r.a });
  }
  return out;
}

const near = (x, y) => Math.abs(norm(x - y + 1e-9) - 1e-9) < 1e-9;

export function certFeatures(pieces) {
  return pieces.flatMap(pieceFeatures);
}

/** Image of a feature under an invertible matrix M = [a, b, c, d] (numbers). */
export function mapFeature(f, M) {
  const [a, b, c, d] = M;
  const mapAngle = (t) => ang([a * Math.cos(t) + b * Math.sin(t), c * Math.cos(t) + d * Math.sin(t)]);
  if (f.kind !== "sector") return { ...f, a: mapAngle(f.a) };
  if (f.b - f.a >= TAU - 1e-9) return { ...f };
  let s = mapAngle(f.a), e = mapAngle(f.b);
  if (a * d - b * c < 0) [s, e] = [e, s];
  if (e <= s + 1e-12) e += TAU;
  return { kind: "sector", a: s, b: e };
}

// ---------------------------------------------------------------- drawing helpers (SVG coords, y down)
export const pt = (t, r) => [Math.cos(t) * r, -Math.sin(t) * r];

export function sectorPath(a, b, r) {
  if (b - a >= TAU - 1e-9) return `M ${r} 0 A ${r} ${r} 0 1 0 ${-r} 0 A ${r} ${r} 0 1 0 ${r} 0 Z`;
  const [x1, y1] = pt(a, r), [x2, y2] = pt(b, r);
  const large = b - a > Math.PI ? 1 : 0;
  return `M 0 0 L ${x1} ${y1} A ${r} ${r} 0 ${large} 0 ${x2} ${y2} Z`;
}

/** Arrow along the rim from angle s to angle t (the shorter way round). */
export function rimArrowPath(s, t, r) {
  let d = norm(t - s);
  if (d > Math.PI) d -= TAU;
  if (Math.abs(d) < 0.02) {
    // a fixed direction: small loop
    const [x, y] = pt(s, r);
    const [ox, oy] = pt(s, r + 14);
    return `M ${x} ${y} C ${ox + 8} ${oy - 8} ${ox - 8} ${oy + 8} ${x + 0.01} ${y + 0.01}`;
  }
  const [x1, y1] = pt(s, r), [x2, y2] = pt(s + d, r);
  return `M ${x1} ${y1} A ${r} ${r} 0 0 ${d > 0 ? 0 : 1} ${x2} ${y2}`;
}
