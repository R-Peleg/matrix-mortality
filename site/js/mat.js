// Exact 2×2 integer matrix algebra with BigInt.  A matrix is [a, b, c, d] = [[a, b], [c, d]].

export const I = [1n, 0n, 0n, 1n];

export const big = (m) => m.map(BigInt);

export function mul(M, N) {
  const [a, b, c, d] = M, [e, f, g, h] = N;
  return [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h];
}

export function pow(M, k) {
  let R = I, B = M;
  while (k > 0) {
    if (k & 1) R = mul(R, B);
    B = mul(B, B);
    k >>= 1;
  }
  return R;
}

export const det = ([a, b, c, d]) => a * d - b * c;
export const isZero = (M) => M.every((x) => x === 0n);
export const apply = ([a, b, c, d], [x, y]) => [a * x + b * y, c * x + d * y];
export const adj = ([a, b, c, d]) => [d, -b, -c, a];

/** Product of the matrices in *application order*: the first one acts first, so
 *  apply-order [X, Y, Z] means the formal product Z·Y·X. */
export function productApplied(mats) {
  let P = I;
  for (const M of mats) P = mul(M, P);
  return P;
}

export function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

/** Normal form of the line through v ≠ 0: primitive, upper half-plane. */
export function direction([x, y]) {
  const g = gcd(x, y);
  x /= g; y /= g;
  return y > 0n || (y === 0n && x > 0n) ? [x, y] : [-x, -y];
}

/** For a rank-1 matrix: [u, w] with M = u wᵀ, u primitive.  M v = (w·v) u. */
export function rank1Factors(M) {
  const [a, b, c, d] = M;
  const col = a !== 0n || c !== 0n ? [a, c] : [b, d];
  const g = gcd(col[0], col[1]);
  const u = [col[0] / g, col[1] / g];
  const mult = (x, y) => (u[0] !== 0n ? x / u[0] : y / u[1]);
  return [u, [mult(a, c), mult(b, d)]];
}

export const rank = (M) => (isZero(M) ? 0 : det(M) === 0n ? 1 : 2);

/** Angle in [0, π) of the line through v (floats are only for drawing). */
export function lineAngle([x, y]) {
  const a = Math.atan2(Number(y), Number(x));
  return ((a % Math.PI) + Math.PI) % Math.PI;
}

/** Angle of a BigInt vector, safe for huge entries. */
export function vecAngle([x, y]) {
  const scale = (v) => {
    const s = v.toString().replace("-", "");
    return s.length;
  };
  const shift = Math.max(0, Math.max(scale(x), scale(y)) - 15);
  const div = 10n ** BigInt(shift);
  return Math.atan2(Number(y / div), Number(x / div));
}

export function bigLineAngle(v) {
  const a = vecAngle(v);
  return ((a % Math.PI) + Math.PI) % Math.PI;
}

/** Short form of a big integer: exact up to `max` digits, else 1.23e45. */
export function fmt(x, max = 7) {
  const s = x.toString();
  const neg = s[0] === "-";
  const digits = neg ? s.slice(1) : s;
  if (digits.length <= max) return s;
  return (neg ? "−" : "") + digits[0] + "." + digits.slice(1, 3) + "e" + (digits.length - 1);
}

export const sign = (x) => (x > 0n ? 1 : x < 0n ? -1 : 0);

export function describe(M) {
  const d = det(M);
  if (isZero(M)) return { kind: "zero", text: "the zero matrix" };
  if (d === 0n) return { kind: "rank1", text: "rank 1: flattens the plane onto a line" };
  const t = M[0] + M[3];
  const disc = t * t - 4n * d;
  if (M[1] === 0n && M[2] === 0n && M[0] === M[3]) return { kind: "scalar", text: `det ${d}, a pure scaling` };
  if (disc < 0n) {
    const r = (t * t) * 1n;
    const finite = r === 0n || r === d || r === 2n * d || r === 3n * d;
    return { kind: "elliptic", text: finite ? `det ${d}, a rotation (finite order up to scale)` : `det ${d}, rotates by an irrational angle` };
  }
  if (disc === 0n) return { kind: "parabolic", text: `det ${d}, a shear` };
  return { kind: "hyperbolic", text: `det ${d}, stretches one direction, squeezes another` };
}
