// One card per decision method, each with a worked example from the data.
import * as X from "./mat.js";
import { el, sv, matEl, nameEl, makeDial, tabs, pct, nf, NAMES } from "./ui.js";
import { leanPanel } from "./lean.js";
import { certFeatures, mapFeature, sectorPath, rimArrowPath, pt, norm } from "./geometry.js";

export function initMethods(root, { examples, stats, lean }) {
  const total = stats.raw_total;
  const share = (keys) => {
    const n = keys.reduce((s, k) => s + (stats.raw[k] || 0), 0);
    return el("p", { class: "share" }, `Decides ${nf.format(n)} sets (${pct(n, total)} of all ${nf.format(total)}).`);
  };

  const cards = [
    { label: "Determinant", build: () => detCard(share(["all_invertible"]), lean.determinant) },
    { label: "Word search", build: () => exampleCard(examples.orbit_bfs, (r) => searchFigure(r), searchText, share(["orbit_bfs"])) },
    { label: "Finite orbit", build: () => exampleCard(examples.lines, coneFigure, linesText, share(["lines"])) },
    { label: "Avoided lines", build: () => exampleCard(examples.colines, coneFigure, colinesText, share(["colines"])) },
    { label: "Invariant cones", build: () => exampleCard(examples.arcs, coneFigure, arcsText, share(["arcs"])) },
    { label: "Mod n", build: () => exampleCard(examples.mod, modFigure, modText, share(["mod"])) },
    { label: "Meet in the middle", build: () => exampleCard(examples.mitm, mitmFigure, mitmText, share(["mitm"])) },
    { label: "By hand", build: () => handCard(lean) },
  ];
  const body = el("div", { class: "method-body" });
  const built = new Map();
  tabs(root, cards.map((c) => c.label), (i) => {
    if (!built.has(i)) built.set(i, cards[i].build());
    body.replaceChildren(built.get(i));
  });
  root.append(body);
}

// ---------------------------------------------------------------- shared bits
function setRow(mats) {
  return el("div", { class: "setrow" },
    mats.map((m, i) => el("div", { class: "setmat" }, nameEl(i), el("span", { class: "eqsign" }, "="), matEl(m, { idx: i }),
      el("div", { class: "muted small" }, X.describe(X.big(m)).text))));
}

function exampleCard(list, figure, text, shareEl) {
  let i = 0;
  const box = el("div", { class: "method" });
  const draw = () => {
    const r = list[i];
    box.replaceChildren(
      el("div", { class: "method-text" }, text(r), shareEl),
      el("div", { class: "method-example" },
        el("div", { class: "example-head" },
          el("span", { class: "muted small" }, `Example ${i + 1} of ${list.length}: set `, el("code", {}, r.id)),
          list.length > 1 ? el("button", { type: "button", class: "btn small", onclick: () => { i = (i + 1) % list.length; draw(); } }, "Another example →") : null),
        setRow(r.mats),
        figure(r),
        leanPanel(r.lean, { title: "Lean 4 proof of this example", note: leanNote(r) }).el),
    );
  };
  if (!list?.length) return el("p", { class: "muted" }, "No example in the exported data.");
  draw();
  return box;
}

function rank1Info(mats) {
  return mats.flatMap((m, i) => {
    const M = X.big(m);
    if (X.rank(M) !== 1) return [];
    const [u, w] = X.rank1Factors(M);
    return [{ i, u, w, uAngle: X.bigLineAngle(u), kAngle: X.bigLineAngle([-w[1], w[0]]) }];
  });
}

const vec = (v) => `(${v.map((x) => String(x).replace("-", "−")).join(", ")})`;

// ---------------------------------------------------------------- determinant
function detCard(shareEl, leanText) {
  const mats = [[1, 1, 0, 1], [0, -1, 1, 0], [2, 1, 0, 1]];
  const out = el("div", { class: "word-demo" });
  const roll = () => {
    const n = 3 + Math.floor(Math.random() * 5);
    const word = Array.from({ length: n }, () => Math.floor(Math.random() * 3));
    const P = word.reduce((P, m) => X.mul(P, X.big(mats[m])), X.I);
    const dets = word.map((m) => X.det(X.big(mats[m])));
    out.replaceChildren(
      el("div", { class: "eq" },
        el("span", { class: "formula" }, word.map((m, j) => [j ? el("span", { class: "dot" }, "·") : null, nameEl(m)])),
        el("span", { class: "eqsign" }, "="), matEl(P)),
      el("p", {}, "det = ", dets.map((d, j) => [j ? " × " : "", String(d).replace("-", "−")]), ` = ${String(X.det(P)).replace("-", "−")}, `,
        el("strong", {}, "not 0"), ", so the product is not the zero matrix."),
    );
  };
  roll();
  return el("div", { class: "method" },
    el("div", { class: "method-text" },
      el("p", {}, "The determinant of a product is the product of the determinants: det(XY) = det X · det Y. The zero matrix has determinant 0."),
      el("p", {}, "So if every matrix in the set has a nonzero determinant (is ", el("em", {}, "invertible"), "), then no product can ever be zero. The set is immortal, and the proof is one line."),
      el("p", {}, "This settles more than half of all sets. It only works when no matrix in the set is singular, though. Every other method on this page is about sets that do contain a singular matrix."),
      shareEl),
    el("div", { class: "method-example" },
      el("div", { class: "example-head" }, el("span", { class: "muted small" }, "A set of three invertible matrices"),
        el("button", { type: "button", class: "btn small", onclick: roll }, "Random word ↻")),
      setRow(mats), out,
      leanPanel(leanText, { title: "Lean 4 proof of this example",
        note: "P = all nonzero vectors. An invertible matrix never sends a nonzero vector to 0, and omega checks that for each matrix." }).el));
}

// ---------------------------------------------------------------- word search (mortal)
function searchText(r) {
  const info = rank1Info(r.mats)[0];
  return el("div", {},
    el("p", {}, "Every interesting set contains a ", el("em", {}, "rank-1"), " matrix: one that flattens the whole plane onto a single line. ",
      `Here that's ${NAMES[info.i]}: it sends every vector onto the line through ${vec(info.u)}, and it sends the vectors on its `,
      el("span", { class: "kernel-text" }, "kernel line"), " to zero."),
    el("p", {}, "A product of invertible matrices is never zero. So a zero product has to flatten twice. After the first flattening, the other matrices must carry the ",
      el("span", { class: "image-text" }, "image line"), " exactly onto the kernel line, so the second flattening wipes it out."),
    el("p", {}, "So the computer does a breadth-first search over lines: it applies every matrix to every line it has already reached, until it hits a kernel. Step through the word it found:"),
  );
}

function journey(r) {
  // application order: the first matrix acts first
  const app = [...r.word].reverse();
  const mats = r.mats.map(X.big);
  const info = rank1Info(r.mats);
  const states = [];
  let P = X.I;
  for (const m of app) {
    P = X.mul(mats[m], P);
    states.push({ m, P, angle: X.rank(P) === 1 ? X.bigLineAngle(X.rank1Factors(P)[0]) : null });
  }
  return { app, mats, info, states };
}

function searchFigure(r) {
  const J = journey(r);
  const dial = makeDial({ size: 240 });
  const strip = el("div", { class: "mini-train" });
  const caption = el("p", { class: "small" });
  const slider = el("input", { type: "range", min: 1, max: J.states.length, value: 1, "aria-label": "step" });
  const show = (k) => {
    const s = J.states[k - 1];
    strip.replaceChildren(...J.states.map((st, j) => el("span", { class: `chip m${st.m}` + (j < k ? " on" : "") + (j === k - 1 ? " cur" : "") }, NAMES[st.m])));
    const trail = J.states.slice(0, k - 1).map((x) => x.angle).filter((x) => x != null);
    const hit = X.isZero(s.P);
    dial.set({ kernels: J.info.map((x) => ({ angle: x.kAngle, label: "ker " + NAMES[x.i] })), current: s.angle ?? (hit ? trail[trail.length - 1] : null), trail, hit });
    caption.replaceChildren(
      `After ${k} step${k > 1 ? "s" : ""}: `,
      hit ? el("strong", {}, "the product is the zero matrix.") : s.angle == null ? "still invertible." : "the plane is flattened onto the green line.",
    );
  };
  slider.addEventListener("input", () => show(+slider.value));
  show(1);
  const play = el("button", { type: "button", class: "btn small", onclick: () => animateSlider(slider, show) }, "▶ Play");
  return el("div", { class: "figure" }, strip, el("div", { class: "row" }, play, slider), el("div", { class: "fig-row" }, dial.svg, caption));
}

function animateSlider(slider, show) {
  let k = 1;
  const max = +slider.max;
  const tick = () => {
    slider.value = k;
    show(k);
    if (k++ < max) setTimeout(tick, Math.max(120, 2400 / max));
  };
  tick();
}

// ---------------------------------------------------------------- cone certificates
function linesText(r) {
  const n = r.cert.pieces.length;
  return el("div", {},
    el("p", {}, "To prove a set is ", el("em", {}, "immortal"), " you need a reason why ", el("em", {}, "no"), " word works, however long. The tool used here is an ",
      el("strong", {}, "invariant region"), ": a set P of vectors that contains the image line, contains no kernel vector, and that every matrix maps into itself. Then every product keeps the image inside P, and so away from zero."),
    el("p", {}, `The simplest P: in this example the image line has only ${n} places it can ever go. The invertible matrices just shuffle these ${n} lines among themselves (click a matrix to see where each line goes), and none of them is the kernel.`),
  );
}

function colinesText(r) {
  return el("div", {},
    el("p", {}, "The mirror image of a finite orbit. Run the search ", el("em", {}, "backwards"), ": collect every line that some product sends onto the kernel. ",
      "If that collection is finite and does not contain the image line, then P = everything ", el("em", {}, "except"), " those lines is invariant."),
    el("p", {}, "The shaded region is P. The gaps are the forbidden lines. Click a matrix: its image of P (darker) still avoids every gap."),
  );
}

function arcsText() {
  return el("div", {},
    el("p", {}, "Usually the image line has infinitely many places it can go. But they may stay inside a ", el("strong", {}, "cone"),
      ": a wedge between two rays, together with its mirror image through the origin. If every matrix maps the cone into the cone, and the kernel lies outside it, then the set is immortal."),
    el("p", {}, "The computer looks at where the orbit of the image line piles up and wraps cones around those spots. It widens them, or snaps their edges onto fixed lines of the matrices, until the cone is mapped into itself. Lean then checks the inequalities with ", el("code", {}, "omega"), "."),
    el("p", {}, "Click a matrix to see its image of the cone (darker) inside the cone."),
  );
}

function coneFigure(r) {
  const features = certFeatures(r.cert.pieces);
  const info = rank1Info(r.mats);
  const R = 100;
  const svg = sv("svg", { class: "dial cone", viewBox: "-160 -140 320 280", width: 300, height: 263 });
  svg.append(sv("defs", {}, sv("marker", { id: "arrowhead-" + r.id, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 6, markerHeight: 6, orient: "auto-start-reverse" },
    sv("path", { d: "M 0 0 L 10 5 L 0 10 z", class: "arrowhead" }))));
  const base = sv("g"), over = sv("g", { class: "overlay" }), top = sv("g");
  svg.append(sv("circle", { r: R, class: "dial-rim" }), base, over, top);

  const drawFeatures = (g, fs, cls) => {
    for (const f of fs) {
      if (f.kind === "sector") g.append(sv("path", { d: sectorPath(f.a, f.b, R), class: `sector ${cls}` }));
      else if (f.kind === "ray") { const [x, y] = pt(f.a, R); g.append(sv("line", { x1: 0, y1: 0, x2: x, y2: y, class: `ray ${cls}` })); }
    }
    for (const f of fs) if (f.kind === "hole") { const [x, y] = pt(f.a, R); g.append(sv("line", { x1: 0, y1: 0, x2: x, y2: y, class: "hole" })); }
  };
  drawFeatures(base, features, "p");
  for (const k of info) {
    for (const s of [k.kAngle, k.kAngle + Math.PI]) {
      const [x, y] = pt(s, R + 6);
      top.append(sv("line", { x1: 0, y1: 0, x2: x, y2: y, class: "dial-kernel" }));
    }
    const [lx, ly] = pt(k.kAngle, R + 12);
    const c = Math.cos(k.kAngle);
    top.append(sv("text", { x: lx, y: ly - 4, class: "dial-label kernel", "text-anchor": c > 0.25 ? "start" : c < -0.25 ? "end" : "middle" }, "ker " + NAMES[k.i]));
    for (const s of [k.uAngle, k.uAngle + Math.PI]) {
      const [x, y] = pt(s, R);
      top.append(sv("circle", { cx: x, cy: y, r: 4, class: "dial-tip" }));
    }
  }
  top.append(sv("circle", { r: 3, class: "dial-origin" }));

  const caption = el("p", { class: "small" }, "Light: the region P. Red: kernel lines, which P must avoid. Green dots: the image line, which P must contain. White gaps: lines that P leaves out.");
  const buttons = r.mats.map((m, i) => el("button", { type: "button", class: `btn small mbtn m${i}`, onclick: () => showImage(i) }, "apply ", nameEl(i)));
  const showImage = (i) => {
    buttons.forEach((b, j) => b.classList.toggle("on", i === j));
    over.replaceChildren();
    const M = r.mats[i];
    if (X.det(X.big(M)) === 0n) {
      const k = info.find((x) => x.i === i);
      drawFeatures(over, [{ kind: "ray", a: k.uAngle }, { kind: "ray", a: k.uAngle + Math.PI }], "img");
      caption.replaceChildren(nameEl(i), ` flattens everything onto the line through ${vec(k.u)}, which lies in P. (The factor in front, which may be negative, doesn't matter.)`);
      return;
    }
    const img = features.map((f) => mapFeature(f, M));
    drawFeatures(over, img, "img");
    // arrows on the rim: where each boundary direction goes (upper half only; P is symmetric)
    const marker = `url(#arrowhead-${r.id})`;
    const ends = [];
    for (const f of features) {
      if (f.kind === "ray" || f.kind === "hole") ends.push(f.a);
      else if (f.b - f.a < 2 * Math.PI - 1e-9) ends.push(f.a, f.b);
    }
    const seen = new Set();
    for (const a of ends) {
      const key = norm(a).toFixed(6);
      if (seen.has(key) || norm(a) >= Math.PI - 1e-9) continue;
      seen.add(key);
      const [b] = [mapFeature({ kind: "ray", a }, M).a];
      over.append(sv("path", { d: rimArrowPath(a, b, R + 8), class: "rim-arrow", "marker-end": marker }));
    }
    caption.replaceChildren("Dark: ", nameEl(i), "(P), the image of P. It sits inside P, so applying ", nameEl(i), " never leaves P.");
  };
  return el("div", { class: "figure" }, el("div", { class: "row" }, buttons), el("div", { class: "fig-row" }, svg, caption));
}

// ---------------------------------------------------------------- mod n
function modText(r) {
  const { n } = r.cert;
  return el("div", {},
    el("p", {}, "Forget the actual numbers and keep only their remainders mod ", el("strong", {}, n),
      `. Every vector becomes one of the ${n * n} cells of the ${n}×${n} grid. The highlighted cells are P: the start vector lands there, the invertible matrices map highlighted cells to highlighted cells, and the zero cell is not highlighted.`),
    el("p", {}, "The rank-1 matrix needs one more check: it sends v to (w·v)·u, and that factor w·v must not vanish mod ", n,
      ". It doesn't, on every highlighted cell. Since remainders can't tell a product apart from its pieces, no product reaches the zero cell, so none is the zero matrix."),
    el("p", {}, "This works even when the image line spins around densely, where no cone can help. It is a purely arithmetic invariant."),
  );
}

function modFigure(r) {
  const { n, residues, start, steps } = r.cert;
  const C = Math.min(44, Math.floor(260 / n));
  const W = n * C;
  const pad = 22;
  const svg = sv("svg", { class: "grid", viewBox: `${-pad} ${-8} ${W + pad + 8} ${W + pad + 8}`, width: W + pad + 8, height: W + pad + 8 });
  const cx = (x) => x * C + C / 2, cy = (y) => W - (y * C + C / 2);
  const inP = new Set(residues.map(([x, y]) => `${x},${y}`));
  const id = "mod-" + r.id;
  svg.append(sv("defs", {}, sv("marker", { id, viewBox: "0 0 10 10", refX: 8, refY: 5, markerWidth: 5, markerHeight: 5, orient: "auto-start-reverse" },
    sv("path", { d: "M 0 0 L 10 5 L 0 10 z", class: "arrowhead" }))));
  for (let x = 0; x < n; x++) for (let y = 0; y < n; y++) {
    const on = inP.has(`${x},${y}`);
    svg.append(sv("rect", { x: x * C + 1, y: W - (y + 1) * C + 1, width: C - 2, height: C - 2, rx: 4, class: "gcell" + (on ? " on" : "") + (x === 0 && y === 0 ? " zero" : "") }));
  }
  svg.append(sv("text", { x: cx(0), y: cy(0), class: "gzero", "text-anchor": "middle", "dominant-baseline": "central" }, "0"));
  const s0 = [((start[0] % n) + n) % n, ((start[1] % n) + n) % n];
  svg.append(sv("circle", { cx: cx(s0[0]), cy: cy(s0[1]), r: C * 0.34, class: "gstart" }));
  for (let k = 0; k < n; k++) {
    svg.append(sv("text", { x: cx(k), y: W + 14, class: "gaxis", "text-anchor": "middle" }, k));
    svg.append(sv("text", { x: -10, y: cy(k), class: "gaxis", "text-anchor": "middle", "dominant-baseline": "central" }, k));
  }
  svg.append(sv("text", { x: W, y: W + 14, class: "gaxis", "text-anchor": "end", dx: 14 }, "x"), sv("text", { x: -10, y: -0, class: "gaxis", "text-anchor": "middle" }, "y"));
  const over = sv("g");
  svg.append(over);
  const caption = el("p", { class: "small" }, `Cells (x mod ${n}, y mod ${n}). Highlighted: P. Ring: the start vector. Click a matrix.`);
  const buttons = r.mats.map((m, i) => el("button", { type: "button", class: `btn small mbtn m${i}`, onclick: () => show(i) }, "apply ", nameEl(i)));
  const mod = (v) => ((v % n) + n) % n;
  const arrow = (x1, y1, x2, y2) => {
    if (x1 === x2 && y1 === y2) {
      const X1 = cx(x1), Y1 = cy(y1) - C * 0.3;
      return sv("path", { d: `M ${X1 - 5} ${Y1} C ${X1 - 14} ${Y1 - 18} ${X1 + 14} ${Y1 - 18} ${X1 + 5} ${Y1}`, class: "garrow", "marker-end": `url(#${id})` });
    }
    const [X1, Y1, X2, Y2] = [cx(x1), cy(y1), cx(x2), cy(y2)];
    const dx = X2 - X1, dy = Y2 - Y1, L = Math.hypot(dx, dy);
    const sh = C * 0.3;
    const [ax, ay, bx, by] = [X1 + (dx / L) * sh, Y1 + (dy / L) * sh, X2 - (dx / L) * sh, Y2 - (dy / L) * sh];
    const mx = (ax + bx) / 2 - (dy / L) * 10, my = (ay + by) / 2 + (dx / L) * 10;
    return sv("path", { d: `M ${ax} ${ay} Q ${mx} ${my} ${bx} ${by}`, class: "garrow", "marker-end": `url(#${id})` });
  };
  const show = (i) => {
    buttons.forEach((b, j) => b.classList.toggle("on", i === j));
    over.replaceChildren();
    const st = steps[i];
    if (st[0] === "lin") {
      const [, c, [a, b, cc, d]] = st;
      for (const [x, y] of residues) over.append(arrow(x, y, mod(a * x + b * y), mod(cc * x + d * y)));
      caption.replaceChildren(nameEl(i), c !== 1 ? ` = ${c} × ${JSON.stringify([[a, b], [cc, d]])}. The factor ${c} is only a scalar, so the arrows show the matrix without it. ` : " maps each highlighted cell to a highlighted cell. ",
        "No arrow ends at 0.");
    } else {
      const [, u, w] = st;
      for (const [x, y] of residues) {
        const f = mod(w[0] * x + w[1] * y);
        over.append(sv("text", { x: cx(x) + C * 0.28, y: cy(y) + C * 0.3, class: "gval", "text-anchor": "middle" }, f));
        over.append(arrow(x, y, mod(u[0]), mod(u[1])));
      }
      caption.replaceChildren(nameEl(i), ` = u wᵀ with u = ${vec(u)}, w = ${vec(w)} sends v to (w·v)·u. Small numbers: w·v mod ${n}. None is 0, and every arrow lands on u, which is in P.`);
    }
  };
  return el("div", { class: "figure" }, el("div", { class: "row" }, buttons), el("div", { class: "fig-row" }, svg, caption));
}

// ---------------------------------------------------------------- meet in the middle
function mitmText(r) {
  return el("div", {},
    el("p", {}, "Some zero words are long: this one has ", el("strong", {}, r.word.length), " letters. With two invertible matrices there are 2ⁿ words of length n: about a million at length 20, and a trillion at length 40. The plain search runs out of budget at around 11 steps."),
    el("p", {}, "So the search runs from both ends. ", el("span", { class: "image-text" }, "Forwards"), " from the image line, applying the matrices. ",
      el("span", { class: "back-text" }, "Backwards"), " from the kernel line, applying their inverses: these are the lines that some product carries onto the kernel. ",
      "When the two searches reach a common line, the two halves join into one zero word. Each side only has to go half as deep."),
  );
}

function mitmFigure(r) {
  const J = journey(r);
  const inner = J.app.slice(1, -1); // generator steps between the two flattenings
  const m = inner.length;
  const fwd = [], bwd = [];
  const first = J.info.find((x) => x.i === J.app[0]), last = J.info.find((x) => x.i === J.app[J.app.length - 1]);
  let v = first.u;
  fwd.push(X.bigLineAngle(v));
  for (const g of inner) { v = X.apply(J.mats[g], v); fwd.push(X.bigLineAngle(v)); }
  let k = [-last.w[1], last.w[0]];
  bwd.unshift(X.bigLineAngle(k));
  for (const g of [...inner].reverse()) { k = X.apply(X.adj(J.mats[g]), k); bwd.unshift(X.bigLineAngle(k)); }
  const half = Math.ceil(m / 2);
  const dial = makeDial({ size: 240 });
  const slider = el("input", { type: "range", min: 0, max: half, value: 0, "aria-label": "depth" });
  const caption = el("p", { class: "small" });
  const strip = el("div", { class: "mini-train" });
  const show = (t) => {
    const f = fwd.slice(0, t + 1), b = bwd.slice(m - t);
    const met = t >= half;
    const extra = b.map((a, j) => { const line = dial.diam(a, "dial-back"); line.style.opacity = String(0.25 + (0.6 * (b.length - j)) / b.length); return line; });
    dial.set({ kernels: [{ angle: last.kAngle, label: "ker " + NAMES[last.i] }], current: f[f.length - 1], trail: f.slice(0, -1), extra, hit: met });
    strip.replaceChildren(...J.app.map((g, j) => {
      const fwdOn = j === 0 || (j >= 1 && j <= t);
      const bwdOn = j === J.app.length - 1 || (j >= J.app.length - 1 - t && j < J.app.length - 1);
      return el("span", { class: `chip m${g}` + (fwdOn ? " on" : "") + (bwdOn ? " back" : "") }, NAMES[g]);
    }));
    caption.replaceChildren(
      met ? el("strong", {}, "The searches meet: the green line is on the orange trail. ") : `Both searches at depth ${t}. `,
      "Green: forward from the image line. Orange: backward from the kernel.");
  };
  slider.addEventListener("input", () => show(+slider.value));
  show(0);
  return el("div", { class: "figure" }, strip, el("div", { class: "row" }, el("span", { class: "small muted" }, "depth"), slider), el("div", { class: "fig-row" }, dial.svg, caption));
}

// ---------------------------------------------------------------- by hand
function handCard(lean) {
  const mats = [[1, -2, 0, 1], [1, 2, -2, -2], [2, -2, -2, 2]];
  const P = (x, y) => (mod2(x) === 1 && mod2(y) === 0) || (y === -1 && x >= 1 && mod2(x) === 1);
  const N = 7, S = 17;
  const W = (2 * N + 1) * S;
  const svg = sv("svg", { class: "grid lattice", viewBox: `${-W / 2 - 4} ${-W / 2 - 4} ${W + 8} ${W + 8}`, width: W + 8, height: W + 8 });
  const X0 = (x) => x * S, Y0 = (y) => -y * S;
  svg.append(sv("line", { x1: X0(-N), y1: 0, x2: X0(N), y2: 0, class: "dial-axis" }), sv("line", { x1: 0, y1: Y0(-N), x2: 0, y2: Y0(N), class: "dial-axis" }));
  svg.append(sv("line", { x1: X0(-N), y1: Y0(-N), x2: X0(N), y2: Y0(N), class: "dial-kernel" }));
  for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) {
    svg.append(sv("circle", { cx: X0(x), cy: Y0(y), r: P(x, y) ? 4 : 1.6, class: P(x, y) ? "lp on" : "lp" }));
  }
  const over = sv("g");
  svg.append(over);
  const caption = el("p", { class: "small" }, "Dots: the vectors in P. Red: the kernel line of C, through (1, 1). Click a matrix to see where it sends the dots of P.");
  const buttons = mats.map((m, i) => el("button", { type: "button", class: `btn small mbtn m${i}`, onclick: () => show(i) }, "apply ", nameEl(i)));
  const show = (i) => {
    buttons.forEach((b, j) => b.classList.toggle("on", i === j));
    over.replaceChildren();
    const [a, b, c, d] = mats[i];
    for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) {
      if (!P(x, y)) continue;
      let [X1, Y1] = [a * x + b * y, c * x + d * y];
      if (i === 2) { const f = 2 * (x - y); X1 /= f; Y1 /= f; }
      if (Math.abs(X1) <= N && Math.abs(Y1) <= N) over.append(sv("circle", { cx: X0(X1), cy: Y0(Y1), r: 6.5, class: "lp img" }));
    }
    caption.replaceChildren(i === 2
      ? ["C sends (x, y) to 2(x − y)·(1, −1). On P the factor 2(x − y) is never 0, and (1, −1) is in P."]
      : ["Rings: the images of the dots, wherever they land in view. Every ring sits on a dot of P."]);
  };
  return el("div", { class: "method" },
    el("div", { class: "method-text" },
      el("p", {}, "When every automatic method fails, a person can still find an invariant. This set beat all of them. The image line's orbit creeps 2-adically toward the kernel line, so no residue set mod n works, and the cone search found nothing either."),
      el("p", {}, "The invariant mixes both kinds: ", el("code", {}, "(x odd ∧ y even) ∨ (y = −1 ∧ x ≥ 1 ∧ x odd)"),
        ". The condition x ≥ 1 is an inequality, and that is exactly what cuts out the kernel. Lean checks every case with ", el("code", {}, "omega"), " (", el("code", {}, "Scratch/K3_0300641.lean"), ")."),
      el("p", {}, "Thousands of sets are still waiting for an argument like this. The ", el("a", { href: "#try", "data-try-mode": "unsolved" }, "unsolved sets"), " in the Try it section above are exactly those."),
    ),
    el("div", { class: "method-example" }, setRow(mats),
      el("div", { class: "figure" }, el("div", { class: "row" }, buttons), el("div", { class: "fig-row" }, svg, caption)),
      leanPanel(lean.hand, { title: "Lean 4 proof, written by hand", note: `From ${lean.hand_file}.` }).el));
}

const mod2 = (x) => ((x % 2) + 2) % 2;

function leanNote(r) {
  if (r.word) return "The word is checked one multiplication at a time; each step is a `decide` on a literal product.";
  if (r.cert?.kind === "mod") return "Every side condition is a finite computation mod n, closed by `decide`.";
  return "P is written as linear (in)equalities. For each matrix and each piece of P, `omega` checks that the image lands in P.";
}
