// Mortal words: as a train of products, or as a compact DAG of shared sub-products.
import * as X from "./mat.js";
import { el, sv, matEl, nameEl, makeDial, NAMES } from "./ui.js";
import { leanPanel, mortalSnippet } from "./lean.js";

const SUB = "₀₁₂₃₄₅₆₇₈₉";
const sub = (n) => String(n).split("").map((d) => SUB[+d]).join("");
const SUP = { 0: "⁰", 1: "¹", 2: "²", 3: "³", 4: "⁴", 5: "⁵", 6: "⁶", 7: "⁷", 8: "⁸", 9: "⁹" };
const sup = (n) => String(n).split("").map((d) => SUP[d]).join("");

export function initSequences(root, { sequences }) {
  const list = sequences.map((s) => ({ ...s }));
  const state = { i: 0, view: "train" };

  const picker = el("div", { class: "seq-picker" });
  const viewBar = el("div", { class: "segmented" });
  const btnTrain = el("button", { type: "button", class: "seg", onclick: () => { state.view = "train"; draw(); } }, "Train");
  const btnDag = el("button", { type: "button", class: "seg", onclick: () => { state.view = "dag"; draw(); } }, "Compact DAG");
  viewBar.append(btnTrain, btnDag);
  const head = el("div", { class: "seq-head" });
  const body = el("div", { class: "seq-body" });
  const leanBox = el("div");
  root.append(picker, el("div", { class: "row spread" }, head, viewBar), body, leanBox);

  function drawPicker() {
    picker.replaceChildren(...list.map((s, i) => el("button", {
      type: "button", class: "seqbtn" + (i === state.i ? " on" : ""), onclick: () => { state.i = i; draw(); },
    }, el("strong", {}, s.word.length), " letters", el("span", { class: "muted small" }, " · " + (s.why || s.method)))));
  }

  function draw() {
    drawPicker();
    btnTrain.setAttribute("aria-pressed", String(state.view === "train"));
    btnDag.setAttribute("aria-pressed", String(state.view === "dag"));
    const s = list[state.i];
    const mats = s.mats.map(X.big);
    const app = [...s.word].reverse();
    head.replaceChildren(
      el("div", { class: "setrow compact" }, mats.map((M, i) => el("span", { class: "setmat" }, nameEl(i), el("span", { class: "eqsign" }, "="), matEl(M, { idx: i })))),
      el("p", { class: "small muted" }, "Set ", el("code", {}, s.id), s.why === "yours" ? " (your solution)" : "", `: a zero product of ${s.word.length} matrices.`),
    );
    body.replaceChildren(state.view === "train" ? trainView(mats, app) : dagView(mats, app));
    const lean = s.lean ?? mortalSnippet(s.id, s.mats, s.word, `### ${s.id}: mortal, by your word of length ${s.word.length}`);
    leanBox.replaceChildren(leanPanel(lean, { title: `Lean 4 proof of this word (${s.word.length} steps)` }).el);
  }

  draw();
  return {
    add(set, word) {
      list.unshift({ id: set.id, mats: set.mats, word, why: "yours" });
      state.i = 0;
      draw();
    },
  };
}

// ---------------------------------------------------------------- train
function rank1Kernels(mats) {
  return mats.flatMap((M, i) => {
    if (X.rank(M) !== 1) return [];
    const [, w] = X.rank1Factors(M);
    return [{ angle: X.bigLineAngle([-w[1], w[0]]), label: "" , i }];
  });
}

function trainView(mats, app) {
  const kernels = rank1Kernels(mats);
  const strip = el("div", { class: "big-train" });
  strip.append(el("div", { class: "train-start" }, "v →"));
  let P = X.I;
  let prevAngle = null;
  app.forEach((m, j) => {
    P = X.mul(mats[m], P);
    const r = X.rank(P);
    const angle = r === 1 ? X.bigLineAngle(X.rank1Factors(P)[0]) : null;
    const dial = makeDial({ size: 64, label: false });
    dial.set({ kernels, current: angle ?? (r === 0 ? prevAngle : null), trail: prevAngle != null && angle != null ? [prevAngle] : [], hit: r === 0 });
    prevAngle = angle ?? prevAngle;
    strip.append(el("div", { class: `step m${m}` + (r === 0 ? " zero" : "") },
      el("div", { class: "step-num muted" }, j + 1),
      el("div", { class: "step-car" }, nameEl(m)),
      el("div", { class: "step-prod" }, matEl(P, { max: 5, cls: r === 0 ? "zero" : "" })),
      dial.svg));
  });
  return el("div", {},
    el("p", { class: "small muted" }, "Read left to right: the matrices act in this order. Under each car: the product so far, and where it points (green) relative to the kernel (red). The last car flattens the green line, which by then lies exactly on the kernel."),
    strip);
}

// ---------------------------------------------------------------- DAG (straight-line program)
/** Grammar compression: runs become powers, pairs that occur twice become shared nodes. */
export function buildDag(app, mats) {
  const nodes = [];
  const memo = new Map();
  const make = (key, node) => {
    if (!memo.has(key)) { node.id = nodes.length; nodes.push(node); memo.set(key, node.id); }
    return memo.get(key);
  };
  let seq = app.map((m) => make("L" + m, { kind: "leaf", m }));
  for (let changed = true; changed;) {
    changed = false;
    const rle = [];
    for (const s of seq) {
      const last = rle[rle.length - 1];
      if (last && last[0] === s) last[1]++;
      else rle.push([s, 1]);
    }
    if (rle.length < seq.length) changed = true;
    seq = rle.map(([s, k]) => (k === 1 ? s : make(`P${s}^${k}`, { kind: "pow", child: s, k })));
    const counts = new Map();
    for (let i = 0; i + 1 < seq.length; i++) {
      const key = seq[i] + "," + seq[i + 1];
      counts.set(key, (counts.get(key) || 0) + 1);
    }
    let best = null, bestCount = 1;
    for (const [key, c] of counts) if (c > bestCount) { best = key; bestCount = c; }
    if (best) {
      // count non-overlapping occurrences while replacing
      const [a, b] = best.split(",").map(Number);
      const out = [];
      let replaced = 0;
      for (let i = 0; i < seq.length; i++) {
        if (i + 1 < seq.length && seq[i] === a && seq[i + 1] === b) { out.push(-1); i++; replaced++; }
        else out.push(seq[i]);
      }
      if (replaced >= 2) {
        const id = make(`Q${a},${b}`, { kind: "pair", left: a, right: b });
        seq = out.map((s) => (s === -1 ? id : s));
        changed = true;
      }
    }
  }
  const rootId = seq.length === 1 ? seq[0] : make("root", { kind: "root", children: seq });
  // values and names
  let pairNo = 0;
  for (const n of nodes) {
    if (n.kind === "leaf") { n.val = mats[n.m]; n.label = nameEl(n.m); n.cost = 0; }
    else if (n.kind === "pow") {
      n.val = X.pow(nodes[n.child].val, n.k);
      n.cost = Math.floor(Math.log2(n.k)) + popcount(n.k) - 1;
    } else if (n.kind === "pair") {
      n.val = X.mul(nodes[n.right].val, nodes[n.left].val);
      n.name = "X" + sub(++pairNo);
      n.cost = 1;
    } else {
      n.val = X.productApplied(n.children.map((c) => nodes[c].val));
      n.cost = n.children.length - 1;
    }
  }
  const short = (id) => {
    const n = nodes[id];
    if (n.kind === "leaf") return NAMES[n.m];
    if (n.kind === "pair") return n.name;
    if (n.kind === "pow") return `${wrap(nodes[n.child])}${sup(n.k)}`;
    return "word";
  };
  const wrap = (n) => (n.kind === "leaf" || n.kind === "pair" ? short(n.id) : `(${short(n.id)})`);
  for (const n of nodes) {
    n.short = short(n.id);
    if (n.kind === "pair") n.def = `${n.name} = ${short(n.right)}·${short(n.left)}`;
    else if (n.kind === "pow") n.def = n.short;
    else if (n.kind === "root") n.def = "word = " + [...n.children].reverse().map(short).join("·");
    else n.def = n.short;
  }
  // levels
  const height = (id) => {
    const n = nodes[id];
    if (n.h != null) return n.h;
    const kids = children(n);
    n.h = kids.length ? 1 + Math.max(...kids.map(height)) : 0;
    return n.h;
  };
  nodes.forEach((n) => height(n.id));
  // first position in the word, for ordering inside a level
  const span = (id) => {
    const n = nodes[id];
    if (n.len != null) return n.len;
    n.len = n.kind === "leaf" ? 1 : n.kind === "pow" ? n.k * span(n.child) : children(n).reduce((s, c) => s + span(c), 0);
    return n.len;
  };
  nodes.forEach((n) => span(n.id));
  const first = new Map();
  const visit = (id, pos) => {
    if (!first.has(id)) first.set(id, pos);
    const n = nodes[id];
    if (n.kind === "pow") visit(n.child, pos);
    else if (n.kind === "pair") { visit(n.left, pos); visit(n.right, pos + nodes[n.left].len); }
    else if (n.kind === "root") { let p = pos; for (const c of n.children) { visit(c, p); p += nodes[c].len; } }
  };
  visit(rootId, 0);
  nodes.forEach((n) => (n.first = first.get(n.id) ?? 0));
  const cost = nodes.reduce((s, n) => s + n.cost, 0);
  return { nodes, rootId, cost };
}

const popcount = (k) => k.toString(2).split("").filter((c) => c === "1").length;
export const children = (n) => (n.kind === "pow" ? [n.child] : n.kind === "pair" ? [n.left, n.right] : n.kind === "root" ? n.children : []);

function dagView(mats, app) {
  const { nodes, rootId, cost } = buildDag(app, mats);
  const levels = [];
  for (const n of nodes) (levels[n.h] ||= []).push(n);
  levels.forEach((row) => row.sort((a, b) => a.first - b.first));
  const NW = 132, NH = 92, GX = 26, GY = 64;
  const width = Math.max(...levels.map((r) => r.length)) * (NW + GX) + GX;
  const height = levels.length * (NH + GY) + 10;
  const pos = new Map();
  levels.forEach((row, h) => {
    const rowW = row.length * (NW + GX) - GX;
    row.forEach((n, j) => pos.set(n.id, { x: (width - rowW) / 2 + j * (NW + GX), y: (levels.length - 1 - h) * (NH + GY) + 4 }));
  });
  const box = el("div", { class: "dag", style: `width:${width}px;height:${height}px` });
  const edges = sv("svg", { class: "dag-edges", width, height, viewBox: `0 0 ${width} ${height}` });
  box.append(edges);
  for (const n of nodes) {
    const p = pos.get(n.id);
    const kids = children(n);
    const mult = new Map();
    kids.forEach((c) => mult.set(c, (mult.get(c) || 0) + 1));
    let j = 0;
    for (const [c, k] of mult) {
      const q = pos.get(c);
      const x1 = p.x + NW / 2 + (kids.length > 1 ? ((j++ / (mult.size - 1 || 1)) - 0.5) * (NW * 0.6) : 0), y1 = p.y + NH;
      const x2 = q.x + NW / 2, y2 = q.y;
      edges.append(sv("path", { d: `M ${x1} ${y1} C ${x1} ${y1 + GY * 0.6} ${x2} ${y2 - GY * 0.6} ${x2} ${y2}`, class: "dag-edge" + (n.kind === "pow" ? " pow" : "") }));
      if (k > 1) edges.append(sv("text", { x: (x1 + x2) / 2 + 6, y: (y1 + y2) / 2, class: "dag-mult" }, "×" + k));
    }
    const reuse = nodes.filter((o) => children(o).includes(n.id)).length;
    box.append(el("div", {
      class: `dag-node ${n.kind}` + (n.kind === "leaf" ? " m" + n.m : "") + (reuse > 1 ? " shared" : ""),
      style: `left:${p.x}px;top:${p.y}px;width:${NW}px;height:${NH}px`,
    },
      el("div", { class: "dag-label" }, n.kind === "leaf" ? nameEl(n.m) : n.def),
      matEl(n.val, { max: 4, cls: X.isZero(n.val) ? "zero" : "" }),
      reuse > 1 ? el("div", { class: "dag-badge" }, `used ${reuse}×`) : null));
  }
  const naive = app.length - 1;
  return el("div", {},
    el("p", { class: "small muted" },
      "The same zero product, computed with as little repetition as possible. Runs of one matrix become powers (computed by repeated squaring), and any pair of factors that shows up more than once becomes one shared node, X₁, X₂, …, computed once. ",
      el("strong", {}, `${naive} multiplications one at a time → ${cost} here.`), " Arrows point from a product down to its factors."),
    el("div", { class: "dag-scroll" }, box));
}
