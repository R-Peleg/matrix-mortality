// Small DOM / SVG helpers shared by every view.
import { fmt } from "./mat.js";

export const NAMES = ["A", "B", "C", "D"];
const SVGNS = "http://www.w3.org/2000/svg";

export function el(tag, attrs = {}, ...children) {
  const node = document.createElement(tag);
  setAttrs(node, attrs);
  for (const c of children.flat(Infinity)) if (c != null && c !== false) node.append(c instanceof Node ? c : String(c));
  return node;
}

export function sv(tag, attrs = {}, ...children) {
  const node = document.createElementNS(SVGNS, tag);
  setAttrs(node, attrs);
  for (const c of children.flat(Infinity)) if (c != null && c !== false) node.append(c instanceof Node ? c : String(c));
  return node;
}

function setAttrs(node, attrs) {
  for (const [k, v] of Object.entries(attrs)) {
    if (v == null || v === false) continue;
    if (k === "class") node.setAttribute("class", v);
    else if (k.startsWith("on")) node.addEventListener(k.slice(2), v);
    else if (k === "text") node.textContent = v;
    else if (k === "html") node.innerHTML = v;
    else node.setAttribute(k, v);
  }
}

/** A 2×2 matrix in brackets.  `M` may hold numbers or BigInts. */
export function matEl(M, { idx = null, max = 7, cls = "" } = {}) {
  const cells = M.map((x) => {
    const s = typeof x === "bigint" ? fmt(x, max) : String(x);
    const full = String(x);
    return el("span", { class: "cell", title: s !== full ? full : null }, s.replace("-", "−"));
  });
  return el("span", { class: `mat ${cls} ${idx != null ? "m" + idx : ""}` }, cells);
}

export function nameEl(i, exp = 1) {
  return el("span", { class: `mname m${i}` }, NAMES[i], exp > 1 ? el("sup", {}, exp) : null);
}

/** Formal product in the usual right-to-left reading from cars in application order. */
export function formulaEl(cars) {
  const out = el("span", { class: "formula" });
  const rev = [...cars].reverse();
  rev.forEach((c, j) => {
    if (j) out.append(el("span", { class: "dot" }, "·"));
    out.append(nameEl(c.m, c.k));
  });
  if (!cars.length) out.append(el("span", { class: "muted" }, "I"));
  return out;
}

export function pct(x, total) {
  const p = (100 * x) / total;
  return (p < 1 ? p.toFixed(2) : p.toFixed(1)) + "%";
}

export const nf = new Intl.NumberFormat("en-US");

/* ------------------------------------------------------------------ the dial
 * The plane, seen as lines through the origin.  Every line is a diameter of the circle.
 */
export function makeDial({ size = 260, label = true } = {}) {
  const R = 100;
  const svg = sv("svg", { class: "dial", viewBox: "-150 -130 300 260", width: size, height: size, role: "img" });
  svg.append(
    sv("circle", { r: R, class: "dial-rim" }),
    sv("line", { x1: -R, y1: 0, x2: R, y2: 0, class: "dial-axis" }),
    sv("line", { x1: 0, y1: -R, x2: 0, y2: R, class: "dial-axis" }),
  );
  const layer = sv("g");
  svg.append(layer);
  const diam = (theta, cls, r = R) => {
    const x = Math.cos(theta) * r, y = -Math.sin(theta) * r;
    return sv("line", { x1: -x, y1: -y, x2: x, y2: y, class: cls });
  };
  return {
    svg,
    R,
    diam,
    /** kernels: [{angle, label}], current: angle|null, trail: [angle], ghost: angle|null */
    set({ kernels = [], current = null, trail = [], ghost = null, starts = [], hit = false, extra = [] }) {
      layer.replaceChildren();
      trail.forEach((t, j) => {
        const line = diam(t, "dial-trail");
        line.style.opacity = String(0.12 + (0.5 * (j + 1)) / trail.length);
        layer.append(line);
      });
      for (const s of starts) layer.append(diam(s, "dial-start"));
      for (const k of kernels) {
        layer.append(diam(k.angle, "dial-kernel" + (hit ? " hit" : "")));
        if (label && k.label) {
          // label the end of the kernel line in the upper half, anchored away from the circle
          const t = k.angle, c = Math.cos(t);
          const x = c * (R + 6), y = -Math.sin(t) * (R + 6) - 4;
          layer.append(sv("text", { x, y, class: "dial-label kernel", "text-anchor": c > 0.25 ? "start" : c < -0.25 ? "end" : "middle" }, k.label));
        }
      }
      if (ghost != null) layer.append(diam(ghost, "dial-ghost"));
      if (current != null) {
        layer.append(diam(current, "dial-current" + (hit ? " hit" : "")));
        const x = Math.cos(current) * R, y = -Math.sin(current) * R;
        layer.append(sv("circle", { cx: x, cy: y, r: 4.5, class: "dial-tip" }), sv("circle", { cx: -x, cy: -y, r: 4.5, class: "dial-tip" }));
      }
      for (const e of extra) layer.append(e);
      layer.append(sv("circle", { r: 3, class: "dial-origin" }));
    },
  };
}

/** Degrees between two lines (angles mod π), in [0, 90]. */
export function lineGap(a, b) {
  let d = Math.abs(a - b) % Math.PI;
  if (d > Math.PI / 2) d = Math.PI - d;
  return (d * 180) / Math.PI;
}

export function tabs(container, items, onSelect, initial = 0) {
  const bar = el("div", { class: "tabs", role: "tablist" });
  const buttons = items.map((label, i) =>
    el("button", { class: "tab", role: "tab", type: "button", onclick: () => select(i) }, label),
  );
  bar.append(...buttons);
  container.append(bar);
  function select(i) {
    buttons.forEach((b, j) => b.setAttribute("aria-selected", String(i === j)));
    onSelect(i);
  }
  select(initial);
  return select;
}
