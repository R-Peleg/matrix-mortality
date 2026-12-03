import * as X from "./mat.js";
import { el, matEl, nf, pct } from "./ui.js";
import { initTry } from "./try.js";
import { initMethods } from "./methods.js";
import { initSequences } from "./sequences.js";
import { setPreamble } from "./lean.js";

async function load(path) {
  const res = await fetch(path);
  if (!res.ok) throw new Error(`${path}: ${res.status}`);
  return res.json();
}

function intro(stats) {
  const A = [1n, 0n, 0n, 0n], B = [0n, 1n, 1n, 0n];
  const AB = X.mul(A, B);
  document.getElementById("intro-example").append(
    el("div", { class: "eq" },
      el("span", { class: "mname m0" }, "A"), el("span", { class: "eqsign" }, "="), matEl(A, { idx: 0 }),
      el("span", { class: "gap" }),
      el("span", { class: "mname m1" }, "B"), el("span", { class: "eqsign" }, "="), matEl(B, { idx: 1 })),
    el("div", { class: "eq" },
      el("span", { class: "mname m0" }, "A"), el("span", { class: "dot" }, "·"), el("span", { class: "mname m1" }, "B"),
      el("span", { class: "dot" }, "·"), el("span", { class: "mname m0" }, "A"), el("span", { class: "eqsign" }, "="),
      matEl(AB), el("span", { class: "dot" }, "·"), matEl(A, { idx: 0 }), el("span", { class: "eqsign" }, "="),
      matEl(X.mul(AB, A), { cls: "zero" })),
  );
  const total = stats.raw_total;
  const open = stats.raw.unresolved || 0;
  const mortal = (stats.raw.orbit_bfs || 0) + (stats.raw.mitm || 0);
  document.getElementById("intro-stats").append(
    el("div", { class: "stat" }, el("div", { class: "big" }, nf.format(total)), el("div", {}, "sets of three matrices with entries in [−2, 2]")),
    el("div", { class: "stat" }, el("div", { class: "big" }, pct(total - open, total)), el("div", {}, "decided, each with a computer-checked proof")),
    el("div", { class: "stat" }, el("div", { class: "big" }, pct(mortal, total)), el("div", {}, "are mortal; the rest of the decided sets are immortal")),
    el("div", { class: "stat open" }, el("div", { class: "big" }, nf.format(stats.holdout_reps)),
      el("div", {}, `sets are still open, up to symmetry (${nf.format(open)} counting every variant). Nobody knows the answer.`)),
  );
}

async function main() {
  const [site, holdouts, preamble] = await Promise.all([
    load("data/site.json"), load("data/holdouts.json"),
    fetch("data/preamble.lean").then((r) => (r.ok ? r.text() : "")),
  ]);
  setPreamble(preamble);
  intro(site.stats);
  const seq = initSequences(document.getElementById("sequences-root"), site);
  initTry(document.getElementById("try-root"), {
    holdouts, warmups: site.warmups, stats: site.stats,
    onSolved: (set, word) => seq.add(set, word),
  });
  initMethods(document.getElementById("methods-root"), site);
  if (location.hash.startsWith("#try=")) document.getElementById("try").scrollIntoView();
}

main().catch((err) => {
  document.querySelector("main").prepend(el("p", { class: "wrap error" }, "Could not load the data: " + err.message +
    ". If you opened this file directly, serve the folder instead, e.g. `python3 -m http.server -d site`."));
});
