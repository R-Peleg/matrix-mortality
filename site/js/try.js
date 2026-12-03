// "Try it": build a product of the set's matrices by dragging, and try to reach zero.
import * as X from "./mat.js";
import { el, matEl, nameEl, formulaEl, makeDial, lineGap, NAMES, nf } from "./ui.js";
import { leanPanel, challengeSnippet, mortalStatement, mortalSnippet } from "./lean.js";

const MAX_EXP = 999;
const store = {
  get(k, d) { try { return JSON.parse(localStorage.getItem(k)) ?? d; } catch { return d; } },
  set(k, v) { try { localStorage.setItem(k, JSON.stringify(v)); } catch { /* private mode */ } },
};

/** Cars in application order -> word in the data's convention (formal product, left to right). */
export function carsToWord(cars) {
  const seq = [];
  for (const c of cars) for (let j = 0; j < c.k; j++) seq.push(c.m);
  return seq.reverse();
}

export function wordToCars(word) {
  const cars = [];
  for (const m of [...word].reverse()) {
    const last = cars[cars.length - 1];
    if (last && last.m === m) last.k++;
    else cars.push({ m, k: 1 });
  }
  return cars;
}

function normalize(cars) {
  const out = [];
  for (const c of cars) {
    const last = out[out.length - 1];
    if (last && last.m === c.m) last.k = Math.min(MAX_EXP, last.k + c.k);
    else if (c.k > 0) out.push({ ...c });
  }
  return out;
}

export function initTry(root, { holdouts, warmups, stats, onSolved }) {
  const state = { mode: "unsolved", set: null, cars: [], level: 0, solvedLevels: new Set(store.get("mm-warm", [])) };
  let mats = [];

  // ---------------------------------------------------------------- layout
  const modeBar = el("div", { class: "modebar" });
  const btnUnsolved = el("button", { class: "seg", type: "button", onclick: () => setMode("unsolved") }, "Unsolved sets");
  const btnWarm = el("button", { class: "seg", type: "button", onclick: () => setMode("warmup") }, "Warm-up puzzles");
  modeBar.append(el("div", { class: "segmented" }, btnUnsolved, btnWarm));

  const setInfo = el("div", { class: "setinfo" });
  const levelBar = el("div", { class: "levels" });
  const palette = el("div", { class: "palette" });
  const train = el("div", { class: "train", "aria-label": "Your product, in the order the matrices act" });
  const trainWrap = el("div", { class: "train-wrap" },
    el("div", { class: "train-hint" }, "Drag matrices here, or click them. The vector enters on the left and passes through each car in turn."),
    train);
  const controls = el("div", { class: "train-controls" },
    el("button", { type: "button", class: "btn", onclick: () => { popLast(); } }, "⌫ Undo"),
    el("button", { type: "button", class: "btn", onclick: () => { state.cars = []; render(); } }, "Clear"),
  );
  const solutionBtn = el("button", { type: "button", class: "btn ghost", onclick: showSolution }, "Show a solution");
  controls.append(solutionBtn);

  const productBox = el("div", { class: "product" });
  const dial = makeDial({ size: 250 });
  const dialRead = el("div", { class: "dial-read" });
  const banner = el("div", { class: "banner", hidden: true });
  const lean = leanPanel("", { title: "This challenge in Lean 4" });

  root.append(
    modeBar,
    el("div", { class: "try-top" }, setInfo, levelBar),
    palette,
    trainWrap,
    controls,
    banner,
    el("div", { class: "try-grid" },
      el("div", { class: "card" }, el("h4", {}, "The product so far"), productBox),
      el("div", { class: "card dial-card" },
        el("h4", {}, "Where it points"),
        el("div", { class: "dial-row" }, dial.svg, dialRead))),
    lean.el,
  );

  // ---------------------------------------------------------------- sets
  function pickHoldout(id) {
    const rows = holdouts.rows;
    const row = (id && rows.find((r) => r[0] === id)) || rows[Math.floor(Math.random() * rows.length)];
    const flat = row[2];
    return { id: row[0], weight: row[1], mats: [0, 1, 2].map((i) => flat.slice(4 * i, 4 * i + 4)), rotation: !!row[3] };
  }

  function loadSet(set) {
    state.set = set;
    mats = set.mats.map(X.big);
    state.cars = [];
    banner.hidden = true;
    renderPalette();
    renderInfo();
    render();
  }

  function setMode(mode, opts = {}) {
    state.mode = mode;
    btnUnsolved.setAttribute("aria-pressed", String(mode === "unsolved"));
    btnWarm.setAttribute("aria-pressed", String(mode === "warmup"));
    solutionBtn.hidden = mode !== "warmup";
    if (mode === "unsolved") {
      loadSet(pickHoldout(opts.id));
      if (!opts.keepHash) history.replaceState(null, "", "#try=" + state.set.id);
    } else {
      loadLevel(opts.level ?? firstUnsolvedLevel());
    }
  }

  function firstUnsolvedLevel() {
    const i = warmups.findIndex((w) => !state.solvedLevels.has(w.id));
    return i < 0 ? 0 : i;
  }

  function loadLevel(i) {
    state.level = i;
    loadSet({ ...warmups[i], solvable: true });
  }

  function renderInfo() {
    setInfo.replaceChildren();
    levelBar.replaceChildren();
    const s = state.set;
    if (state.mode === "unsolved") {
      setInfo.append(
        el("p", {}, el("strong", {}, "Nobody knows whether this set is mortal. "),
          `It is one of ${nf.format(holdouts.rows.length)} sets of three matrices with entries in [−2, 2] that every automatic method in this project failed to decide. `,
          `Up to symmetry it stands for ${nf.format(s.weight)} sets.`,
          s.rotation ? " One of its matrices turns the plane by an irrational angle, so no cone argument can ever settle it." : ""),
        el("div", { class: "row" },
          el("button", { type: "button", class: "btn", onclick: () => setMode("unsolved") }, "↻ Another unsolved set"),
          el("span", { class: "muted small" }, "id ", el("code", {}, s.id))),
      );
    } else {
      const w = warmups[state.level];
      setInfo.append(el("p", {},
        el("strong", {}, `Puzzle ${state.level + 1} of ${warmups.length}. `),
        `This set is mortal: some product of ${w.word.length} matrices is zero. Can you find one?`,
        state.level === 0 ? ` Hint: start with ${rank1Names()}, steer the green line onto the red one, then finish with ${rank1Names()} again.` : ""));
      warmups.forEach((wu, i) => {
        levelBar.append(el("button", {
          type: "button", class: "lvl" + (i === state.level ? " on" : "") + (state.solvedLevels.has(wu.id) ? " done" : ""),
          title: `${wu.word.length} matrices`, onclick: () => loadLevel(i),
        }, String(i + 1)));
      });
    }
  }

  function renderPalette() {
    palette.replaceChildren();
    mats.forEach((M, i) => {
      const d = X.describe(M);
      const card = el("div", { class: `pcard m${i}`, tabindex: 0, role: "button", "aria-label": `Add ${NAMES[i]}` },
        el("div", { class: "pcard-head" }, nameEl(i), el("span", { class: "key" }, NAMES[i].toLowerCase())),
        matEl(M, { idx: i }),
        el("div", { class: "pcard-desc" }, d.text));
      card.addEventListener("pointerdown", (e) => startDrag(e, { from: "palette", m: i }, card));
      card.addEventListener("keydown", (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); append(i); } });
      card.addEventListener("pointerenter", () => { hoverGhost = i; renderDial(); });
      card.addEventListener("pointerleave", () => { hoverGhost = null; renderDial(); });
      palette.append(card);
    });
  }

  // ---------------------------------------------------------------- editing
  function append(m) {
    state.cars = normalize([...state.cars, { m, k: 1 }]);
    render(true);
  }

  function popLast() {
    const last = state.cars[state.cars.length - 1];
    if (!last) return;
    if (last.k > 1) last.k--;
    else state.cars.pop();
    render();
  }

  function showSolution() {
    if (state.mode !== "warmup") return;
    state.cars = wordToCars(warmups[state.level].word);
    render();
  }

  // ---------------------------------------------------------------- drag & drop (pointer events: mouse + touch)
  let drag = null;
  let hoverGhost = null;

  function startDrag(e, payload, source) {
    if (e.button !== 0) return;
    const start = { x: e.clientX, y: e.clientY };
    let moved = false;
    let ghost = null;
    const move = (ev) => {
      if (!moved && Math.hypot(ev.clientX - start.x, ev.clientY - start.y) < 6) return;
      if (!moved) {
        moved = true;
        ghost = source.cloneNode(true);
        ghost.classList.add("drag-ghost");
        document.body.append(ghost);
        source.classList.add("dragging");
        drag = { payload, index: null };
      }
      ghost.style.left = ev.clientX + "px";
      ghost.style.top = ev.clientY + "px";
      drag.index = dropIndex(ev.clientX, ev.clientY);
      renderTrain();
    };
    const up = () => {
      window.removeEventListener("pointermove", move);
      window.removeEventListener("pointerup", up);
      window.removeEventListener("pointercancel", up);
      source.classList.remove("dragging");
      if (ghost) ghost.remove();
      if (!moved) {
        if (payload.from === "palette") append(payload.m);
        return;
      }
      const { index } = drag;
      drag = null;
      let cars = [...state.cars];
      if (payload.from === "train") {
        const [car] = cars.splice(payload.i, 1);
        if (index != null) cars.splice(index > payload.i ? index - 1 : index, 0, car);
      } else if (index != null) {
        cars.splice(index, 0, { m: payload.m, k: 1 });
      }
      state.cars = normalize(cars);
      render(true);
    };
    window.addEventListener("pointermove", move);
    window.addEventListener("pointerup", up);
    window.addEventListener("pointercancel", up);
  }

  function dropIndex(x, y) {
    const r = trainWrap.getBoundingClientRect();
    if (y < r.top - 30 || y > r.bottom + 30 || x < r.left - 30 || x > r.right + 30) return null;
    const cars = [...train.querySelectorAll(".car")];
    for (let i = 0; i < cars.length; i++) {
      const b = cars[i].getBoundingClientRect();
      if (x < b.left + b.width / 2) return i;
    }
    return cars.length;
  }

  // ---------------------------------------------------------------- compute + render
  let lastProduct = X.I;

  function compute() {
    // unit steps, so the dial can draw the path the image line takes
    let P = X.I;
    const trail = [];
    let steps = 0;
    for (const c of state.cars) {
      const M = mats[c.m];
      if (c.k > 40) {
        // jump most of a long power at once
        P = X.mul(X.pow(M, c.k - 20), P);
        for (let j = 0; j < 20; j++) { P = X.mul(M, P); if (X.rank(P) === 1) trail.push(imageAngle(P)); }
      } else {
        for (let j = 0; j < c.k; j++) { P = X.mul(M, P); if (X.rank(P) === 1) trail.push(imageAngle(P)); }
      }
      steps += c.k;
    }
    return { P, trail: trail.slice(-30, -1), steps };
  }

  function imageAngle(P) {
    const [u] = X.rank1Factors(P);
    return X.bigLineAngle(u);
  }

  function kernels() {
    return mats.flatMap((M, i) => {
      if (X.rank(M) !== 1) return [];
      const [, w] = X.rank1Factors(M);
      return [{ i, w, angle: X.bigLineAngle([-w[1], w[0]]), label: `ker ${NAMES[i]}` }];
    });
  }

  function render(justAdded = false) {
    renderTrain(justAdded);
    const { P, trail, steps } = compute();
    lastProduct = P;
    lastTrail = trail;
    renderProduct(P, steps);
    renderDial();
    checkWin(P, steps);
  }

  let lastTrail = [];

  function renderTrain(justAdded = false) {
    train.replaceChildren();
    train.append(el("div", { class: "train-start", title: "The vector enters here" }, "v →"));
    const idx = drag?.index;
    state.cars.forEach((c, i) => {
      if (idx === i) train.append(el("div", { class: "drop-marker" }));
      const car = el("div", { class: `car m${c.m}` + (justAdded && i === state.cars.length - 1 ? " pop" : "") },
        el("div", { class: "car-name" }, nameEl(c.m, c.k)),
        el("div", { class: "car-exp" },
          el("button", { type: "button", class: "mini", "aria-label": "fewer", onclick: (e) => { e.stopPropagation(); c.k > 1 ? c.k-- : state.cars.splice(i, 1); render(); } }, "−"),
          el("button", { type: "button", class: "mini", "aria-label": "more", onclick: (e) => { e.stopPropagation(); c.k = Math.min(MAX_EXP, c.k + 1); render(); } }, "+")),
      );
      car.addEventListener("pointerdown", (e) => { if (!e.target.closest("button")) startDrag(e, { from: "train", i, m: c.m }, car); });
      train.append(car, el("span", { class: "car-link" }, "→"));
    });
    if (idx === state.cars.length) train.append(el("div", { class: "drop-marker" }));
    if (!state.cars.length && idx == null) train.append(el("div", { class: "train-empty" }, "empty: the product is the identity I"));
    train.append(el("div", { class: "train-end" }, state.cars.length ? "= product" : ""));
    if (justAdded) requestAnimationFrame(() => { train.scrollLeft = train.scrollWidth; });
  }

  function renderProduct(P, steps) {
    productBox.replaceChildren();
    const digits = Math.max(...P.map((x) => x.toString().replace("-", "").length));
    productBox.append(
      el("div", { class: "eq" }, formulaEl(state.cars), el("span", { class: "eqsign" }, "="), matEl(P, { max: 14, cls: X.isZero(P) ? "zero" : "" })),
      el("p", { class: "muted small" },
        steps ? `${steps} matri${steps === 1 ? "x" : "ces"}` : "no matrices yet",
        digits > 14 ? `; entries have up to ${digits} digits (hover for the exact value)` : "",
        "."),
    );
    const r = X.rank(P);
    let msg;
    if (r === 0) msg = "Zero!";
    else if (r === 2) msg = steps ? `Still invertible (det ${X.fmt(X.det(P), 12)}). Only a rank-1 matrix can lose information, so the product needs ${rank1Names()}.` : `Start with ${rank1Names()}, the matrix that flattens the plane onto a line.`;
    else msg = "Rank 1: everything is squashed onto one line (green on the dial). Now steer it.";
    productBox.append(el("p", { class: "status" }, msg));
  }

  function rank1Names() {
    return kernels().map((k) => NAMES[k.i]).join(" or ");
  }

  function renderDial() {
    const P = lastProduct;
    const ks = kernels();
    const r = X.rank(P);
    let current = null, ghost = null;
    if (r === 1) current = imageAngle(P);
    if (hoverGhost != null) {
      const Q = X.mul(mats[hoverGhost], P);
      if (X.rank(Q) === 1) ghost = imageAngle(Q);
    }
    const hit = r === 1 && ks.some((k) => {
      const [u] = X.rank1Factors(P);
      return k.w[0] * u[0] + k.w[1] * u[1] === 0n;
    });
    dial.set({ kernels: ks, current, trail: r === 1 ? lastTrail : [], ghost, hit });

    dialRead.replaceChildren();
    dialRead.append(el("p", { class: "legend" },
      el("span", { class: "sw kernel" }), "red: the kernel line of the rank-1 matrix: the vectors it sends to 0"));
    dialRead.append(el("p", { class: "legend" },
      el("span", { class: "sw current" }), "green: the line the whole plane has been squashed onto"));
    if (r === 1) {
      const [u] = X.rank1Factors(P);
      for (const k of ks) {
        const dot = k.w[0] * u[0] + k.w[1] * u[1];
        const gap = lineGap(current, k.angle);
        dialRead.append(el("p", { class: "readout" + (dot === 0n ? " ok" : "") },
          dot === 0n
            ? el("span", {}, `Green is on ker ${NAMES[k.i]}. Add `, nameEl(k.i), " to reach zero.")
            : el("span", {}, `Off ker ${NAMES[k.i]} by ${gap < 0.01 ? gap.toExponential(1) : gap.toFixed(2)}°. `,
                el("span", { class: "muted" }, `${NAMES[k.i]} would leave a factor of ${X.fmt(dot, 10)}.`))));
      }
    } else if (r === 2) {
      dialRead.append(el("p", { class: "muted small" }, "No green line yet: the product is still invertible."));
    }
  }

  let leanKey = null;
  function updateLean(word) {
    const s = state.set;
    const key = s.id + "|" + (word ? word.join(",") : state.mode);
    if (key === leanKey) return;
    leanKey = key;
    if (word) {
      lean.update(mortalSnippet(s.id, s.mats, word, `### ${s.id}: mortal, by a word found on the site (${word.length} matrices)`),
        { title: "Your word, as a Lean 4 proof" });
      lean.el.open = true;
    } else if (state.mode === "unsolved") {
      lean.update(challengeSnippet(s.id, s.mats), { title: "This open problem in Lean 4: prove one of two theorems" });
    } else {
      lean.update(mortalStatement(s.id, s.mats), { title: "This puzzle in Lean 4" });
    }
  }

  function checkWin(P, steps) {
    const won = X.isZero(P) && steps > 0;
    updateLean(won ? carsToWord(state.cars) : null);
    if (!won) { banner.hidden = true; return; }
    const word = carsToWord(state.cars);
    banner.hidden = false;
    banner.replaceChildren();
    if (state.mode === "warmup") {
      state.solvedLevels.add(warmups[state.level].id);
      store.set("mm-warm", [...state.solvedLevels]);
      const next = state.level + 1 < warmups.length;
      banner.className = "banner win";
      banner.append(
        el("strong", {}, `Zero, in ${steps} steps.`),
        steps < warmups[state.level].word.length ? " That's shorter than the computer's word, which shouldn't happen. Tell us!" : "",
        " ",
        next ? el("button", { type: "button", class: "btn primary", onclick: () => loadLevel(state.level + 1) }, "Next puzzle →")
          : el("button", { type: "button", class: "btn primary", onclick: () => setMode("unsolved") }, "Now try an unsolved set →"),
        " ",
        el("a", { href: "#sequences", onclick: () => onSolved?.(state.set, word) }, "see your word as a train"),
      );
      renderInfo();
    } else {
      banner.className = "banner win big";
      const text = `Set ${state.set.id} = ${JSON.stringify(state.set.mats)}\nword (formal product, left to right) = ${JSON.stringify(word)}`;
      banner.append(
        el("strong", {}, "You reached zero on a set nobody had solved!"),
        el("p", {}, "This set is mortal, and your word proves it. Copy it and share it with the project:"),
        el("pre", {}, text),
        el("button", { type: "button", class: "btn primary", onclick: () => navigator.clipboard?.writeText(text) }, "Copy"),
        " ",
        el("a", { href: "#sequences", onclick: () => onSolved?.(state.set, word) }, "see it as a train"),
      );
    }
  }

  // keyboard: a / b / c add a matrix, Backspace undoes
  window.addEventListener("keydown", (e) => {
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    if (e.target.closest?.("input, textarea, select")) return;
    const r = root.getBoundingClientRect();
    if (r.bottom < 0 || r.top > innerHeight) return;
    const i = NAMES.slice(0, mats.length).map((n) => n.toLowerCase()).indexOf(e.key.toLowerCase());
    if (i >= 0) { append(i); e.preventDefault(); }
    else if (e.key === "Backspace") { popLast(); e.preventDefault(); }
  });

  const m = location.hash.match(/^#try=(K\d_\d+)/);
  setMode("unsolved", { id: m?.[1], keepHash: !m });
  // links elsewhere on the page that lead here in a given mode, e.g. "the unsolved sets"
  document.addEventListener("click", (e) => {
    const link = e.target.closest?.("[data-try-mode]");
    if (link && link.dataset.tryMode !== state.mode) setMode(link.dataset.tryMode);
  });

  return { setMode };
}
