// Lean 4 snippets: show them, copy them, and open them in the Lean web playground.
//
// A snippet only has the set's definitions and theorem.  The playground gets the preamble
// (Mortality/Basic.lean + Tactic.lean, inlined by pipeline/export_site.py) in front of it,
// so the file there is self-contained and needs nothing but Lean core.
import { el } from "./ui.js";

const PLAYGROUND = "https://live.lean-lang.org/#code=";
let preamble = "";

export function setPreamble(text) {
  preamble = text;
}

export function playgroundUrl(snippet) {
  return PLAYGROUND + encodeURIComponent(preamble + "\n" + snippet);
}

const mat = (m) => "⟨" + m.map(String).join(", ") + "⟩";
const NAMES = ["A", "B", "C", "D"];

function header(id, mats, doc) {
  return [
    `/-! ${doc} -/`,
    `namespace ${id}`,
    "",
    ...mats.map((m, i) => `def M${i} : Mat2 := ${mat(m)}  -- ${NAMES[i]} on the site`),
    "def S : List Mat2 := [" + mats.map((_, i) => `M${i}`).join(", ") + "]",
    "",
  ];
}

/** An unsolved set: both statements, one of which is true. */
export function challengeSnippet(id, mats) {
  return [
    ...header(id, mats, `### ${id}: unsolved
Nobody knows whether this set is mortal: every automatic method failed on it.
Exactly one of the two theorems below is true. Prove it and delete the other.
\`Mortal S\` needs a word whose product is the zero matrix. \`Immortal S\` usually needs an
invariant set of vectors (see \`immortal_of_invariant\` / \`immortal_of_proj_invariant\` above).`),
    "theorem mortal : Mortal S := sorry",
    "theorem immortal : Immortal S := sorry",
    "",
    `end ${id}`,
    "",
  ].join("\n");
}

/** A mortal set whose word is not known yet (the warm-ups): the statement only. */
export function mortalStatement(id, mats) {
  return [...header(id, mats, `### ${id}: mortal, but which word?`), "theorem mortal : Mortal S := sorry", "", `end ${id}`, ""].join("\n");
}

function mul([a, b, c, d], [e, f, g, h]) {
  return [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h];
}

/** `Mortal S` from a word (formal product, left to right), as a chain of single
 *  multiplications, exactly like `mortal_proof` in pipeline/emit_lean.py. */
export function mortalSnippet(id, mats, word, doc) {
  const big = mats.map((m) => m.map(BigInt));
  const names = word.map((i) => `M${i}`);
  const out = [`by\n  refine ⟨[${names.join(", ")}], by decide, ?_⟩`];
  let P = [1n, 0n, 0n, 1n];
  let prev = null;
  for (let k = word.length - 1; k >= 0; k--) {
    P = mul(big[word[k]], P);
    const hw = prev == null ? "(P := Mat2.one) rfl" : prev;
    if (k === 0) out.push(`  exact prod_cons_eq ${hw} (by decide)`);
    else {
      out.push(`  have h${k} : prod [${names.slice(k).join(", ")}] = ${mat(P)} := prod_cons_eq ${hw} (by decide)`);
      prev = `h${k}`;
    }
  }
  return [...header(id, mats, doc ?? `### ${id}: mortal, by a word of length ${word.length}`),
    `theorem mortal : Mortal S := ${out.join("\n")}`, "", `end ${id}`, ""].join("\n");
}

/** A collapsible panel with the snippet and buttons for the playground and the clipboard. */
export function leanPanel(snippet, { title = "Lean 4 proof", open = false, note = null } = {}) {
  const code = el("code", {}, snippet);
  const copyBtn = el("button", { type: "button", class: "btn small" }, "Copy");
  copyBtn.addEventListener("click", async () => {
    try {
      await navigator.clipboard.writeText(preamble + "\n" + snippet);
      copyBtn.textContent = "Copied ✓";
    } catch {
      copyBtn.textContent = "Copy failed";
    }
    setTimeout(() => (copyBtn.textContent = "Copy"), 1500);
  });
  const link = el("a", { class: "btn small primary", href: playgroundUrl(snippet), target: "_blank", rel: "noopener" }, "Open in Lean playground ↗");
  const details = el("details", { class: "lean" },
    el("summary", {}, el("span", { class: "lean-mark" }, "∀"), title),
    note ? el("p", { class: "small muted" }, note) : null,
    el("pre", {}, code),
    el("div", { class: "row" }, link, copyBtn,
      el("span", { class: "small muted" }, "The playground file also contains the definitions and certificate lemmas from Mortality/Basic.lean.")),
  );
  if (open) details.open = true;
  return {
    el: details,
    update(text, opts = {}) {
      snippet = text;
      code.textContent = text;
      link.href = playgroundUrl(text);
      if (opts.title) details.querySelector("summary").lastChild.textContent = opts.title;
    },
  };
}
