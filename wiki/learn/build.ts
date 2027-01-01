// build.ts. Renders the mini-book as a single index.html and stages the
// self-contained static bundle into dist/ (only the referenced HTML, CSS, JS,
// woff2 fonts, and WebP/PNG plates — no source masters or scratch).
import { chapters, type VectorStep } from "./src/chapters";
import { walkthroughs, counterExcerpt } from "./src/walkthroughs";
import { mkdirSync, rmSync } from "fs";
import { dirname, join } from "path";

const esc = (s: string) =>
  s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

// Reader prose: escape, then set `backticked` spans in the code font.
const pro = (s: string) => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");

// Syntax highlighting for Omega source lines.
const KW = new Set([
  "use", "data", "case", "machine", "match", "transition", "let", "mutable",
  "public", "boundary", "trait", "reaches", "satisfies", "requires",
  "ensures", "where", "in", "as", "blocks", "suspends", "crashes", "terminates", "by", "domain", "move", "access",
]);
const TY = new Set([
  "u8", "u16", "u32", "u64", "i32", "i64", "bool", "bool1", "bool8", "Wrapping", "Saturating",
  "Trapping", "copy", "true", "false", "result", "Console", "StandardInput", "StandardOutput", "ProcessExit",
  "Build", "BuildPlan", "BuildProduct", "Source", "linear", "ProgramEntry", "DroppedBy",
]);

function syn(raw: string): string {
  const ci = raw.indexOf("//");
  if (ci >= 0) {
    return `${syn(raw.slice(0, ci))}<span class="tk-cm">${esc(raw.slice(ci))}</span>`;
  }
  let out = "";
  let i = 0;
  while (i < raw.length) {
    if (raw[i] === '"') {
      let j = i + 1;
      while (j < raw.length && raw[j] !== '"') j++;
      out += `<span class="tk-st">${esc(raw.slice(i, j + 1))}</span>`;
      i = j + 1;
    } else if (raw[i] === ":" && raw[i + 1] === ":") {
      out += "::&#8203;";
      i += 2;
    } else if (/[A-Za-z_]/.test(raw[i])) {
      let j = i + 1;
      while (j < raw.length && /[A-Za-z0-9_]/.test(raw[j])) j++;
      const w = raw.slice(i, j);
      if (KW.has(w)) out += `<span class="tk-kw">${w}</span>`;
      else if (TY.has(w)) out += `<span class="tk-ty">${w}</span>`;
      else out += w;
      i = j;
    } else if (/[0-9]/.test(raw[i])) {
      let j = i + 1;
      while (j < raw.length && /[A-Za-z0-9_]/.test(raw[j])) j++;
      out += `<span class="tk-nu">${raw.slice(i, j)}</span>`;
      i = j;
    } else {
      out += esc(raw[i]);
      i++;
    }
  }
  return out;
}

// Read a WebP's true dimensions so every plate keeps its own aspect ratio;
// hardcoding one size is how plates get squeezed.
async function dims(src: string): Promise<string> {
  const f = Bun.file(src);
  if (!(await f.exists())) return "";
  const b = new Uint8Array(await f.arrayBuffer());
  if (b[0] !== 0x52 || b[8] !== 0x57) return ""; // not RIFF/WEBP; omit attrs
  const fmt = String.fromCharCode(b[12], b[13], b[14], b[15]);
  let w = 0, h = 0;
  if (fmt === "VP8X") {
    w = 1 + (b[24] | (b[25] << 8) | (b[26] << 16));
    h = 1 + (b[27] | (b[28] << 8) | (b[29] << 16));
  } else if (fmt === "VP8 ") {
    w = b[26] | ((b[27] & 0x3f) << 8);
    h = b[28] | ((b[29] & 0x3f) << 8);
  } else if (fmt === "VP8L") {
    const v = b[21] | (b[22] << 8) | (b[23] << 16) | (b[24] << 24);
    w = (v & 0x3fff) + 1;
    h = ((v >> 14) & 0x3fff) + 1;
  }
  return w && h ? `width="${w}" height="${h}"` : "";
}

function rail() {
  const items = [
    `<a href="#frontispiece"><span class="rnum">✦</span>Introduction</a>`,
    ...chapters.map(
      (c) =>
        `<a href="#${c.id}"><span class="rnum">${c.num}</span>${esc(c.title)}</a>`
    ),
    `<a href="#glossary"><span class="rnum">§</span>Glossary</a>`,
    `<a href="#endpaper"><span class="rnum">❦</span>Illustrations</a>`,
    `<a href="#colophon"><span class="rnum">❧</span>About this guide</a>`,
  ];
  return `<nav class="rail"><a class="rail-brand" href="#frontispiece">LEARN<br>OMEGA</a>${items.join("")}</nav>`;
}

function codeCard(
  code: string,
  highlight: number[] = [],
  keysByLine: Map<number, number[]> = new Map(),
  opts: { filename?: string; reject?: string } = {}
) {
  const rows = code.split("\n").map((line, i) => {
    const n = i + 1;
    const hl = highlight.includes(n) ? " hl" : "";
    const keys = keysByLine.get(n);
    const chips = keys
      ? `<span class="lnkeys">${keys.map((k) => `<span class="key">${k}</span>`).join("")}</span>`
      : "";
    const anno = keys ? " anno" : "";
    // Leading indentation becomes padding (in ch of the code font) rather than spaces,
    // so a narrow screen can't break a line inside its indent, and wrapped rows hang
    // under their own line instead of falling back to the card's left edge.
    const indent = line.length - line.trimStart().length;
    const body = line.slice(indent);
    // A key rides with the last token of its line so a wrap can't strand it
    // alone on a row; only the final word/punctuation is glued so longer paths
    // can still break cleanly at `::`.
    const glue = keys ? Math.max(body.trimEnd().length - 8, body.search(/[A-Za-z0-9_"')\];]+\s*$/)) : -1;
    const text = glue >= 0
      ? `${syn(body.slice(0, glue))}<span class="lntail">${syn(body.slice(glue))}${chips}</span>`
      : `${syn(body) || " "}${chips}`;
    const style = indent ? ` style="--indent:${indent}ch"` : "";
    return `<div class="ln${hl}${anno}" data-line="${n}"><span class="lnn">${n}</span><span class="lnt"${style}>${text}</span></div>`;
  });
  const head = opts.filename
    ? `<div class="code-head"><span class="code-file">${esc(opts.filename)}</span>
        <a class="save-file" aria-label="Save ${opts.filename}" download="${opts.filename}" href="data:text/plain;charset=utf-8,${encodeURIComponent(code + "\n")}">Save file</a></div>`
    : opts.reject
      ? `<div class="code-head"><span class="code-file">Expected rejection</span></div>`
      : "";
  const kindCls = opts.reject ? " diag-card" : "";
  return `<div class="figure code-card${kindCls}">${head}<div class="rows">${rows.join("")}</div></div>`;
}

function tableCard(head: string[], rows: string[][]) {
  const h = `<tr>${head.map((c) => `<th>${pro(c)}</th>`).join("")}</tr>`;
  const b = rows
    .map((r) => `<tr>${r.map((c) => `<td>${pro(c)}</td>`).join("")}</tr>`)
    .join("");
  return `<div class="figure table-card"><table><thead>${h}</thead><tbody>${b}</tbody></table></div>`;
}

function vectorCard(steps: VectorStep[]) {
  const slots = Math.max(...steps.map((step) => step.capacity));
  const rows = steps.map(({ action, block, values, capacity }) => {
    const cells = Array.from({ length: capacity }, (_, i) =>
      i < values.length ? `<span>${values[i]}</span>` : '<span class="spare"></span>'
    );
    return `<li><strong>${esc(action)}</strong>
      <div class="vector-counts">Block ${esc(block)} · Length ${values.length} · Capacity ${capacity}</div>
      <div class="vector-slots">${cells.join("")}</div></li>`;
  });
  return `<ol class="figure vector-card" style="--slots:${slots}">${rows.join("")}</ol>`;
}

function withdrawalCard() {
  return `<div class="figure prose-card withdrawal">
    <div hidden>
      <label>Balance <input type="range" min="0" max="255" value="30" id="balance"><span>30</span></label>
      <label>Amount <input type="range" min="0" max="255" value="31" id="amount"><span>31</span></label>
    </div>
    <output for="balance amount">31 ≤ 30 is false. The balance stays at 30.</output>
  </div>`;
}

function proseCard(text: string) {
  return `<div class="figure prose-card">${pro(text)}</div>`;
}

function staff(s: (typeof chapters)[0]["staves"][0]) {
  // Each wired note gets a marginalia key: a circled numeral rendered at the
  // end of its code line and beside the note, joined across the gutter by a
  // subtle SVG leader curve on desktop.
  const keysByLine = new Map<number, number[]>();
  let k = 0;
  const noteKeys = s.notes.map((n) => {
    if (!n.for) return 0;
    k += 1;
    keysByLine.set(n.for, [...(keysByLine.get(n.for) ?? []), k]);
    return k;
  });
  const fig =
    s.figure.kind === "code"
      ? codeCard(s.figure.code, s.figure.highlight, keysByLine, {
          filename: s.figure.filename,
          reject: s.figure.reject,
        })
      : s.figure.kind === "table"
        ? tableCard(s.figure.head, s.figure.rows)
        : s.figure.kind === "vector"
          ? vectorCard(s.figure.steps)
          : s.figure.kind === "withdrawal"
            ? withdrawalCard()
            : proseCard(s.figure.text);
  const notes = s.notes
    .map((n, i) => {
      const key = noteKeys[i];
      const mark = key ? `<span class="nkey">${key}</span>` : `<span class="ndot"></span>`;
      return `<div class="note"${n.for ? ` data-for="${n.for}"` : ""}>${mark}<p>${pro(n.text)}</p></div>`;
    })
    .join("");
  const wires = k > 0 ? `<svg class="wires" aria-hidden="true"></svg>` : "";
  return `<section class="staff">${s.title ? `<h3 class="staff-title">${esc(s.title)}</h3>` : ""}
    <div class="staff-grid">${fig}${wires}<div class="notes">${notes}</div></div></section>`;
}

// Reference the original figure instead of maintaining a second copy of its code.
function walkthrough(id: string) {
  const lesson = walkthroughs[id];
  if (!lesson) throw Error(`Missing walkthrough for ${id}`);
  const source = lesson.source ?? id;
  const figure = chapters.find(c => c.id === source)?.staves.find(s => s.figure.kind === "code")?.figure;
  const code = source === "ch-2" ? "\n".repeat(7) + counterExcerpt
    : figure?.kind === "code" ? figure.code : "";
  const lines = code.split("\n");
  const { runs, fields, nodes, layout } = lesson;
  if (!runs.length || runs.some(run => !run.steps.length) ||
      (nodes.length !== 4 && !(nodes.length === 6 && layout === "path"))) {
    throw Error(`Invalid walkthrough layout or empty example in ${id}`);
  }
  const steps = runs.flatMap(run => run.steps);
  for (const [line, node, values] of steps) {
    if (!lesson.lines.includes(line) || !lines[line - 1]?.trim() || !nodes[node] || values.length !== fields.length) {
      throw Error(`Invalid walkthrough step in ${id} at line ${line}`);
    }
  }
  const rows = lesson.lines.map((n, i) => {
    if (!lines[n - 1]?.trim() || n <= lesson.lines[i - 1]) throw Error(`Invalid excerpt in ${id} at line ${n}`);
    const gap = i && n !== lesson.lines[i - 1] + 1 ? " gap" : "";
    const context = steps.some(s => s[0] === n) ? "" : " context";
    return `<div class="walk-line${gap}${context}" data-n="${n}"><span>${syn(lines[n - 1])}</span></div>`;
  }).join("");
  // Leave every possible caption in the same grid cell to reserve the tallest
  // one at the current width, even before playback starts.
  const captions = steps.map(([, , , heading, why]) =>
    `<div class="walk-caption"><strong>${esc(heading)}</strong><p>${esc(why)}</p></div>`
  ).join("");
  const labels = runs.map(run => `<span>${esc(run.label)}</span>`).join("");
  const data = { nodes, layout, runs: runs.map(run => run.steps.map(([line, node, values, , , cells]) =>
    ({ line, node, values, cells }))) };
  return `<section class="walk" id="${id}-demo" aria-label="${esc(lesson.title)}">
    <header>
      <div><h3>${esc(lesson.title)}</h3><div class="walk-label">${labels}</div></div>
      <div class="walk-controls">
        <label><span>Speed</span> <output>1×</output><input aria-label="Playback speed" type="range" min="0" max="10" value="3"></label>
        <button type="button" data-action="play">Play</button>
        <button type="button" data-action="prev" aria-label="Previous step">‹</button>
        <span class="walk-step" role="progressbar" aria-label="Walkthrough step" aria-valuemin="1"></span>
        <button type="button" data-action="next" aria-label="Next step">›</button>
      </div>
    </header>
    <div class="walk-body">
      <div class="walk-code" aria-label="Source excerpt">${rows}</div>
      <div class="walk-visual">
        <div class="walk-board">
          <div class="walk-fields">${fields.map(f => `<div>${esc(f)}<b>—</b></div>`).join("")}</div>
${steps.some(s => s[5]) ? '<div class="walk-cells" aria-label="Buffer slots"></div>' : ""}
          <svg viewBox="0 0 480 218" aria-hidden="true"></svg>
        </div>
        <div class="walk-captions">${captions}</div>
      </div>
    </div>
    <script type="application/json">${JSON.stringify(data).replaceAll("<", "\\u003c")}</script>
  </section>`;
}

const head = `<!doctype html><html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Learn Omega | A guide to the language</title>
<meta name="description" content="Learn how Omega programs store data, make decisions and use services. Build a greeting, count decimal digits and read long lines with a four-byte buffer.">
<link rel="icon" type="image/png" href="assets/favicon.png">
<link rel="apple-touch-icon" href="assets/favicon-180.png">
<meta property="og:type" content="website">
<meta property="og:title" content="Learn Omega | A guide to the language">
<meta property="og:description" content="Learn how Omega programs store data, make decisions and use services. Build a greeting, count decimal digits and read long lines with a four-byte buffer.">
<meta property="og:image" content="assets/social-card.png">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="Learn Omega | A guide to the language">
<meta name="twitter:description" content="Learn how Omega programs store data, make decisions and use services. Build a greeting, count decimal digits and read long lines with a four-byte buffer.">
<meta name="twitter:image" content="assets/social-card.png">
<link rel="preload" href="fonts/source-serif-4-latin-400-normal.woff2" as="font" type="font/woff2" crossorigin>
<link rel="preload" href="fonts/hanken-grotesk-latin-400-normal.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="styles.css">
<link rel="stylesheet" href="assets/walkthroughs.css">
<noscript><style>.walk { display: none; }</style></noscript>
</head><body>`;

const tail = `<script src="book.js"></script><script src="assets/walkthroughs.js"></script></body></html>`;

const html = `${head}
${rail()}
<main class="book">
  <header class="cover-page" id="frontispiece">
    <header class="breadcrumb">INTRODUCTION TO THE LANGUAGE</header>
    <img class="vignette" src="assets/plates/om-vignette-v2.webp" ${await dims("assets/plates/om-vignette-v2.webp")} fetchpriority="high" alt="Om, a small terracotta machine under a watercolor glass dome">
    <div class="cover-body">
      <h1>Learn<br><em>Omega</em></h1>
      <p class="thesis">Omega is a systems programming language for writing code that controls how data is stored and changed. Its compiler checks that array indexes stay in bounds, arithmetic follows the rules you choose, and calls meet their contracts.</p>
      <p class="thesis">Suppose a counter must never exceed its limit. Testing a few values can miss a mistake. In Omega you can write that rule once and ask the compiler to prove it holds after every update. You decide what to do when the counter is full. The same distinction matters when a program runs out of space or receives bad input.</p>
      <p class="coderef">Start with the <a href="#ch-1">greeting</a>, try the <a href="#counter-demo">interactive counter</a> or go straight to <a href="#ch-reader">reading a line of digits</a>. To run the greeting, save its <code>main.omg</code> and the <a href="#ch-build">build file</a> in the same folder.</p>
      <div class="toc">
        ${chapters
          .map(
            (c) =>
              `${c.part ? `<h2 class="toc-part">${esc(c.part)}</h2>` : ""}<a class="toc-row" href="#${c.id}"><span class="toc-num">${c.num}</span><span class="toc-title">${esc(c.title)}</span><span class="toc-stand">${esc(c.question)}</span></a>`
          )
          .join("")}
      </div>
      <p class="coderef">Each animation follows a worked example. Use the arrows to step through the highlighted lines. The circled numbers connect lines of code to their explanations. Select a number to highlight the pair.</p>
    </div>
  </header>
  ${(await Promise.all(chapters
    .map(
      async (c) => `<article class="chapter" id="${c.id}">
    <img class="vignette" src="assets/plates/vignette-${c.vignette ?? c.id}.webp" ${await dims(`assets/plates/vignette-${c.vignette ?? c.id}.webp`)} loading="lazy" decoding="async" alt="" aria-hidden="true">
    <header class="ch-head">
      <p class="breadcrumb">CHAPTER ${c.num}</p>
      <h2 class="ch-title">${esc(c.title)}</h2>
      <p class="standfirst">${pro(c.standfirst)}</p>
    </header>
${c.id === "ch-2" ? '    <div id="counter-demo" data-omega-counter-lesson></div><script type="module" async src="assets/counter-lesson.js"></script>\n' : walkthrough(c.id)}    ${c.staves.map(staff).join("\n    ")}
  </article>`
    ))).join("\n  ")}
  <section class="endmatter" id="glossary">
    <header class="ch-head"><p class="breadcrumb">END MATTER</p><h2 class="ch-title">Glossary</h2><p class="standfirst">Definitions for the terms and symbols used in the examples.</p></header>
    <dl class="gloss">
      ${[
        ["machine", "A named computation with explicit inputs, an optional result and a contract. A machine can call other machines."],
        ["binding", "A name for a value. A `let` binding stays fixed. A `mutable` local lets you change its stored value."],
        ["state", "The values that describe the program at a particular step, such as a counter’s count and limit."],
        ["transition", "The final decision in a machine. Each arm selects one exit—returning a value, making a single terminal call or crashing—with no intermediate calls or statement blocks."],
        ["guard", "A condition that decides whether a branch can run. The compiler can use the condition when checking that branch."],
        ["match", "A local expression that produces a value from the first matching arm and rejoins the surrounding code. Both `match` and `transition` must cover every possible input."],
        ["bool and bool8", "Bare `bool` is a width-independent Boolean for parameters, locals and results. Stored record fields, array elements and foreign layouts use a sized Boolean such as `bool8` or `bool1`."],
        ["data", "A declaration that defines a type—either a record with named fields (like `count` and `limit`) or a choice of cases (like `Red`, `Green`, and `Yellow`)."],
        ["case and payload", "A `case` is one of the possible states a value can be in (such as `Hit` or `Miss`); a value is always in exactly one case at a time. Its payload is the extra data attached to that specific case (such as `Hit(value: u8)` carrying a byte while `Miss` carries nothing)."],
        ["invariant", "A rule that valid values must satisfy, such as `count <= limit` for a counter."],
        ["ownership", "Responsibility for a value. A move transfers that responsibility to a new owner."],
        ["affine", "The default rule for owned values: you can move a value at most once (so it isn’t used twice by accident), or let it be cleaned up when it goes out of scope."],
        ["[copy]", "A type whose values can be copied and discarded. Passing one by value leaves the original usable."],
        ["[linear]", "A stricter rule for values you can’t silently ignore (like an open reservation): every normal path must hand the value off or explicitly consume it, unless the type declares automatic cleanup."],
        ["borrow", "Temporary access to someone else’s storage. `@` allows shared reading, `@mutable` exclusive reading and writing, and `@write` exclusive writing without reading the existing contents."],
        ["slice", "A view of a range of elements with a length. `@bytes[..]` borrows the entire sequence for reading."],
        ["stack", "Storage for active calls and their local work. Returning from a call frees its stack space for reuse."],
        ["allocator", "A value that manages a region of memory and hands out blocks from it."],
        ["capacity", "The number of elements that fit in a buffer. Its length counts only the elements in use."],
        ["cleanup", "Work that ends ownership of a resource. A type can select automatic cleanup through its `access` policy (such as `access DroppedBy<...>`) when that work can finish normally without waiting."],
        ["access policy", "A policy attached with `access` to a `data` or `domain` declaration to control who may construct, read, write or consume values and whether automatic cleanup runs."],
        ["tail call", "A call whose result is the caller’s final answer. The caller has no more calculation to do."],
        ["terminates by", "Names a value (like `n`) that must get smaller on every loop step so the compiler can prove the loop eventually stops."],
        ["blocks?", "The call may occupy a worker while it waits."],
        ["suspends?", "The operation may pause and let the worker run other work."],
        ["contract", "The conditions and guarantees that callers and implementations agree to."],
        ["requires", "On a machine, the precondition each caller must establish. On data, a condition every valid value must meet."],
        ["ensures", "A guarantee the machine must establish on normal return. `result` names the returned value."],
        ["proof obligation", "A fact the compiler must establish before it accepts the code, such as an index being within bounds."],
        ["domain", "A compile-time label—and optional rule—attached to a type (like `u32 in Km`) to keep different meanings apart or choose an arithmetic policy such as `Wrapping`, without changing how the value is stored."],
        ["trait", "A set of requirements that an implementation agrees to satisfy. A boundary trait describes a service interface."],
        ["provider", "The implementation selected to supply a boundary service for a target or a test."],
        ["reaches", "Lists the external services a machine (and anything it calls) is allowed to use, such as `StandardOutput` or `ProcessExit`. A checked body can omit it and let the compiler figure out the services from its calls."],
        ["authority", "The right to act on a particular resource. It can come from a value supplied by a caller or access supplied by the environment."],
        ["file alias", "The local name for an imported file. In `|console|::Console`, the alias is `console` and the declaration is `Console`."],
        ["build plan", "The settings a build machine fills in to select the product, its dependencies and its entry points."],
        ["ProgramEntry", "The slot a build binds to the machine that starts an application on a particular target."],
        ["ProcessExit", "The service that ends a process with a status code. The program chooses that code when it calls `exit_process`."],
        ["Psi", "The portable program representation that `omega run` interprets."],
      ]
        .map(([t, d]) => `<div class="gterm"><dt>${esc(t)}</dt><dd>${pro(d)}</dd></div>`)
        .join("\n      ")}
    </dl>
  </section>
  <figure class="dramatis" id="endpaper">
    <header class="ch-head"><p class="breadcrumb">END MATTER</p><h2 class="ch-title">Illustrations</h2><p class="standfirst">From left to right, the illustrations show the Prover, the Provider, the Console, Om and the Agent.</p></header>
    <img src="assets/plates/cast-sheet.webp" ${await dims("assets/plates/cast-sheet.webp")} loading="lazy" decoding="async" alt="Character lineup: the Prover owl, the badger Provider, the Console printer, Om, and the Agent">
  </figure>
  <section class="endmatter colophon" id="colophon">
    <header class="ch-head"><p class="breadcrumb">END MATTER</p><h2 class="ch-title">About this guide</h2></header>
    <p>The examples are part of the Omega repository. In <code>wiki/learn</code>, run <code>bun run verify</code> to check the code and confirm the expected rejections in Chapters VII and VIII. Continue with the <a href="https://github.com/CathedralOS/Omega/blob/main/wiki/language_guide/language_guide.md">language guide</a> or see the <a href="https://github.com/CathedralOS/Omega/tree/main/wiki/spec">Omega specification</a>.</p>
    <p>This guide uses Source Serif 4 and Hanken Grotesk, with watercolor illustrations of Om and the examples.</p>
    <a class="stone" href="#frontispiece">↑ Back to the introduction</a>
  </section>
</main>
${tail}`;

await Bun.write("index.html", html);

// Stage a clean deployable bundle in dist/: only index.html, styles.css,
// book.js, and the exact assets/ and fonts/ paths referenced by them.
const css = await Bun.file("styles.css").text();
const js = await Bun.file("book.js").text();
const refs = new Set(
  [...(html + "\n" + css + "\n" + js).matchAll(/(?:assets|fonts)\/[A-Za-z0-9_.\-\/]+/g)].map(
    (m) => m[0]
  )
);
rmSync("dist", { recursive: true, force: true });
mkdirSync("dist", { recursive: true });
await Bun.write("dist/index.html", html);
await Bun.write("dist/styles.css", css);
await Bun.write("dist/book.js", js);
let bytes = html.length + css.length + js.length;
for (const rel of refs) {
  const src = Bun.file(rel);
  if (!(await src.exists())) throw new Error(`missing referenced asset: ${rel}`);
  const out = join("dist", rel);
  mkdirSync(dirname(out), { recursive: true });
  await Bun.write(out, src);
  bytes += src.size;
}
console.log(
  `built index.html + dist/ (${chapters.length} chapters, ${refs.size + 3} files, ${(bytes / 1024).toFixed(0)} KB)`
);
