// Playback for the chapter examples. The build supplies a checked source
// excerpt and a set of worked inputs. No Omega interpreter runs in the browser.
(() => {
  const rates = [.25, .5, .75, 1, 1.25, 1.5, 2, 3, 4, 6, 8];
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  const svgNS = "http://www.w3.org/2000/svg";
  const clamp = n => Math.max(0, Math.min(1, n));

  function svg(parent, tag, attrs, label) {
    const el = document.createElementNS(svgNS, tag);
    for (const [key, value] of Object.entries(attrs)) el.setAttribute(key, value);
    if (label) el.textContent = label;
    parent.append(el);
    return el;
  }

  // Node centers, then rails from the rim of one node to the next.
  function geometry(layout, size) {
    if (layout === "fork") return {
      points: [[240, 25], [240, 100], [104, 186], [376, 186]],
      rails: [[0, 1, "M240 48 V65"], [1, 2, "M152 100 H140 Q104 100 104 136 V163", "true"],
        [1, 3, "M328 100 H340 Q376 100 376 136 V163", "false"]],
    };
    if (layout === "loop") return {
      points: [[108, 45], [342, 45], [342, 175], [108, 175]],
      rails: [[0, 1, "M200 45 H254"], [1, 2, "M342 80 V152", "yes"],
        [2, 1, "M434 175 Q467 175 467 142 V78 Q467 45 430 45"],
        [1, 3, "M298 62.5 C255 120 108 80 108 152", "no"]],
    };
    if (size === 6) return {
      points: [[111, 31], [369, 31], [369, 109], [111, 109], [111, 187], [369, 187]],
      rails: [[0, 1, "M203 31 H277"], [1, 2, "M369 54 V86"], [2, 3, "M277 109 H203"],
        [3, 4, "M111 132 V164"], [4, 5, "M203 187 H277"]],
    };
    return {
      points: [[111, 45], [369, 45], [369, 173], [111, 173]],
      rails: [[0, 1, "M203 45 H277"], [1, 2, "M369 68 V150"], [2, 3, "M277 173 H203"]],
    };
  }

  function graph(root, { layout, nodes }) {
    const canvas = root.querySelector("svg");
    const { points, rails } = geometry(layout, nodes.length);
    const arrow = root.id + "-arrow";
    const marker = svg(svg(canvas, "defs", {}), "marker", {
      id: arrow, viewBox: "0 0 10 10", markerWidth: 4, markerHeight: 4,
      refX: 10, refY: 5, orient: "auto",
    });
    svg(marker, "path", { d: "M0 0 L10 5 L0 10 L2 5 Z", fill: "var(--clay)" });
    const edges = rails.map(([from, to, d, label]) => {
      const group = svg(canvas, "g", { class: "walk-edge" });
      svg(group, "path", { d, class: "walk-track" });
      const path = svg(group, "path", { d, pathLength: 1, class: "walk-trace",
        "marker-end": "url(#" + arrow + ")" });
      if (label) {
        const [x] = points[to];
        svg(group, "text", { x: layout === "fork" ? x : x + 35, y: layout === "fork" ? 85 : 138 }, label);
      }
      return { from, to, group, path, length: path.getTotalLength() };
    });
    const cards = nodes.map((name, i) => {
      const [x, y] = points[i];
      const group = svg(canvas, "g", { transform: "translate(" + x + " " + y + ")", class: "walk-node" });
      if (i === 1 && layout !== "path") {
        svg(group, "path", { d: "M0 -35 L88 0 L0 35 L-88 0 Z" });
      } else {
        const result = i === nodes.length - 1 || (layout === "fork" && i === 2);
        svg(group, "rect", { x: -92, y: -23, width: 184, height: 46, rx: result ? 6 : 23 });
      }
      svg(group, "text", { x: 0, y: 6 }, name);
      return group;
    });
    const token = svg(canvas, "circle", { class: "walk-token", r: 6 });
    let route, settled;
    return (steps, index, t) => {
      if (route === index && settled && t > 0) return;
      const node = steps[index].node;
      const previous = steps[index - 1]?.node;
      const chosen = layout === "fork" && node >= 2;
      const progress = reduced.matches ? 1 : clamp(t / 820);
      if (route !== index || t === 0) {
        route = index;
        cards.forEach((card, i) => {
          card.classList.toggle("current", i === node);
          card.classList.toggle("dim", chosen && i >= 2 && i !== node);
        });
        for (const edge of edges) {
          const { from, to, group, path } = edge;
          const used = steps.some((s, j) => j > 0 && j <= index && s.node === to && steps[j-1].node === from);
          group.classList.toggle("used", used);
          group.classList.toggle("dim", chosen && from === 1 && to !== node);
          path.style.strokeDashoffset = used ? 0 : 1;
        }
      }
      const moving = edges.find(e => e.from === previous && e.to === node);
      if (moving) {
        const u = progress * progress * (3 - 2 * progress);
        moving.path.style.strokeDashoffset = 1 - u;
        const point = moving.path.getPointAtLength(moving.length * u);
        token.setAttribute("cx", point.x);
        token.setAttribute("cy", point.y);
      }
      settled = !moving || progress === 1;
      token.style.visibility = settled ? "hidden" : "visible";
    };
  }

  const active = new Set();
  let frame;
  function tick(now) {
    frame = null;
    for (const player of active) player.advance(now);
    if (active.size) frame = requestAnimationFrame(tick);
  }

  function player(root) {
    const data = JSON.parse(root.querySelector('script[type="application/json"]').textContent);
    const paintGraph = graph(root, data);
    const one = selector => root.querySelector(selector);
    const all = selector => [...root.querySelectorAll(selector)];
    const lines = all(".walk-line"), captions = all(".walk-caption");
    const fields = all(".walk-fields b"), labels = all(".walk-label span");
    const play = one('[data-action="play"]'), speed = one("input");
    const cells = one(".walk-cells"), board = one(".walk-board");
    const end = one(".walk-end"), bar = one(".walk-progress b"), stepText = one(".walk-progress span");
    let run = 0, step = 0, elapsed = 0, last = null, rate = 1;
    let visible = false, paused = reduced.matches, written = [];
    const steps = () => data.runs[run];
    const duration = () => step === steps().length - 1 ? 5450 : 3950;

    function show() {
      const { line, values, cells: slots } = steps()[step];
      const offset = data.runs.slice(0, run).reduce((n, r) => n + r.length, 0);
      lines.forEach(el => el.classList.toggle("current", Number(el.dataset.n) === line));
      captions.forEach((el, i) => el.classList.toggle("current", i === offset + step));
      labels.forEach((el, i) => el.classList.toggle("current", i === run));
      const before = steps()[step - 1];
      fields.forEach((el, i) => {
        el.textContent = values[i];
        el.classList.toggle("written", !!before && before.values[i] !== values[i]);
      });
      if (cells) {
        const prior = before?.cells?.split(" ");
        cells.replaceChildren(...(slots ? slots.split(" ") : []).map((s, i) => {
          const cell = document.createElement("span");
          cell.textContent = s === "_" ? "" : s;
          cell.classList.toggle("vacant", s === "_");
          cell.classList.toggle("written", !!prior && prior[i] !== s && s !== "_");
          return cell;
        }));
      }
      stepText.textContent = "Step " + (step + 1) + " of " + steps().length;
      end.textContent = data.runs.length > 1 ? "Example " + (run + 1) + " complete" : "Example complete";
      written = board.querySelectorAll(".written");
      elapsed = 0;
      paint();
    }

    function paint() {
      const done = step === steps().length - 1 && elapsed > 4100;
      board.classList.toggle("complete", done);
      const progress = (step + elapsed / duration()) / steps().length;
      bar.style.transform = "scaleX(" + (reduced.matches ? (step + 1) / steps().length : progress) + ")";
      paintGraph(steps(), step, elapsed);
      if (written.length) {
        const fade = reduced.matches || elapsed >= 1080 ? 0 : Math.sin(Math.PI * elapsed / 1080);
        for (const el of written) el.style.setProperty("--pulse", fade);
        if (!fade && elapsed > 0) written = [];
      }
    }

    function move(delta) {
      step += delta;
      if (step < 0 || step >= steps().length) {
        run = (run + delta + data.runs.length) % data.runs.length;
        step = delta < 0 ? steps().length - 1 : 0;
      }
      show();
    }
    const instance = {
      advance(now) {
        if (last !== null) elapsed += Math.min(100, now - last) * rate;
        last = now;
        if (elapsed >= duration()) move(1);
        else paint();
      },
      intersect(value) { visible = value; schedule(); },
      schedule,
    };
    function schedule() {
      last = null;
      play.textContent = paused ? (step || elapsed ? "Resume" : "Play") : "Pause";
      if (paused || !visible || document.hidden) active.delete(instance);
      else active.add(instance);
      if (active.size && !frame) frame = requestAnimationFrame(tick);
    }
    play.onclick = () => { paused = !paused; schedule(); };
    for (const action of ["prev", "next"]) {
      one('[data-action="' + action + '"]').onclick = () => {
        paused = true;
        move(action === "prev" ? -1 : 1);
        elapsed = 1200;
        paint();
        schedule();
      };
    }
    speed.oninput = () => {
      rate = rates[Number(speed.value)];
      one("output").textContent = rate + "×";
      speed.setAttribute("aria-valuetext", rate + " times");
    };
    speed.oninput();
    reduced.addEventListener("change", () => {
      if (reduced.matches) paused = true;
      paint();
      schedule();
    });
    show();
    schedule();
    return instance;
  }

  const players = new Map();
  const observer = new IntersectionObserver(entries => {
    for (const entry of entries) players.get(entry.target).intersect(entry.isIntersecting);
  }, { rootMargin: "-12% 0px" });
  for (const root of document.querySelectorAll(".walk")) {
    players.set(root, player(root));
    observer.observe(root);
  }
  document.addEventListener("visibilitychange", () => players.forEach(p => p.schedule()));
})();
