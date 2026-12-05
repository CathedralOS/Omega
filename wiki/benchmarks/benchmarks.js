(() => {
  const RUNGS = [
    { id: "R", name: "Omega in Rust", role: "Reference baseline (Cost + Payoff)", cls: "rung-R", color: "#4a6b43" },
    { id: "O(R)", name: "Omega in [Omega in Rust]", role: "Stage-1 Cost proxy", cls: "rung-OR", color: "#2d558e" },
    { id: "O(E)", name: "Omega in [Omega in Epsilon]", role: "Bootstrap Stage-1 Cost", cls: "rung-OE", color: "#6c4a8c" },
    { id: "O(O(R))", name: "Stage 2 via Rust", role: "Stage-2 preview", cls: "rung-S2", color: "#8f6014" },
    { id: "O(O(E))", name: "Stage 2 via Epsilon", role: "Shipping target (zero-Rust)", cls: "rung-S2", color: "#8f6014", target: true },
  ];

  const CORE_WORKLOADS = ["floor", "compiler_snapshot", "generics_heavy", "numerical", "filesystem"];
  const state = { targets: [], hosts: {}, selected: null };

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  function fmtMs(ms) {
    if (ms == null) return "—";
    return ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(1)} ms`;
  }

  function fmtRss(mib) {
    if (mib == null) return "—";
    return mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(1)} MiB`;
  }

  function rungSpec(id) {
    return RUNGS.find((r) => r.id === id) || { id, name: id, role: "", cls: "rung-R", color: "#4a6b43" };
  }

  async function init() {
    const idx = await fetch("data/index.json").then((r) => r.json());
    state.targets = idx.targets || [];

    await Promise.all(
      state.targets.map(async (t) => {
        if (!t.file) return;
        try {
          const data = await fetch(`data/${t.file}`).then((r) => (r.ok ? r.json() : null));
          if (data) state.hosts[t.id] = data;
        } catch (_) {}
      })
    );

    const hashTarget = window.location.hash.replace(/^#/, "");
    const firstWithData = state.targets.find((t) => state.hosts[t.id]);
    state.selected =
      state.targets.some((t) => t.id === hashTarget)
        ? hashTarget
        : firstWithData
        ? firstWithData.id
        : state.targets[0]?.id;

    wireCopyButton();
    renderTabs();
    renderSelected();
  }

  function wireCopyButton() {
    const btn = $("copyReproBtn");
    const label = $("copyReproLabel");
    if (!btn) return;
    btn.addEventListener("click", () => {
      const cmd = "target/release/omega run --psi-work-budget 100000000 --run-directories-readonly tools/bench/workloads::/workloads --run-directories-readwrite build/bench-out::/out --run-allow ProgramLaunch --run-program /tools/omega target/release/omega --run-program-read workloads --run-program-read out/generated --run-program-timeout 120000 tools/bench/build.omg -- run --mode build --runs 3 --out /out/suite_build.tsv < /dev/null";
      navigator.clipboard?.writeText(cmd).then(() => {
        label.textContent = "Copied";
        setTimeout(() => (label.textContent = "Copy"), 1600);
      });
    });
  }

  function renderTabs() {
    const el = $("hostTabs");
    el.innerHTML = state.targets
      .map((t) => {
        const has = Boolean(state.hosts[t.id]);
        const sel = t.id === state.selected;
        return `<button class="host-tab ${has ? "has-data" : ""}" role="tab" aria-selected="${sel}" data-target="${esc(t.id)}"><span class="dot"></span>${esc(t.id)}</button>`;
      })
      .join("");

    el.querySelectorAll(".host-tab").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.selected = btn.dataset.target;
        history.replaceState(null, "", `#${state.selected}`);
        renderTabs();
        renderSelected();
      });
    });
  }

  function renderSelected() {
    const data = state.hosts[state.selected];
    const main = $("mainContent");
    const empty = $("emptyState");

    if (!data) {
      $("metaLine").textContent = `${state.selected} · Not yet recorded`;
      $("hostHint").textContent = `No data file recorded yet for ${state.selected}.`;
      $("kpiStrip").innerHTML = "";
      main.hidden = true;
      empty.hidden = false;
      empty.innerHTML = `
        <h2>No measurements recorded yet for <code>${esc(state.selected)}</code></h2>
        <p>Run <code>tools/bench</code> on a <code>${esc(state.selected)}</code> host, add <code>wiki/benchmarks/data/${esc(state.selected)}.json</code>, and list it in <code>wiki/benchmarks/data/index.json</code>.</p>`;
      return;
    }

    main.hidden = false;
    empty.hidden = true;

    $("metaLine").textContent = `${data.target} · ${data.host} · ${data.revision} · ${data.date}`;
    $("hostHint").innerHTML = data.omega_sha256
      ? `Release <code>omega</code> SHA-256: <code>${esc(data.omega_sha256.slice(0, 12))}…</code> · ${esc(data.os)}`
      : esc(data.os);

    const primary = data.rungs[0];
    const lp = primary?.payoff?.lexer_parity;
    const parityPct = lp && lp.rust_mibs > 0 ? ((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1) : null;
    const recordedHosts = state.targets.filter((t) => state.hosts[t.id]).length;
    const s2 = data.rungs.find((r) => r.id === "O(O(E))");

    $("kpiStrip").innerHTML = `
      <div class="kpi">
        <div class="kpi-label">Cost · suite/v1 (${esc(primary.id)})</div>
        <div class="kpi-value">${primary.cost ? `${primary.cost.passed}/${primary.cost.total}` : "—"}</div>
        <div class="kpi-sub">floor ${fmtMs(findWorkload(primary, "floor")?.wall_ms)} · filesystem ${fmtMs(findWorkload(primary, "filesystem")?.wall_ms)}</div>
      </div>
      <div class="kpi">
        <div class="kpi-label">Payoff · runtime/v1 (${esc(primary.id)})</div>
        <div class="kpi-value">${primary.payoff ? `${primary.payoff.passed}/${primary.payoff.total}` : "—"}</div>
        <div class="kpi-sub">All Omega binaries native/Psi AGREE</div>
      </div>
      <div class="kpi">
        <div class="kpi-label">Omega vs. Rust Psi 00 Lexer</div>
        <div class="kpi-value">${parityPct ? `${parityPct}%` : "—"}</div>
        <div class="kpi-sub">${lp ? `${lp.omega_mibs} vs ${lp.rust_mibs} MiB/s (${lp.omega_rss_mib} vs ${lp.rust_rss_mib} MiB RSS)` : "Not measured"}</div>
      </div>
      <div class="kpi">
        <div class="kpi-label">Self-Host Stage 2 · O(O(E))</div>
        <div class="kpi-value">${s2 ? "LIVE" : "Pending"}</div>
        <div class="kpi-sub">${recordedHosts}/${state.targets.length} hosted targets recorded</div>
      </div>`;

    renderRungs(data);
    renderCost(data);
    renderPayoff(data);
    renderHistory(data);
  }

  function findWorkload(rung, name) {
    return rung?.cost?.workloads?.find((w) => w.name === name);
  }

  function renderRungs(data) {
    $("rungGrid").innerHTML = RUNGS.map((spec) => {
      const found = data.rungs.find((r) => r.id === spec.id);
      if (found) {
        const c = found.cost ? `Cost ${found.cost.passed}/${found.cost.total}` : "Cost —";
        const pf = found.payoff ? `Payoff ${found.payoff.passed}/${found.payoff.total}` : "Payoff —";
        const lp = found.payoff?.lexer_parity;
        const pct = lp && lp.rust_mibs > 0 ? ` · ${((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1)}%` : "";
        return `
          <div class="rung-card">
            <div class="rung-card-top">
              <span class="rung-id">${esc(spec.id)}</span>
              <span class="pill pass">LIVE</span>
            </div>
            <div class="rung-name">${esc(spec.name)}</div>
            <div class="rung-meta">${esc(c)}<br/>${esc(pf)}${esc(pct)}</div>
            <div class="rung-role">${esc(spec.role)}</div>
          </div>`;
      }
      return `
        <div class="rung-card pending ${spec.target ? "target" : ""}">
          <div class="rung-card-top">
            <span class="rung-id">${esc(spec.id)}</span>
            <span class="pill ${spec.target ? "target" : "pending"}">${spec.target ? "TARGET" : "PENDING"}</span>
          </div>
          <div class="rung-name">${esc(spec.name)}</div>
          <div class="rung-role">${esc(spec.role)}</div>
        </div>`;
    }).join("");
  }

  function renderCost(data) {
    const costRungs = data.rungs.filter((r) => r.cost);
    $("costLegend").innerHTML = costRungs
      .map((r) => {
        const sp = rungSpec(r.id);
        return `<span class="legend-item"><span class="swatch" style="background:${sp.color}"></span>${esc(r.id)} (${esc(sp.name)})</span>`;
      })
      .join("");

    const maxMs = Math.max(
      1000,
      ...costRungs.flatMap((r) =>
        CORE_WORKLOADS.map((w) => findWorkload(r, w)?.wall_ms || 0)
      )
    );
    const maxLog = Math.log(maxMs / 1000 + 1);

    const rowsHtml = CORE_WORKLOADS.map((wname) => {
      const bars = costRungs
        .map((r) => {
          const row = findWorkload(r, wname);
          const pct = row?.wall_ms ? Math.max(4, (Math.log(row.wall_ms / 1000 + 1) / maxLog) * 100) : 0;
          return `<div class="bar-track" title="${esc(r.id)}: ${fmtMs(row?.wall_ms)}"><div class="bar-fill ${rungSpec(r.id).cls}" style="width:${pct.toFixed(1)}%"></div></div>`;
        })
        .join("");
      const firstRow = findWorkload(costRungs[0], wname);
      return `
        <div class="bar-row">
          <div class="bar-label">${esc(wname)}</div>
          <div class="bar-stack">${bars}</div>
          <div class="bar-val">${fmtMs(firstRow?.wall_ms)}<small>${fmtRss(firstRow?.rss_mib)}</small></div>
        </div>`;
    }).join("");

    $("costChart").innerHTML = `
      <div class="panel-title">
        <h3>Core Compile Workloads (log-scaled wall time)</h3>
        <span class="subcopy">Includes Build + checking + Mach-O/ELF/PE emission</span>
      </div>
      <div class="bar-list">${rowsHtml}</div>`;

    $("costBody").innerHTML = costRungs
      .flatMap((r) =>
        r.cost.workloads.map((w) => `
          <tr>
            <td class="mono">${esc(w.name)}</td>
            <td class="mono">${esc(r.id)}</td>
            <td><span class="pill ${w.status === "PASS" ? "pass" : "fail"}">${esc(w.status)}</span></td>
            <td class="num">${fmtMs(w.wall_ms)}</td>
            <td class="num">${fmtMs(w.cpu_ms)}</td>
            <td class="num">${fmtRss(w.rss_mib)}</td>
            <td>${esc(w.top_stage || "")}</td>
          </tr>`)
      )
      .join("");

    const flags = costRungs.flatMap((r) => r.cost.scaling_flags || []);
    const flagBox = $("scalingFlags");
    if (flags.length) {
      flagBox.style.display = "block";
      flagBox.innerHTML = `<strong>Superlinear scaling flags (&gt; 5.0× on a 4× input step):</strong><ul>${flags.map((f) => `<li>${esc(f)}</li>`).join("")}</ul>`;
    } else {
      flagBox.style.display = "none";
    }
  }

  function renderPayoff(data) {
    const payoffRungs = data.rungs.filter((r) => r.payoff);
    const primary = payoffRungs[0];
    const lp = primary?.payoff?.lexer_parity;

    if (lp) {
      const maxMibs = Math.max(lp.omega_mibs, lp.rust_mibs, 1);
      const pct = ((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1);
      $("parityCard").innerHTML = `
        <div class="panel-title">
          <h3>Omega-in-Omega Lexer vs. Rust Psi 00 (65.07 MB frozen compiler source)</h3>
          <span class="parity-big">${pct}% parity</span>
        </div>
        <div class="bar-list">
          <div class="bar-row">
            <div class="bar-label">Omega (${esc(primary.id)})</div>
            <div class="bar-track"><div class="bar-fill omega-gold" style="width:${((lp.omega_mibs / maxMibs) * 100).toFixed(1)}%"></div></div>
            <div class="bar-val">${lp.omega_mibs.toFixed(1)} MiB/s<small>${lp.omega_rss_mib.toFixed(1)} MiB RSS · ${lp.omega_bin_kib} KiB</small></div>
          </div>
          <div class="bar-row">
            <div class="bar-label">Rust Psi 00</div>
            <div class="bar-track"><div class="bar-fill rust-ref" style="width:${((lp.rust_mibs / maxMibs) * 100).toFixed(1)}%"></div></div>
            <div class="bar-val">${lp.rust_mibs.toFixed(1)} MiB/s<small>${lp.rust_rss_mib.toFixed(1)} MiB RSS</small></div>
          </div>
        </div>`;
    }

    const kernels = primary?.payoff?.kernels || [];
    const maxRate = Math.max(1, ...kernels.map((k) => k.rate));
    $("kernelChart").innerHTML = `
      <div class="panel-title">
        <h3>Native Runtime Kernels (${esc(primary.id)})</h3>
        <span class="subcopy">Verified native/Psi agreement on small runtime-supplied inputs</span>
      </div>
      <div class="bar-list">
        ${kernels
          .map(
            (k) => `
          <div class="bar-row">
            <div class="bar-label">${esc(k.name)}</div>
            <div class="bar-track"><div class="bar-fill omega-gold" style="width:${((k.rate / maxRate) * 100).toFixed(1)}%"></div></div>
            <div class="bar-val">${k.rate.toFixed(1)} ${esc(k.unit)}<small>${k.kernel_ms.toFixed(1)} ms</small></div>
          </div>`
          )
          .join("")}
      </div>`;

    const allRows = [];
    if (lp) {
      allRows.push(`
        <tr>
          <td class="mono">omega_lexer</td>
          <td class="mono">${esc(primary.id)}</td>
          <td><span class="pill pass">${esc(lp.verify)}</span></td>
          <td class="num">${lp.omega_mibs.toFixed(1)} MiB/s (${lp.omega_mtok_s} M tok/s)</td>
          <td class="num">${lp.omega_kernel_ms.toFixed(1)}</td>
          <td class="num">${lp.omega_bin_kib.toFixed(1)} KiB</td>
        </tr>`);
      allRows.push(`
        <tr>
          <td class="mono">rust_psi00_lexer</td>
          <td class="mono">Rust ref</td>
          <td><span class="pill pending">SKIP</span></td>
          <td class="num">${lp.rust_mibs.toFixed(1)} MiB/s (${lp.rust_mtok_s} M tok/s)</td>
          <td class="num">${lp.rust_kernel_ms.toFixed(1)}</td>
          <td class="num">—</td>
        </tr>`);
    }
    for (const k of kernels) {
      allRows.push(`
        <tr>
          <td class="mono">${esc(k.name)}</td>
          <td class="mono">${esc(primary.id)}</td>
          <td><span class="pill pass">${esc(k.verify)}</span></td>
          <td class="num">${k.rate.toFixed(1)} ${esc(k.unit)}</td>
          <td class="num">${k.kernel_ms.toFixed(1)}</td>
          <td class="num">${k.bin_kib.toFixed(1)} KiB</td>
        </tr>`);
    }
    $("payoffBody").innerHTML = allRows.join("");
  }

  function buildLineChart(title, subtitle, points, valueFn, unit, color) {
    const w = 500;
    const h = 180;
    const padL = 52;
    const padR = 20;
    const padT = 18;
    const padB = 34;
    const plotW = w - padL - padR;
    const plotH = h - padT - padB;
    const vals = points.map(valueFn);
    const maxV = Math.max(...vals, 1) * 1.15;
    const minV = 0;

    const coords = points.map((pt, i) => {
      const x = points.length === 1 ? padL + plotW / 2 : padL + (i / (points.length - 1)) * plotW;
      const y = padT + plotH - ((valueFn(pt) - minV) / (maxV - minV)) * plotH;
      return { x, y, pt, v: valueFn(pt) };
    });

    const path = coords.map((c, i) => `${i === 0 ? "M" : "L"}${c.x.toFixed(1)},${c.y.toFixed(1)}`).join(" ");
    const grid = [0, 0.5, 1]
      .map((frac) => {
        const y = padT + plotH - frac * plotH;
        const label = (minV + frac * (maxV - minV)).toFixed(unit === "%" ? 0 : 1);
        return `
          <line x1="${padL}" y1="${y.toFixed(1)}" x2="${w - padR}" y2="${y.toFixed(1)}" stroke="rgba(46,42,36,0.12)" stroke-dasharray="3 3"/>
          <text x="${padL - 8}" y="${(y + 4).toFixed(1)}" text-anchor="end" font-family="ui-monospace, monospace" font-size="10" fill="#6b6154">${label}${esc(unit)}</text>`;
      })
      .join("");

    const dots = coords
      .map(
        (c) => `
        <circle cx="${c.x.toFixed(1)}" cy="${c.y.toFixed(1)}" r="4.5" fill="${color}" stroke="#f8f4ea" stroke-width="1.5">
          <title>${esc(c.pt.date)} (${esc(c.pt.revision)}): ${c.v.toFixed(1)}${esc(unit)}</title>
        </circle>
        <text x="${c.x.toFixed(1)}" y="${(c.y - 10).toFixed(1)}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="10.5" font-weight="600" fill="#2e2a24">${c.v.toFixed(1)}${esc(unit)}</text>
        <text x="${c.x.toFixed(1)}" y="${h - 10}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="#6b6154">${esc(c.pt.revision.slice(0, 7))}</text>`
      )
      .join("");

    return `
      <div class="panel-card" style="margin-bottom:0">
        <div class="panel-title">
          <h3>${esc(title)}</h3>
          <span class="subcopy">${esc(subtitle)}</span>
        </div>
        <svg class="history-svg" viewBox="0 0 ${w} ${h}" role="img" aria-label="${esc(title)}">
          ${grid}
          ${points.length > 1 ? `<path d="${path}" fill="none" stroke="${color}" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>` : ""}
          ${dots}
        </svg>
      </div>`;
  }

  function renderHistory(data) {
    const hist = data.history || [];
    if (!hist.length) {
      $("historyCharts").innerHTML = "";
      $("historyBody").innerHTML = `<tr><td colspan="8">No historical points recorded yet.</td></tr>`;
      return;
    }

    $("historyCharts").innerHTML =
      buildLineChart("Cost Trend — compiler_snapshot", "seconds (lower is better)", hist, (p) => p.compiler_snapshot_ms / 1000, "s", "#4a6b43") +
      buildLineChart("Payoff Trend — Omega vs. Rust Lexer", "parity % (higher is better)", hist, (p) => p.lexer_parity_pct, "%", "#8f6014");

    $("historyBody").innerHTML = [...hist]
      .reverse()
      .map(
        (h) => `
        <tr>
          <td class="mono">${esc(h.date)}</td>
          <td class="mono"><a href="https://github.com/CathedralOS/Omega/commit/${esc(h.revision)}" target="_blank" rel="noopener">${esc(h.revision.slice(0, 10))}</a></td>
          <td class="mono">${esc(h.rung)}</td>
          <td class="num">${fmtMs(h.floor_ms)}</td>
          <td class="num">${fmtMs(h.compiler_snapshot_ms)}</td>
          <td class="num">${fmtMs(h.filesystem_ms)}</td>
          <td class="num">${h.lexer_mibs.toFixed(1)} MiB/s</td>
          <td class="num">${h.lexer_parity_pct.toFixed(1)}%</td>
        </tr>`
      )
      .join("");
  }

  init();
})();
