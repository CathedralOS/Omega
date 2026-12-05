(() => {
  const PROFILES = [
    { id: "omega-in-rust", name: "Omega in Rust", priority: "Baseline" },
    { id: "omega-in-omega-rust", name: "Omega in [Omega in Rust]", priority: "Compile" },
    { id: "omega-in-omega-epsilon", name: "Omega in [Omega in Epsilon]", priority: "Compile" },
    { id: "omega-in-omega-omega-rust", name: "Omega in [Omega in [Omega in Rust]]", priority: "Secondary" },
    { id: "omega-in-omega-omega-epsilon", name: "Omega in [Omega in [Omega in Epsilon]]", priority: "Target", target: true },
  ];

  const PHASES = [
    { key: "build", label: "Build", color: "#64748b" },
    { key: "lex_parse", label: "Lex/Parse", color: "#38c8d8" },
    { key: "resolve", label: "Resolve", color: "#5294ff" },
    { key: "type", label: "Type", color: "#818cf8" },
    { key: "prepare", label: "Prepare", color: "#a78bfa" },
    { key: "lower", label: "Lower", color: "#fb923c" },
    { key: "check", label: "Check", color: "#f5b942" },
    { key: "native", label: "Native", color: "#3dd68c" },
    { key: "other", label: "Other", color: "#2d3a50" },
  ];

  const state = {
    targets: [],
    machines: {},
    selectedTarget: null,
    selectedMachine: null,
    selectedProfile: "omega-in-rust",
    phaseMode: "log",
  };

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));

  const fmtMs = (ms) => (ms == null ? "—" : ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(0)} ms`);
  const fmtSec = (s) => {
    if (s == null) return "—";
    if (s >= 60) return `${Math.floor(s / 60)}m ${Math.round(s % 60)}s`;
    return `${s.toFixed(1)} s`;
  };
  const fmtRss = (mib) => (mib == null ? "—" : mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(0)} MiB`);

  function machineKey(targetId, machineId) {
    return `${targetId}/${machineId}`;
  }

  async function init() {
    const idx = await fetch("data/index.json").then((r) => r.json());
    state.targets = idx.targets || [];

    const fetches = [];
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        if (!m.file) continue;
        fetches.push(
          fetch(`data/${m.file}`)
            .then((r) => (r.ok ? r.json() : null))
            .then((d) => {
              if (d) state.machines[machineKey(t.id, m.id)] = d;
            })
            .catch(() => {})
        );
      }
    }
    await Promise.all(fetches);

    const [hashTarget, hashMachine] = window.location.hash.replace(/^#/, "").split("/");
    const firstLive = state.targets.find((t) => (t.machines || []).some((m) => state.machines[machineKey(t.id, m.id)]));
    state.selectedTarget = state.targets.some((t) => t.id === hashTarget)
      ? hashTarget
      : firstLive?.id || state.targets[0]?.id;

    pickDefaultMachine(hashMachine);

    $("machineSelect").addEventListener("change", (e) => {
      state.selectedMachine = e.target.value;
      updateHash();
      renderDashboard();
    });
    $("modeLog").addEventListener("click", () => setPhaseMode("log"));
    $("modePct").addEventListener("click", () => setPhaseMode("pct"));

    renderHostTabs();
    renderMachineSelect();
    renderDashboard();
  }

  function currentTargetObj() {
    return state.targets.find((t) => t.id === state.selectedTarget);
  }

  function pickDefaultMachine(preferredId) {
    const t = currentTargetObj();
    const list = t?.machines || [];
    if (preferredId && list.some((m) => m.id === preferredId)) {
      state.selectedMachine = preferredId;
    } else {
      state.selectedMachine = list[0]?.id || null;
    }
  }

  function updateHash() {
    const hash = state.selectedMachine
      ? `#${state.selectedTarget}/${state.selectedMachine}`
      : `#${state.selectedTarget}`;
    history.replaceState(null, "", hash);
  }

  function setPhaseMode(mode) {
    state.phaseMode = mode;
    $("modeLog").classList.toggle("active", mode === "log");
    $("modePct").classList.toggle("active", mode === "pct");
    renderDashboard();
  }

  function renderHostTabs() {
    const el = $("hostTabs");
    el.innerHTML = state.targets
      .map((t) => {
        const live = (t.machines || []).some((m) => state.machines[machineKey(t.id, m.id)]);
        const sel = t.id === state.selectedTarget;
        return `<button class="host-tab ${live ? "live" : ""}" role="tab" aria-selected="${sel}" data-host="${esc(t.id)}"><span class="dot"></span>${esc(t.id)}</button>`;
      })
      .join("");

    el.querySelectorAll(".host-tab").forEach((b) => {
      b.addEventListener("click", () => {
        state.selectedTarget = b.dataset.host;
        pickDefaultMachine(null);
        updateHash();
        renderHostTabs();
        renderMachineSelect();
        renderDashboard();
      });
    });
  }

  function renderMachineSelect() {
    const sel = $("machineSelect");
    const list = currentTargetObj()?.machines || [];
    if (!list.length) {
      sel.disabled = true;
      sel.innerHTML = `<option value="">No hardware profile</option>`;
      return;
    }
    sel.disabled = false;
    sel.innerHTML = list
      .map(
        (m) =>
          `<option value="${esc(m.id)}" ${m.id === state.selectedMachine ? "selected" : ""}>${esc(m.label)}</option>`
      )
      .join("");
  }

  function renderDashboard() {
    const host = state.selectedMachine
      ? state.machines[machineKey(state.selectedTarget, state.selectedMachine)]
      : null;
    const body = $("dashBody");
    const empty = $("emptyState");

    if (!host) {
      $("metaPill").textContent = `${state.selectedTarget} · pending`;
      body.hidden = true;
      empty.hidden = false;
      empty.innerHTML = `No hardware profiles recorded yet for <b>${esc(state.selectedTarget)}</b>.<br/>Add <code>wiki/benchmarks/data/${esc(state.selectedTarget)}--&lt;hardware-id&gt;.json</code> and register it in <code>data/index.json</code>.`;
      return;
    }

    body.hidden = false;
    empty.hidden = true;

    $("metaPill").textContent = `${host.revision.slice(0, 7)} · ${host.date}`;

    if (!host.profiles.some((p) => p.id === state.selectedProfile)) {
      state.selectedProfile = host.profiles[0]?.id;
    }
    const active = host.profiles.find((p) => p.id === state.selectedProfile) || host.profiles[0];

    renderProfiles(host, active);
    renderStats(host, active);
    renderPipelinePhases(active);
    renderRuntime(active);
    renderHistory(host);
    renderRawTables(host, active);
  }

  function renderProfiles(host, active) {
    const grid = $("profileGrid");
    grid.innerHTML = PROFILES.map((spec) => {
      const found = host.profiles.find((p) => p.id === spec.id);
      const isAct = found && active && found.id === active.id;
      if (found) {
        const lp = found.runtime?.lexer;
        const pct = lp && lp.rust_mibs > 0 ? `${((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1)}%` : "—";
        return `
          <button class="profile-card ${isAct ? "active" : ""}" data-prof="${esc(spec.id)}" type="button">
            <div class="profile-top">
              <span class="profile-name">${esc(spec.name)}</span>
              <span class="badge live">LIVE</span>
            </div>
            <div class="profile-metrics">
              <span>Build <b>${fmtSec(found.build_wall_s)}</b></span>
              <span>Compile <b>${found.compile ? `${found.compile.passed}/${found.compile.total}` : "—"}</b></span>
              <span>Lexer <b>${pct}</b></span>
            </div>
          </button>`;
      }
      return `
        <div class="profile-card pending ${spec.target ? "target" : ""}">
          <div class="profile-top">
            <span class="profile-name">${esc(spec.name)}</span>
            <span class="badge ${spec.target ? "target" : "pending"}">${spec.target ? "TARGET" : "PENDING"}</span>
          </div>
          <div class="profile-metrics"><span>${esc(spec.priority)}</span></div>
        </div>`;
    }).join("");

    grid.querySelectorAll("button.profile-card").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.selectedProfile = btn.dataset.prof;
        renderDashboard();
      });
    });
  }

  function renderStats(host, prof) {
    const wl = prof.compile?.workloads || [];
    const floor = wl.find((w) => w.name === "floor");
    const fs = wl.find((w) => w.name === "filesystem");
    const lp = prof.runtime?.lexer;
    const parity = lp && lp.rust_mibs > 0 ? `${((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1)}%` : "—";
    const liveHosts = state.targets.filter((t) =>
      (t.machines || []).some((m) => state.machines[machineKey(t.id, m.id)])
    ).length;

    $("statGrid").innerHTML = `
      <div class="stat-card">
        <div class="stat-label">Compiler Build Wall</div>
        <div class="stat-val blue">${fmtSec(prof.build_wall_s)}</div>
        <div class="stat-sub">${esc(prof.name)} (release)</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Compile Suite</div>
        <div class="stat-val">${prof.compile ? `${prof.compile.passed} / ${prof.compile.total}` : "—"}</div>
        <div class="stat-sub">floor ${fmtMs(floor?.wall_ms)} · filesystem ${fmtMs(fs?.wall_ms)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Runtime Suite</div>
        <div class="stat-val green">${prof.runtime ? `${prof.runtime.passed} / ${prof.runtime.total}` : "—"}</div>
        <div class="stat-sub">native/Psi AGREE · ${liveHosts}/${state.targets.length} hosts</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Omega vs Rust Lexer</div>
        <div class="stat-val amber">${parity}</div>
        <div class="stat-sub">${lp ? `${lp.omega_mibs} vs ${lp.rust_mibs} MiB/s` : "—"}</div>
      </div>`;
  }

  function renderPipelinePhases(prof) {
    $("activeProfileLabel").textContent = prof.name;
    $("phaseLegend").innerHTML = PHASES.map(
      (ph) => `<span class="legend-chip"><span class="swatch" style="background:${ph.color}"></span>${esc(ph.label)}</span>`
    ).join("");

    const workloads = prof.compile?.workloads || [];
    const passing = workloads.filter((w) => w.status === "PASS" && w.wall_ms != null);
    const failing = workloads.filter((w) => w.status !== "PASS");

    const maxLog = Math.max(1, ...passing.map((w) => Math.log(w.wall_ms / 1000 + 1)));

    $("phaseRows").innerHTML = passing
      .map((w) => {
        const phases = w.phases || {};
        const knownSum = PHASES.filter((p) => p.key !== "other").reduce((a, p) => a + (phases[p.key] || 0), 0);
        const otherMs = Math.max(0, w.wall_ms - knownSum);
        const denom = Math.max(w.wall_ms, knownSum, 1);

        const barWidthPct = state.phaseMode === "pct" ? 100 : Math.max(8, (Math.log(w.wall_ms / 1000 + 1) / maxLog) * 100);

        const segs = PHASES.map((ph) => {
          const val = ph.key === "other" ? otherMs : phases[ph.key] || 0;
          if (val <= 0) return "";
          const share = (val / denom) * 100;
          return `<div class="seg" style="width:${share.toFixed(2)}%;background:${ph.color}" title="${esc(ph.label)}: ${fmtMs(val)} (${share.toFixed(1)}%)"></div>`;
        }).join("");

        return `
          <div class="phase-row">
            <div class="row-name">${esc(w.name)}</div>
            <div class="stacked-track">
              <div class="stacked-bar" style="width:${barWidthPct.toFixed(1)}%">${segs}</div>
            </div>
            <div class="row-val">${fmtMs(w.wall_ms)}<small>${fmtRss(w.rss_mib)}</small></div>
          </div>`;
      })
      .join("");

    const alerts = [];
    for (const f of failing) {
      alerts.push(`<span class="alert-pill fail" title="${esc(f.error || "")}">${esc(f.name)} FAIL</span>`);
    }
    for (const fl of prof.compile?.scaling_flags || []) {
      alerts.push(`<span class="alert-pill warn">${esc(fl)}</span>`);
    }
    $("alertStrip").innerHTML = alerts.join("");
    $("alertStrip").hidden = alerts.length === 0;
  }

  function renderRuntime(prof) {
    const rt = prof.runtime;
    if (!rt) {
      $("parityBox").innerHTML = "";
      $("kernelRows").innerHTML = "";
      return;
    }

    const lp = rt.lexer;
    if (lp) {
      const maxMibs = Math.max(lp.omega_mibs, lp.rust_mibs, 1);
      const pct = ((lp.omega_mibs / lp.rust_mibs) * 100).toFixed(1);
      $("parityBox").innerHTML = `
        <div class="parity-head">
          <span class="parity-label">OMEGA LEXER vs RUST PSI 00</span>
          <span class="parity-pct">${pct}%</span>
        </div>
        <div class="kernel-rows">
          <div class="bar-row">
            <div class="row-name">Omega</div>
            <div class="bar-track"><div class="bar-fill gold" style="width:${((lp.omega_mibs / maxMibs) * 100).toFixed(1)}%"></div></div>
            <div class="row-val">${lp.omega_mibs.toFixed(1)} MiB/s<small>${lp.omega_rss_mib} MiB RSS</small></div>
          </div>
          <div class="bar-row">
            <div class="row-name">Rust Psi 00</div>
            <div class="bar-track"><div class="bar-fill blue" style="width:${((lp.rust_mibs / maxMibs) * 100).toFixed(1)}%"></div></div>
            <div class="row-val">${lp.rust_mibs.toFixed(1)} MiB/s<small>${lp.rust_rss_mib} MiB RSS</small></div>
          </div>
        </div>`;
    }

    const kernels = rt.kernels || [];
    const maxRate = Math.max(1, ...kernels.map((k) => k.rate));
    $("kernelRows").innerHTML = kernels
      .map(
        (k) => `
        <div class="bar-row">
          <div class="row-name">${esc(k.name)}</div>
          <div class="bar-track"><div class="bar-fill gold" style="width:${((k.rate / maxRate) * 100).toFixed(1)}%"></div></div>
          <div class="row-val">${k.rate.toFixed(1)} ${esc(k.unit)}<small>${k.ms.toFixed(0)} ms · ${k.bin_kib} KiB</small></div>
        </div>`
      )
      .join("");
  }

  function makeSeriesPanel(title, sub, points, fn, unit, color) {
    const w = 520;
    const h = 155;
    const pL = 48;
    const pR = 18;
    const pT = 18;
    const pB = 28;
    const pw = w - pL - pR;
    const ph = h - pT - pB;
    const vals = points.map(fn);
    const maxV = Math.max(...vals, 1) * 1.2;

    const pts = points.map((pt, i) => {
      const x = points.length === 1 ? pL + pw / 2 : pL + (i / (points.length - 1)) * pw;
      const y = pT + ph - (fn(pt) / maxV) * ph;
      return { x, y, pt, v: fn(pt) };
    });
    const d = pts.map((c, i) => `${i === 0 ? "M" : "L"}${c.x.toFixed(1)},${c.y.toFixed(1)}`).join(" ");

    const grid = [0, 0.5, 1]
      .map((f) => {
        const y = pT + ph - f * ph;
        const lbl = (f * maxV).toFixed(unit === "%" ? 0 : 1);
        return `
          <line x1="${pL}" y1="${y.toFixed(1)}" x2="${w - pR}" y2="${y.toFixed(1)}" stroke="#232d40" stroke-dasharray="3 3"/>
          <text x="${pL - 7}" y="${(y + 3.5).toFixed(1)}" text-anchor="end" font-family="ui-monospace, monospace" font-size="10" fill="#657694">${lbl}${esc(unit)}</text>`;
      })
      .join("");

    const marks = pts
      .map(
        (c) => `
        <circle cx="${c.x.toFixed(1)}" cy="${c.y.toFixed(1)}" r="4.5" fill="${color}" stroke="#111620" stroke-width="1.5">
          <title>${esc(c.pt.date)} (${esc(c.pt.revision)}): ${c.v.toFixed(2)}${esc(unit)}</title>
        </circle>
        <text x="${c.x.toFixed(1)}" y="${(c.y - 9).toFixed(1)}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="10.5" font-weight="700" fill="#e6edf7">${c.v.toFixed(1)}${esc(unit)}</text>
        <text x="${c.x.toFixed(1)}" y="${h - 8}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="#657694">${esc(c.pt.revision.slice(0, 7))}</text>`
      )
      .join("");

    return `
      <div class="panel">
        <div class="panel-head">
          <span class="panel-title">${esc(title)}</span>
          <span class="panel-sub">${esc(sub)}</span>
        </div>
        <svg class="ts-svg" viewBox="0 0 ${w} ${h}">
          ${grid}
          ${pts.length > 1 ? `<path d="${d}" fill="none" stroke="${color}" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>` : ""}
          ${marks}
        </svg>
      </div>`;
  }

  function renderHistory(host) {
    const h = host.history || [];
    if (!h.length) {
      $("historyCharts").innerHTML = "";
      return;
    }
    $("historyCharts").innerHTML =
      makeSeriesPanel("Compile Time History", "compiler_snapshot (s)", h, (p) => p.compiler_snapshot_ms / 1000, "s", "#5294ff") +
      makeSeriesPanel("Lexer Parity History", "Omega vs Rust (%)", h, (p) => p.lexer_parity_pct, "%", "#f5b942");
  }

  function renderRawTables(host, prof) {
    const wRows = (prof.compile?.workloads || [])
      .map((w) => {
        const ph = w.phases || {};
        return `
          <tr>
            <td>${esc(w.name)}</td>
            <td><span class="badge ${w.status === "PASS" ? "live" : "fail"}">${esc(w.status)}</span></td>
            <td class="num">${fmtMs(w.wall_ms)}</td>
            <td class="num">${fmtRss(w.rss_mib)}</td>
            <td class="num">${fmtMs(ph.build)}</td>
            <td class="num">${fmtMs(ph.resolve)}</td>
            <td class="num">${fmtMs(ph.type)}</td>
            <td class="num">${fmtMs(ph.prepare)}</td>
            <td class="num">${fmtMs(ph.lower)}</td>
            <td class="num">${fmtMs(ph.check)}</td>
            <td class="num">${fmtMs(ph.native)}</td>
          </tr>`;
      })
      .join("");

    const hRows = [...(host.history || [])]
      .reverse()
      .map(
        (r) => `
        <tr>
          <td>${esc(r.date)}</td>
          <td><a href="https://github.com/CathedralOS/Omega/commit/${esc(r.revision)}" target="_blank" rel="noopener">${esc(r.revision.slice(0, 10))}</a></td>
          <td>${esc(r.profile)}</td>
          <td class="num">${fmtSec(r.build_wall_s)}</td>
          <td class="num">${fmtMs(r.floor_ms)}</td>
          <td class="num">${fmtMs(r.compiler_snapshot_ms)}</td>
          <td class="num">${fmtMs(r.filesystem_ms)}</td>
          <td class="num">${r.lexer_parity_pct.toFixed(1)}%</td>
        </tr>`
      )
      .join("");

    $("rawTables").innerHTML = `
      <div class="table-wrap">
        <table class="raw-table">
          <thead>
            <tr>
              <th>Workload</th><th>Status</th><th class="num">Wall</th><th class="num">RSS</th>
              <th class="num">Build</th><th class="num">Resolve</th><th class="num">Type</th>
              <th class="num">Prepare</th><th class="num">Lower</th><th class="num">Check</th><th class="num">Native</th>
            </tr>
          </thead>
          <tbody>${wRows}</tbody>
        </table>
      </div>
      <div class="table-wrap">
        <table class="raw-table">
          <thead>
            <tr>
              <th>Date</th><th>Commit</th><th>Profile</th><th class="num">Build</th>
              <th class="num">floor</th><th class="num">compiler_snapshot</th><th class="num">filesystem</th><th class="num">Lexer %</th>
            </tr>
          </thead>
          <tbody>${hRows}</tbody>
        </table>
      </div>`;
  }

  init();
})();
