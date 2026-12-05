(() => {
  const PROFILES = [
    { id: "omega-in-rust", name: "Omega in Rust", color: "#3f6b47", priority: "Baseline" },
    { id: "omega-in-omega-rust", name: "Omega in [Omega in Rust]", color: "#2c5b8f", priority: "Compile" },
    { id: "omega-in-omega-epsilon", name: "Omega in [Omega in Epsilon]", color: "#7c4a8a", priority: "Compile" },
    { id: "omega-in-omega-omega-rust", name: "Omega in [Omega in [Omega in Rust]]", color: "#b0403a", priority: "Secondary" },
    { id: "omega-in-omega-omega-epsilon", name: "Omega in [Omega in [Omega in Epsilon]]", color: "#9e6710", priority: "Target", target: true },
  ];

  const PHASES = [
    { key: "build", label: "Build", color: "#8c8273" },
    { key: "lex_parse", label: "Lex/Parse", color: "#2d8a8a" },
    { key: "resolve", label: "Resolve", color: "#2c5b8f" },
    { key: "type", label: "Type", color: "#5856a8" },
    { key: "prepare", label: "Prepare", color: "#8c4d96" },
    { key: "lower", label: "Lower", color: "#c96a2b" },
    { key: "check", label: "Check", color: "#b0403a" },
    { key: "native", label: "Native", color: "#3f6b47" },
    { key: "other", label: "Other", color: "#bfb5a2" },
  ];

  const HIST_WORKLOADS = [
    { key: "filesystem_ms", label: "filesystem", color: "#b0403a" },
    { key: "numerical_ms", label: "numerical", color: "#c96a2b" },
    { key: "generics_heavy_ms", label: "generics_heavy", color: "#8c4d96" },
    { key: "compiler_snapshot_ms", label: "compiler_snapshot", color: "#2c5b8f" },
    { key: "floor_ms", label: "floor", color: "#3f6b47" },
  ];

  const state = {
    targets: [],
    machines: {},
    selectedTarget: null,
    selectedMachine: null,
    selectedProfile: "omega-in-rust",
    phaseMode: "log",
    compileHistWorkload: "all",
    otherHistMetric: "lexer",
    compareSelected: new Set(["omega-in-rust", "rust-psi00-ref"]),
    compareView: "all",
  };

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmtMs = (ms) => (ms == null ? "—" : ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(0)} ms`);
  const fmtSec = (s) => (s == null ? "—" : s >= 60 ? `${Math.floor(s / 60)}m ${Math.round(s % 60)}s` : `${s.toFixed(1)} s`);
  const fmtRss = (mib) => (mib == null ? "—" : mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(0)} MiB`);
  const mKey = (t, m) => `${t}/${m}`;

  function currentHost() {
    return state.selectedMachine ? state.machines[mKey(state.selectedTarget, state.selectedMachine)] : null;
  }

  function currentTargetObj() {
    return state.targets.find((t) => t.id === state.selectedTarget);
  }

  async function init() {
    const idx = await fetch("data/index.json").then((r) => r.json());
    state.targets = idx.targets || [];

    const jobs = [];
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        if (!m.file) continue;
        jobs.push(
          fetch(`data/${m.file}`)
            .then((r) => (r.ok ? r.json() : null))
            .then((d) => {
              if (d) state.machines[mKey(t.id, m.id)] = d;
            })
            .catch(() => {})
        );
      }
    }
    await Promise.all(jobs);

    // Ignore GitHub theme hashes if someone arrives from an older link.
    const rawHash = window.location.hash.replace(/^#/, "");
    const [hashTarget, hashMachine] = rawHash.startsWith("gh-") ? ["", ""] : rawHash.split("/");
    const firstLive = state.targets.find((t) => (t.machines || []).some((m) => state.machines[mKey(t.id, m.id)]));
    state.selectedTarget = state.targets.some((t) => t.id === hashTarget)
      ? hashTarget
      : firstLive?.id || state.targets[0]?.id;
    pickDefaultMachine(hashMachine);

    wireControls();
    renderHostTabs();
    renderMachineSelect();
    renderDashboard();
  }

  function pickDefaultMachine(preferredId) {
    const list = currentTargetObj()?.machines || [];
    state.selectedMachine = preferredId && list.some((m) => m.id === preferredId) ? preferredId : list[0]?.id || null;
  }

  function updateHash() {
    const hash = state.selectedMachine ? `#${state.selectedTarget}/${state.selectedMachine}` : `#${state.selectedTarget}`;
    history.replaceState(null, "", hash);
  }

  function wireControls() {
    $("machineSelect").addEventListener("change", (e) => {
      state.selectedMachine = e.target.value;
      updateHash();
      renderDashboard();
    });
    $("modeLog").addEventListener("click", () => setPhaseMode("log"));
    $("modePct").addEventListener("click", () => setPhaseMode("pct"));

    $("otherHistFilter").querySelectorAll(".mode-btn").forEach((b) => {
      b.addEventListener("click", () => {
        state.otherHistMetric = b.dataset.metric;
        $("otherHistFilter").querySelectorAll(".mode-btn").forEach((x) => x.classList.toggle("active", x === b));
        renderHistory(currentHost());
      });
    });

    $("openCompareBtn").addEventListener("click", () => openCompare("all"));
    document.querySelectorAll(".popout-btn").forEach((b) => {
      b.addEventListener("click", () => openCompare(b.dataset.compareTab || "all"));
    });
    $("closeCompareBtn").addEventListener("click", () => $("compareModal").close());
    $("compareModal").addEventListener("click", (e) => {
      if (e.target === $("compareModal")) $("compareModal").close();
    });
    $("compareViewTabs").querySelectorAll(".mode-btn").forEach((b) => {
      b.addEventListener("click", () => {
        state.compareView = b.dataset.view;
        syncCompareTabs();
        renderCompareModal();
      });
    });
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
        const live = (t.machines || []).some((m) => state.machines[mKey(t.id, m.id)]);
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
      .map((m) => `<option value="${esc(m.id)}" ${m.id === state.selectedMachine ? "selected" : ""}>${esc(m.label)}</option>`)
      .join("");
  }

  function renderDashboard() {
    const host = currentHost();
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
    renderStats(active);
    renderPipelinePhases(active);
    renderRuntime(active);
    renderCompileHistFilter();
    renderHistory(host);
    renderRawTables(host, active);
  }

  function renderProfiles(host, active) {
    const grid = $("profileGrid");
    grid.innerHTML = PROFILES.map((spec) => {
      const found = host.profiles.find((p) => p.id === spec.id);
      const isAct = found && active && found.id === active.id;
      if (found) {
        const lex = found.runtime?.lexer;
        return `
          <button class="profile-card ${isAct ? "active" : ""}" data-prof="${esc(spec.id)}" type="button">
            <div class="profile-top">
              <span class="profile-name">${esc(spec.name)}</span>
              <span class="badge live">LIVE</span>
            </div>
            <div class="profile-metrics">
              <span>Build <b>${fmtSec(found.build_wall_s)}</b></span>
              <span>Compile <b>${found.compile ? `${found.compile.passed}/${found.compile.total}` : "—"}</b></span>
              <span>Lexer <b>${lex ? `${lex.omega_mibs} MiB/s` : "—"}</b></span>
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

  function renderStats(prof) {
    const passing = (prof.compile?.workloads || []).filter((w) => w.status === "PASS" && w.wall_ms != null);
    const minW = passing.length ? Math.min(...passing.map((w) => w.wall_ms)) : null;
    const maxW = passing.length ? Math.max(...passing.map((w) => w.wall_ms)) : null;
    const lex = prof.runtime?.lexer;
    const liveTargets = state.targets.filter((t) => (t.machines || []).some((m) => state.machines[mKey(t.id, m.id)])).length;

    $("statGrid").innerHTML = `
      <div class="stat-card">
        <div class="stat-label">Compiler Build Wall</div>
        <div class="stat-val cobalt">${fmtSec(prof.build_wall_s)}</div>
        <div class="stat-sub">${esc(prof.name)} (release)</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Compile Suite</div>
        <div class="stat-val">${prof.compile ? `${prof.compile.passed} / ${prof.compile.total}` : "—"}</div>
        <div class="stat-sub">range ${fmtMs(minW)} – ${fmtMs(maxW)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Runtime Suite</div>
        <div class="stat-val sage">${prof.runtime ? `${prof.runtime.passed} / ${prof.runtime.total}` : "—"}</div>
        <div class="stat-sub">native/Psi AGREE · ${liveTargets}/${state.targets.length} targets</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">omega_lexer Throughput</div>
        <div class="stat-val amber">${lex ? `${lex.omega_mibs.toFixed(1)} MiB/s` : "—"}</div>
        <div class="stat-sub">${lex ? `${lex.omega_mtok_s} M tok/s · ${lex.omega_rss_mib} MiB RSS` : "—"}</div>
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
            <div class="stacked-track"><div class="stacked-bar" style="width:${barWidthPct.toFixed(1)}%">${segs}</div></div>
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
      $("kernelRows").innerHTML = "";
      return;
    }

    const rows = [];
    if (rt.lexer) {
      rows.push({
        name: "omega_lexer",
        rate: rt.lexer.omega_mibs,
        label: `${rt.lexer.omega_mibs.toFixed(1)} MiB/s`,
        sub: `${rt.lexer.omega_ms.toFixed(0)} ms · ${rt.lexer.omega_bin_kib} KiB`,
        pct: 100,
        cls: "sage",
      });
    }
    const kernels = rt.kernels || [];
    const maxRate = Math.max(1, ...kernels.map((k) => k.rate));
    for (const k of kernels) {
      rows.push({
        name: k.name,
        rate: k.rate,
        label: `${k.rate.toFixed(1)} ${k.unit}`,
        sub: `${k.ms.toFixed(0)} ms · ${k.bin_kib} KiB`,
        pct: (k.rate / maxRate) * 100,
        cls: "amber",
      });
    }

    $("kernelRows").innerHTML = rows
      .map(
        (r) => `
        <div class="bar-row">
          <div class="row-name">${esc(r.name)}</div>
          <div class="bar-track"><div class="bar-fill ${r.cls}" style="width:${r.pct.toFixed(1)}%"></div></div>
          <div class="row-val">${esc(r.label)}<small>${esc(r.sub)}</small></div>
        </div>`
      )
      .join("");
  }

  function renderCompileHistFilter() {
    const el = $("compileHistFilter");
    const opts = [{ key: "all", label: "All" }, ...HIST_WORKLOADS.map((w) => ({ key: w.key, label: w.label }))];
    el.innerHTML = opts
      .map((o) => `<button class="mode-btn ${state.compileHistWorkload === o.key ? "active" : ""}" data-wk="${esc(o.key)}" type="button">${esc(o.label)}</button>`)
      .join("");
    el.querySelectorAll(".mode-btn").forEach((b) => {
      b.addEventListener("click", () => {
        state.compileHistWorkload = b.dataset.wk;
        renderCompileHistFilter();
        renderHistory(currentHost());
      });
    });
  }

  function renderMultiLineSvg(points, seriesList, unit) {
    const w = 520;
    const h = 175;
    const pL = 50;
    const pR = 24;
    const pT = 16;
    const pB = 28;
    const pw = w - pL - pR;
    const ph = h - pT - pB;

    const allVals = seriesList.flatMap((s) => points.map(s.fn).filter((v) => v != null));
    const maxV = Math.max(...allVals, 1) * 1.15;

    const grid = [0, 0.5, 1]
      .map((f) => {
        const y = pT + ph - f * ph;
        const lbl = (f * maxV).toFixed(maxV >= 20 ? 0 : 1);
        return `
          <line x1="${pL}" y1="${y.toFixed(1)}" x2="${w - pR}" y2="${y.toFixed(1)}" stroke="rgba(46,42,36,0.13)" stroke-dasharray="3 3"/>
          <text x="${pL - 7}" y="${(y + 3.5).toFixed(1)}" text-anchor="end" font-family="ui-monospace, monospace" font-size="10" fill="#867b6c">${lbl}${esc(unit)}</text>`;
      })
      .join("");

    const xLabels = points
      .map((pt, i) => {
        const x = points.length === 1 ? pL + pw / 2 : pL + (i / (points.length - 1)) * pw;
        return `<text x="${x.toFixed(1)}" y="${h - 8}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="#867b6c">${esc(pt.revision.slice(0, 7))} (${esc(pt.date.slice(5))})</text>`;
      })
      .join("");

    const drawn = seriesList
      .map((s, sIdx) => {
        const pts = points
          .map((pt, i) => {
            const v = s.fn(pt);
            if (v == null) return null;
            const x = points.length === 1 ? pL + pw / 2 + (sIdx - (seriesList.length - 1) / 2) * 34 : pL + (i / (points.length - 1)) * pw;
            const y = pT + ph - (v / maxV) * ph;
            return { x, y, v, pt };
          })
          .filter(Boolean);
        if (!pts.length) return "";
        const d = pts.map((c, i) => `${i === 0 ? "M" : "L"}${c.x.toFixed(1)},${c.y.toFixed(1)}`).join(" ");
        const dots = pts
          .map(
            (c) => `
            <circle cx="${c.x.toFixed(1)}" cy="${c.y.toFixed(1)}" r="4.5" fill="${s.color}" stroke="#faf6ed" stroke-width="1.5">
              <title>${esc(s.label)} · ${esc(c.pt.date)} (${esc(c.pt.revision)}): ${c.v.toFixed(2)}${esc(unit)}</title>
            </circle>
            <text x="${c.x.toFixed(1)}" y="${(c.y - 8).toFixed(1)}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" font-weight="700" fill="${s.color}">${c.v.toFixed(maxV >= 50 ? 0 : 1)}${esc(unit)}</text>`
          )
          .join("");
        return `${pts.length > 1 ? `<path d="${d}" fill="none" stroke="${s.color}" stroke-width="2" stroke-linecap="round"/>` : ""}${dots}`;
      })
      .join("");

    const legend = seriesList
      .map((s) => `<span class="legend-chip"><span class="swatch" style="background:${s.color}"></span>${esc(s.label)}</span>`)
      .join("");

    return `<div class="hist-legend">${legend}</div><svg class="ts-svg" viewBox="0 0 ${w} ${h}">${grid}${xLabels}${drawn}</svg>`;
  }

  function renderHistory(host) {
    if (!host) return;
    const h = host.history || [];
    if (!h.length) {
      $("compileHistChart").innerHTML = "";
      $("otherHistChart").innerHTML = "";
      return;
    }

    const activeSeries =
      state.compileHistWorkload === "all"
        ? HIST_WORKLOADS.map((w) => ({ label: w.label, color: w.color, fn: (pt) => (pt[w.key] != null ? pt[w.key] / 1000 : null) }))
        : HIST_WORKLOADS.filter((w) => w.key === state.compileHistWorkload).map((w) => ({
            label: w.label,
            color: w.color,
            fn: (pt) => (pt[w.key] != null ? pt[w.key] / 1000 : null),
          }));

    $("compileHistChart").innerHTML = renderMultiLineSvg(h, activeSeries, "s");

    if (state.otherHistMetric === "build") {
      $("otherHistChart").innerHTML = renderMultiLineSvg(
        h,
        [{ label: "Compiler Build Wall", color: "#2c5b8f", fn: (pt) => pt.build_wall_s }],
        "s"
      );
    } else {
      $("otherHistChart").innerHTML = renderMultiLineSvg(
        h,
        [{ label: "omega_lexer", color: "#3f6b47", fn: (pt) => pt.lexer_mibs }],
        " MiB/s"
      );
    }
  }

  function openCompare(view) {
    state.compareView = view;
    syncCompareTabs();
    renderCompareModal();
    $("compareModal").showModal();
  }

  function syncCompareTabs() {
    $("compareViewTabs").querySelectorAll(".mode-btn").forEach((b) => {
      b.classList.toggle("active", b.dataset.view === state.compareView);
    });
  }

  function renderCompareModal() {
    const host = currentHost();
    if (!host) return;
    $("compareMeta").textContent = `${host.target} · ${host.host}`;

    const available = [
      ...PROFILES.map((spec) => ({
        id: spec.id,
        name: spec.name,
        color: spec.color,
        live: host.profiles.some((p) => p.id === spec.id),
      })),
      {
        id: "rust-psi00-ref",
        name: "Rust Psi 00 (lexer ref)",
        color: "#2c5b8f",
        live: host.profiles.some((p) => p.runtime?.lexer?.rust_mibs != null),
      },
    ];

    $("compareChecks").innerHTML = available
      .map((item) => {
        const checked = item.live && state.compareSelected.has(item.id);
        return `
          <label class="check-chip ${item.live ? "" : "disabled"}">
            <input type="checkbox" data-cid="${esc(item.id)}" ${checked ? "checked" : ""} ${item.live ? "" : "disabled"} />
            <span class="swatch" style="background:${item.color}"></span>
            <span>${esc(item.name)}</span>
          </label>`;
      })
      .join("");

    $("compareChecks").querySelectorAll("input[type=checkbox]").forEach((cb) => {
      cb.addEventListener("change", () => {
        if (cb.checked) state.compareSelected.add(cb.dataset.cid);
        else state.compareSelected.delete(cb.dataset.cid);
        renderCompareModal();
      });
    });

    const selectedProfs = host.profiles.filter((p) => state.compareSelected.has(p.id));
    const includeRustRef = state.compareSelected.has("rust-psi00-ref");
    const sections = [];

    if (state.compareView === "all" || state.compareView === "compile") {
      // Compiler build wall comparison + workload compile comparison
      const maxBuild = Math.max(1, ...selectedProfs.map((p) => p.build_wall_s || 0));
      const buildBars = selectedProfs
        .map((p) => {
          const sp = PROFILES.find((x) => x.id === p.id);
          const pct = p.build_wall_s ? (p.build_wall_s / maxBuild) * 100 : 0;
          return `
            <div class="bar-row">
              <div class="row-name">${esc(p.name)}</div>
              <div class="bar-track"><div class="bar-fill" style="width:${pct.toFixed(1)}%;background:${sp?.color || "#3f6b47"}"></div></div>
              <div class="row-val">${fmtSec(p.build_wall_s)}</div>
            </div>`;
        })
        .join("");

      const workloadNames = ["floor", "compiler_snapshot", "generics_heavy", "numerical", "filesystem"];
      const maxWl = Math.max(
        1000,
        ...selectedProfs.flatMap((p) =>
          workloadNames.map((n) => p.compile?.workloads?.find((w) => w.name === n)?.wall_ms || 0)
        )
      );
      const maxLog = Math.log(maxWl / 1000 + 1);

      const wlRows = workloadNames
        .map((wname) => {
          const lines = selectedProfs
            .map((p) => {
              const sp = PROFILES.find((x) => x.id === p.id);
              const row = p.compile?.workloads?.find((w) => w.name === wname);
              const pct = row?.wall_ms ? Math.max(6, (Math.log(row.wall_ms / 1000 + 1) / maxLog) * 100) : 0;
              return `
                <div class="group-bar-line">
                  <div class="bar-track"><div class="bar-fill" style="width:${pct.toFixed(1)}%;background:${sp?.color || "#3f6b47"}"></div></div>
                  <div class="group-val">${fmtMs(row?.wall_ms)} · ${esc(p.name.replace("Omega in ", ""))}</div>
                </div>`;
            })
            .join("");
          return `<div class="bar-row"><div class="row-name">${esc(wname)}</div><div class="group-stack" style="grid-column:2 / 4">${lines}</div></div>`;
        })
        .join("");

      sections.push(`
        <div class="panel">
          <div class="panel-head"><span class="panel-title">Compiler Build Wall Time</span></div>
          <div class="kernel-rows">${buildBars || "<span class='panel-sub'>Select at least one profile.</span>"}</div>
        </div>
        <div class="panel">
          <div class="panel-head"><span class="panel-title">Compile Cost by Workload (log scale)</span></div>
          <div class="kernel-rows">${wlRows}</div>
        </div>`);
    }

    if (state.compareView === "all" || state.compareView === "runtime") {
      // Cross-profile Lexer comparison (including Rust Psi 00 reference)
      const lexEntries = [];
      for (const p of selectedProfs) {
        if (p.runtime?.lexer) {
          const sp = PROFILES.find((x) => x.id === p.id);
          lexEntries.push({
            label: `${p.name} (omega_lexer)`,
            mibs: p.runtime.lexer.omega_mibs,
            rss: p.runtime.lexer.omega_rss_mib,
            color: sp?.color || "#3f6b47",
          });
        }
      }
      const refLex = host.profiles.find((p) => p.runtime?.lexer?.rust_mibs != null)?.runtime?.lexer;
      if (includeRustRef && refLex) {
        lexEntries.push({
          label: "Rust Psi 00 (reference)",
          mibs: refLex.rust_mibs,
          rss: refLex.rust_rss_mib,
          color: "#2c5b8f",
        });
      }
      const maxLex = Math.max(1, ...lexEntries.map((e) => e.mibs));
      const rustBase = refLex?.rust_mibs || null;

      const lexBars = lexEntries
        .map((e) => {
          const ratio = rustBase && e.label !== "Rust Psi 00 (reference)" ? ` · ${((e.mibs / rustBase) * 100).toFixed(1)}% of Rust` : "";
          return `
            <div class="bar-row">
              <div class="row-name" title="${esc(e.label)}">${esc(e.label)}</div>
              <div class="bar-track"><div class="bar-fill" style="width:${((e.mibs / maxLex) * 100).toFixed(1)}%;background:${e.color}"></div></div>
              <div class="row-val">${e.mibs.toFixed(1)} MiB/s<small>${e.rss} MiB RSS${esc(ratio)}</small></div>
            </div>`;
        })
        .join("");

      sections.push(`
        <div class="panel">
          <div class="panel-head">
            <span class="panel-title">Cross-Profile Lexer Throughput (65.07 MB frozen source)</span>
            <span class="panel-sub">Higher is better</span>
          </div>
          <div class="kernel-rows">${lexBars || "<span class='panel-sub'>Select at least one profile.</span>"}</div>
        </div>`);
    }

    $("compareBody").innerHTML = sections.join("");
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
          <td class="num">${fmtMs(r.numerical_ms)}</td>
          <td class="num">${fmtMs(r.filesystem_ms)}</td>
          <td class="num">${r.lexer_mibs != null ? `${r.lexer_mibs.toFixed(1)} MiB/s` : "—"}</td>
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
              <th class="num">floor</th><th class="num">compiler_snapshot</th><th class="num">numerical</th><th class="num">filesystem</th><th class="num">omega_lexer</th>
            </tr>
          </thead>
          <tbody>${hRows}</tbody>
        </table>
      </div>`;
  }

  init();
})();
