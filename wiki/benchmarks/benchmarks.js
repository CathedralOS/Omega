(() => {
  const PROFILES = [
    { id: "omega-in-rust", name: "Ω in Rust", color: "#4a6b43", priority: "Baseline" },
    { id: "omega-in-omega-rust", name: "Ω in [Ω in Rust]", color: "#587082", priority: "Compile" },
    { id: "omega-in-omega-epsilon", name: "Ω in [Ω in Epsilon]", color: "#7d647c", priority: "Compile" },
    { id: "omega-in-omega-omega-rust", name: "Ω in [Ω in [Ω in Rust]]", color: "#a65d53", priority: "Secondary" },
    { id: "omega-in-omega-omega-epsilon", name: "Ω in [Ω in [Ω in Epsilon]]", color: "#8f6b29", priority: "Target", target: true },
  ];

  // Calm earthy palette aligned with wiki/status (6 grouped phases + Other).
  const PHASES = [
    { key: "front", label: "Build / Front", keys: ["build", "lex_parse"], color: "#b5aa96" },
    { key: "resolve_type", label: "Resolve / Type", keys: ["resolve", "type"], color: "#6e8291" },
    { key: "prepare", label: "Prepare", keys: ["prepare"], color: "#b59156" },
    { key: "lower", label: "Lower", keys: ["lower"], color: "#c28c68" },
    { key: "check", label: "Check", keys: ["check"], color: "#b5695f" },
    { key: "native", label: "Native", keys: ["native"], color: "#62825b" },
    { key: "other", label: "Other", keys: [], color: "#dad2c2" },
  ];

  const COMPILE_HIST_OPTS = [
    { key: "build_wall_s", label: "Compiler itself (build)", unit: "s", color: "#587082", scale: 1 },
    { key: "all_workloads", label: "All workloads (log)", unit: "s", color: "#4a6b43", scale: 0.001 },
    { key: "filesystem_ms", label: "filesystem", unit: "s", color: "#b5695f", scale: 0.001 },
    { key: "numerical_ms", label: "numerical", unit: "s", color: "#c28c68", scale: 0.001 },
    { key: "generics_heavy_ms", label: "generics_heavy", unit: "s", color: "#b59156", scale: 0.001 },
    { key: "compiler_snapshot_ms", label: "compiler_snapshot", unit: "s", color: "#6e8291", scale: 0.001 },
    { key: "floor_ms", label: "floor", unit: "s", color: "#62825b", scale: 0.001 },
  ];

  const RUNTIME_HIST_OPTS = [
    { key: "lexer_mibs", label: "omega_lexer (MiB/s)", unit: " MiB/s", color: "#4a6b43" },
    { key: "call_heavy_ms", label: "call_heavy (M/s)", unit: " M/s", color: "#8f6b29" },
    { key: "simd_ms", label: "simd (M/s)", unit: " M/s", color: "#587082" },
    { key: "aggregate_memory_ms", label: "aggregate_memory (M/s)", unit: " M/s", color: "#7d647c" },
    { key: "numerical_rt_ms", label: "numerical (M/s)", unit: " M/s", color: "#a65d53" },
  ];

  const state = {
    targets: [],
    machines: {},
    selectedTarget: null,
    selectedMachine: null,
    selectedProfile: "omega-in-rust",
    compareOverlays: new Set(),
    phaseMode: "log",
    compileHistKey: "build_wall_s",
    runtimeHistKey: "lexer_mibs",
  };

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmtMs = (ms) => (ms == null ? "—" : ms >= 1000 ? `${(ms / 1000).toFixed(2)} s` : `${ms.toFixed(0)} ms`);
  const fmtSec = (s) => (s == null ? "—" : s >= 60 ? `${Math.floor(s / 60)}m ${Math.round(s % 60)}s` : `${s.toFixed(1)} s`);
  const fmtRss = (mib) => (mib == null ? "—" : mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(0)} MiB`);
  const mKey = (t, m) => `${t}/${m}`;
  const profSpec = (id) => PROFILES.find((p) => p.id === id) || { id, name: id, color: "#4a6b43" };

  function currentHost() {
    return state.selectedMachine ? state.machines[mKey(state.selectedTarget, state.selectedMachine)] : null;
  }

  function currentTargetObj() {
    return state.targets.find((t) => t.id === state.selectedTarget);
  }

  function activeProfileList(host) {
    const list = [];
    const primary = host.profiles.find((p) => p.id === state.selectedProfile) || host.profiles[0];
    if (primary) list.push(primary);
    for (const p of host.profiles) {
      if (p.id !== primary?.id && state.compareOverlays.has(p.id)) {
        list.push(p);
      }
    }
    return list;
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

    const rawHash = window.location.hash.replace(/^#/, "");
    const [hashTarget, hashMachine] = rawHash.startsWith("gh-") ? ["", ""] : rawHash.split("/");
    const firstLive = state.targets.find((t) => (t.machines || []).some((m) => state.machines[mKey(t.id, m.id)]));
    state.selectedTarget = state.targets.some((t) => t.id === hashTarget)
      ? hashTarget
      : firstLive?.id || state.targets[0]?.id;
    pickDefaultMachine(hashMachine);

    initHistorySelects();
    wireControls();
    renderHostTabs();
    renderMachineSelect();
    renderDashboard();
  }

  function initHistorySelects() {
    $("compileHistSelect").innerHTML = COMPILE_HIST_OPTS.map(
      (o) => `<option value="${esc(o.key)}" ${o.key === state.compileHistKey ? "selected" : ""}>${esc(o.label)}</option>`
    ).join("");
    $("runtimeHistSelect").innerHTML = RUNTIME_HIST_OPTS.map(
      (o) => `<option value="${esc(o.key)}" ${o.key === state.runtimeHistKey ? "selected" : ""}>${esc(o.label)}</option>`
    ).join("");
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
    $("compileHistSelect").addEventListener("change", (e) => {
      state.compileHistKey = e.target.value;
      renderHistory(currentHost());
    });
    $("runtimeHistSelect").addEventListener("change", (e) => {
      state.runtimeHistKey = e.target.value;
      renderHistory(currentHost());
    });
    // Close Compare dropdown on outside click.
    document.addEventListener("click", (e) => {
      const menu = $("compareMenu");
      if (menu.open && !menu.contains(e.target)) menu.open = false;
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

  function renderCompareDropdown(host) {
    const box = $("compareChecks");
    const summary = $("compareSummary");
    if (!host) {
      box.innerHTML = `<span class="panel-sub">No profiles available</span>`;
      summary.textContent = "Compare";
      return;
    }

    const items = PROFILES.filter((p) => p.id !== state.selectedProfile).map((p) => ({
      id: p.id,
      label: p.name,
      color: p.color,
      live: host.profiles.some((hp) => hp.id === p.id),
    }));
    if (host.profiles.some((hp) => hp.runtime?.lexer?.rust_mibs != null)) {
      items.push({
        id: "rust-psi00-ref",
        label: "Rust Psi 00 (lexer)",
        color: "#6b7c8a",
        live: true,
      });
    }

    const activeCount = items.filter((i) => i.live && state.compareOverlays.has(i.id)).length;
    summary.textContent = activeCount > 0 ? `Compare (${activeCount})` : "Compare";

    box.innerHTML = items
      .map((item) => {
        const checked = item.live && state.compareOverlays.has(item.id);
        return `
          <label class="cmp-opt ${item.live ? "" : "disabled"}">
            <input type="checkbox" data-cid="${esc(item.id)}" ${checked ? "checked" : ""} ${item.live ? "" : "disabled"} />
            <span class="swatch" style="background:${item.color}"></span>
            <span>${esc(item.label)}</span>
          </label>`;
      })
      .join("");

    box.querySelectorAll("input[type=checkbox]").forEach((cb) => {
      cb.addEventListener("change", () => {
        if (cb.checked) state.compareOverlays.add(cb.dataset.cid);
        else state.compareOverlays.delete(cb.dataset.cid);
        renderDashboard();
      });
    });
  }

  function renderDashboard() {
    const host = currentHost();
    const body = $("dashBody");
    const empty = $("emptyState");

    renderCompareDropdown(host);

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
    const overlayProfiles = activeProfileList(host);

    renderProfiles(host, active, overlayProfiles);
    renderStats(active);
    renderPipelinePhases(overlayProfiles);
    renderRuntime(host, overlayProfiles);
    renderHistory(host);
    renderRawTables(host, active);
  }

  function renderProfiles(host, active, overlayProfiles) {
    const grid = $("profileGrid");
    const legendParts = overlayProfiles.map((p) => profSpec(p.id).name);
    if (state.compareOverlays.has("rust-psi00-ref")) legendParts.push("Rust Psi 00 (lexer)");
    $("overlayLegend").textContent = legendParts.length > 1 ? `Overlaying: ${legendParts.join(" vs ")}` : "";

    grid.innerHTML = PROFILES.map((spec) => {
      const found = host.profiles.find((p) => p.id === spec.id);
      const isAct = found && active && found.id === active.id;
      const isCmp = found && !isAct && state.compareOverlays.has(spec.id);
      if (found) {
        const lex = found.runtime?.lexer;
        return `
          <button class="profile-card ${isAct ? "active" : ""}" data-prof="${esc(spec.id)}" type="button">
            <div class="profile-top">
              <span class="profile-name">${esc(spec.name)}</span>
              <span class="badge live">${isCmp ? "OVERLAY" : "LIVE"}</span>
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
        state.compareOverlays.delete(state.selectedProfile);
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
        <div class="stat-label">Compiler Build</div>
        <div class="stat-val">${fmtSec(prof.build_wall_s)}</div>
        <div class="stat-sub">${esc(profSpec(prof.id).name)} (release)</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Compile Suite</div>
        <div class="stat-val">${prof.compile ? `${prof.compile.passed} / ${prof.compile.total}` : "—"}</div>
        <div class="stat-sub">${fmtMs(minW)} – ${fmtMs(maxW)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Runtime Suite</div>
        <div class="stat-val sage">${prof.runtime ? `${prof.runtime.passed} / ${prof.runtime.total}` : "—"}</div>
        <div class="stat-sub">native/Psi AGREE · ${liveTargets}/${state.targets.length} targets</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">omega_lexer</div>
        <div class="stat-val amber">${lex ? `${lex.omega_mibs.toFixed(1)} MiB/s` : "—"}</div>
        <div class="stat-sub">${lex ? `${lex.omega_mtok_s} M tok/s · ${lex.omega_rss_mib} MiB RSS` : "—"}</div>
      </div>`;
  }

  function renderPipelinePhases(profs) {
    const primary = profs[0];
    $("activeProfileLabel").textContent = profs.map((p) => profSpec(p.id).name).join(" vs ");
    $("phaseLegend").innerHTML = PHASES.map(
      (ph) => `<span class="legend-chip"><span class="swatch" style="background:${ph.color}"></span>${esc(ph.label)}</span>`
    ).join("");

    const workloads = primary.compile?.workloads || [];
    const passingNames = workloads.filter((w) => w.status === "PASS" && w.wall_ms != null).map((w) => w.name);
    const failing = workloads.filter((w) => w.status !== "PASS");

    const allWallMs = profs.flatMap((p) =>
      passingNames.map((n) => p.compile?.workloads?.find((w) => w.name === n)?.wall_ms || 0)
    );
    const maxLog = Math.max(1, ...allWallMs.map((ms) => Math.log(ms / 1000 + 1)));
    const compact = profs.length > 1;

    $("phaseRows").innerHTML = passingNames
      .map((wname) => {
        const bars = profs
          .map((p) => {
            const w = p.compile?.workloads?.find((x) => x.name === wname);
            if (!w || w.wall_ms == null) return "";
            const rawPh = w.phases || {};
            let knownSum = 0;
            const grouped = PHASES.map((ph) => {
              if (ph.key === "other") return 0;
              const sum = ph.keys.reduce((a, k) => a + (rawPh[k] || 0), 0);
              knownSum += sum;
              return sum;
            });
            const otherMs = Math.max(0, w.wall_ms - knownSum);
            const denom = Math.max(w.wall_ms, knownSum, 1);
            const barWidthPct = state.phaseMode === "pct" ? 100 : Math.max(8, (Math.log(w.wall_ms / 1000 + 1) / maxLog) * 100);

            const segs = PHASES.map((ph, idx) => {
              const val = ph.key === "other" ? otherMs : grouped[idx];
              if (val <= 0) return "";
              const share = (val / denom) * 100;
              return `<div class="seg" style="width:${share.toFixed(2)}%;background:${ph.color}" title="${esc(profSpec(p.id).name)} · ${esc(ph.label)}: ${fmtMs(val)} (${share.toFixed(1)}%)"></div>`;
            }).join("");

            return `<div class="stacked-track ${compact ? "compact" : ""}"><div class="stacked-bar" style="width:${barWidthPct.toFixed(1)}%">${segs}</div></div>`;
          })
          .join("");

        const w0 = primary.compile?.workloads?.find((x) => x.name === wname);
        return `
          <div class="phase-row">
            <div class="row-name">${esc(wname)}</div>
            <div class="overlay-stack">${bars}</div>
            <div class="row-val">${fmtMs(w0?.wall_ms)}<small>${fmtRss(w0?.rss_mib)}</small></div>
          </div>`;
      })
      .join("");

    const alerts = [];
    for (const f of failing) {
      alerts.push(`<span class="alert-pill fail" title="${esc(f.error || "")}">${esc(f.name)} FAIL</span>`);
    }
    for (const fl of primary.compile?.scaling_flags || []) {
      alerts.push(`<span class="alert-pill warn">${esc(fl)}</span>`);
    }
    $("alertStrip").innerHTML = alerts.join("");
    $("alertStrip").hidden = alerts.length === 0;
  }

  function renderRuntime(host, profs) {
    const primary = profs[0];
    const rt = primary?.runtime;
    if (!rt) {
      $("kernelRows").innerHTML = "";
      return;
    }

    const showRustRef = state.compareOverlays.has("rust-psi00-ref");
    const rows = [];

    // Row 1: omega_lexer (with optional profile overlays + Rust Psi 00 reference overlay)
    const lexBars = [];
    for (const p of profs) {
      if (p.runtime?.lexer) {
        lexBars.push({
          label: profSpec(p.id).name,
          val: p.runtime.lexer.omega_mibs,
          color: profSpec(p.id).color,
          sub: `${p.runtime.lexer.omega_ms.toFixed(0)} ms · ${p.runtime.lexer.omega_rss_mib} MiB`,
        });
      }
    }
    const refLex = host.profiles.find((p) => p.runtime?.lexer?.rust_mibs != null)?.runtime?.lexer;
    if (showRustRef && refLex) {
      lexBars.push({
        label: "Rust Psi 00",
        val: refLex.rust_mibs,
        color: "#6b7c8a",
        sub: `${refLex.rust_ms.toFixed(0)} ms · ${refLex.rust_rss_mib} MiB`,
      });
    }
    if (lexBars.length) {
      const maxLex = Math.max(1, ...lexBars.map((b) => b.val));
      const compact = lexBars.length > 1;
      const pctNote =
        showRustRef && refLex && rt.lexer
          ? `${((rt.lexer.omega_mibs / refLex.rust_mibs) * 100).toFixed(1)}% of Rust`
          : `${rt.lexer.omega_ms.toFixed(0)} ms · ${rt.lexer.omega_bin_kib} KiB`;
      rows.push(`
        <div class="bar-row">
          <div class="row-name">omega_lexer</div>
          <div class="overlay-stack">
            ${lexBars
              .map(
                (b) =>
                  `<div class="bar-track ${compact ? "compact" : ""}" title="${esc(b.label)}: ${b.val.toFixed(1)} MiB/s (${esc(b.sub)})"><div class="bar-fill" style="width:${((b.val / maxLex) * 100).toFixed(1)}%;background:${b.color}"></div></div>`
              )
              .join("")}
          </div>
          <div class="row-val">${rt.lexer.omega_mibs.toFixed(1)} MiB/s<small>${esc(pctNote)}</small></div>
        </div>`);
    }

    const kernelNames = (rt.kernels || []).map((k) => k.name);
    const maxKernelRate = Math.max(
      1,
      ...profs.flatMap((p) => (p.runtime?.kernels || []).map((k) => k.rate))
    );
    const kCompact = profs.length > 1;

    for (const kname of kernelNames) {
      const k0 = rt.kernels.find((k) => k.name === kname);
      const bars = profs
        .map((p) => {
          const k = p.runtime?.kernels?.find((x) => x.name === kname);
          if (!k) return "";
          return `<div class="bar-track ${kCompact ? "compact" : ""}" title="${esc(profSpec(p.id).name)}: ${k.rate.toFixed(1)} ${esc(k.unit)} (${k.ms.toFixed(0)} ms)"><div class="bar-fill" style="width:${((k.rate / maxKernelRate) * 100).toFixed(1)}%;background:${profSpec(p.id).color}"></div></div>`;
        })
        .join("");
      rows.push(`
        <div class="bar-row">
          <div class="row-name">${esc(kname)}</div>
          <div class="overlay-stack">${bars}</div>
          <div class="row-val">${k0.rate.toFixed(1)} ${esc(k0.unit)}<small>${k0.ms.toFixed(0)} ms · ${k0.bin_kib} KiB</small></div>
        </div>`);
    }

    $("kernelRows").innerHTML = rows.join("");
  }

  function renderSeriesSvg(points, seriesList, unit, logScale) {
    const w = 520;
    const h = 175;
    const pL = 52;
    const pR = 24;
    const pT = 16;
    const pB = 28;
    const pw = w - pL - pR;
    const ph = h - pT - pB;

    const allVals = seriesList.flatMap((s) => points.map(s.fn).filter((v) => v != null));
    const maxRaw = Math.max(...allVals, 1) * 1.15;
    const mapY = (v) => {
      if (logScale) {
        const frac = Math.log(v + 1) / Math.log(maxRaw + 1);
        return pT + ph - frac * ph;
      }
      return pT + ph - (v / maxRaw) * ph;
    };

    const ticks = logScale ? [0, 1, 5, Math.ceil(maxRaw)] : [0, maxRaw * 0.5, maxRaw];
    const grid = ticks
      .map((val) => {
        const y = mapY(val);
        const lbl = val >= 20 ? val.toFixed(0) : val.toFixed(1);
        return `
          <line x1="${pL}" y1="${y.toFixed(1)}" x2="${w - pR}" y2="${y.toFixed(1)}" stroke="rgba(46,42,36,0.12)" stroke-dasharray="3 3"/>
          <text x="${pL - 7}" y="${(y + 3.5).toFixed(1)}" text-anchor="end" font-family="ui-monospace, monospace" font-size="10" fill="#8a7f70">${lbl}${esc(unit)}</text>`;
      })
      .join("");

    const uniqueRevs = [];
    for (const pt of points) {
      if (!uniqueRevs.some((r) => r.revision === pt.revision && r.date === pt.date)) {
        uniqueRevs.push(pt);
      }
    }
    const xPos = (pt) => {
      const idx = uniqueRevs.findIndex((r) => r.revision === pt.revision && r.date === pt.date);
      return uniqueRevs.length === 1 ? pL + pw / 2 : pL + (idx / (uniqueRevs.length - 1)) * pw;
    };

    const xLabels = uniqueRevs
      .map(
        (pt) =>
          `<text x="${xPos(pt).toFixed(1)}" y="${h - 8}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="#8a7f70">${esc(pt.revision.slice(0, 7))} (${esc(pt.date.slice(5))})</text>`
      )
      .join("");

    const drawn = seriesList
      .map((s, sIdx) => {
        const pts = (s.points || points)
          .map((pt) => {
            const v = s.fn(pt);
            if (v == null) return null;
            const baseX = xPos(pt);
            const x = uniqueRevs.length === 1 ? baseX + (sIdx - (seriesList.length - 1) / 2) * 38 : baseX;
            const y = mapY(v);
            return { x, y, v, pt };
          })
          .filter(Boolean);
        if (!pts.length) return "";
        const d = pts.map((c, i) => `${i === 0 ? "M" : "L"}${c.x.toFixed(1)},${c.y.toFixed(1)}`).join(" ");
        const dots = pts
          .map(
            (c) => `
            <circle cx="${c.x.toFixed(1)}" cy="${c.y.toFixed(1)}" r="4.2" fill="${s.color}" stroke="#f8f4ea" stroke-width="1.5">
              <title>${esc(s.label)} · ${esc(c.pt.date)} (${esc(c.pt.revision)}): ${c.v.toFixed(1)}${esc(unit)}</title>
            </circle>
            <text x="${c.x.toFixed(1)}" y="${(c.y - 8).toFixed(1)}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" font-weight="600" fill="${s.color}">${c.v.toFixed(c.v >= 50 ? 0 : 1)}${esc(unit)}</text>`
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
    const hist = host.history || [];
    if (!hist.length) {
      $("compileHistChart").innerHTML = "";
      $("runtimeHistChart").innerHTML = "";
      return;
    }

    const activeIds = activeProfileList(host).map((p) => p.id);
    const cOpt = COMPILE_HIST_OPTS.find((o) => o.key === state.compileHistKey) || COMPILE_HIST_OPTS[0];

    if (cOpt.key === "all_workloads") {
      const primPts = hist.filter((pt) => pt.profile === state.selectedProfile);
      const series = COMPILE_HIST_OPTS.filter((o) => o.key !== "build_wall_s" && o.key !== "all_workloads").map((o) => ({
        label: o.label,
        color: o.color,
        points: primPts,
        fn: (pt) => (pt[o.key] != null ? pt[o.key] * o.scale : null),
      }));
      $("compileHistChart").innerHTML = renderSeriesSvg(primPts, series, "s", true);
    } else {
      const series = activeIds.map((pid) => ({
        label: `${profSpec(pid).name} · ${cOpt.label}`,
        color: profSpec(pid).color,
        points: hist.filter((pt) => pt.profile === pid),
        fn: (pt) => (pt[cOpt.key] != null ? pt[cOpt.key] * cOpt.scale : null),
      }));
      $("compileHistChart").innerHTML = renderSeriesSvg(hist, series, cOpt.unit, false);
    }

    const rOpt = RUNTIME_HIST_OPTS.find((o) => o.key === state.runtimeHistKey) || RUNTIME_HIST_OPTS[0];
    const rtSeries = activeIds.map((pid) => ({
      label: `${profSpec(pid).name}`,
      color: profSpec(pid).color,
      points: hist.filter((pt) => pt.profile === pid),
      fn: (pt) => pt[rOpt.key],
    }));
    if (rOpt.key === "lexer_mibs" && state.compareOverlays.has("rust-psi00-ref")) {
      rtSeries.push({
        label: "Rust Psi 00",
        color: "#6b7c8a",
        points: hist.filter((pt) => pt.rust_lexer_mibs != null),
        fn: (pt) => pt.rust_lexer_mibs,
      });
    }
    $("runtimeHistChart").innerHTML = renderSeriesSvg(hist, rtSeries, rOpt.unit, false);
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
          <td>${esc(profSpec(r.profile).name)}</td>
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
