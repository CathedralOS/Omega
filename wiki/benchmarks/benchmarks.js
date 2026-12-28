(() => {
  const PROFILES = [
    { id: "omega-in-rust", name: "Ω in Rust", color: "#4a6b43", priority: "Baseline" },
    { id: "omega-in-omega-rust", name: "Ω in [Ω in Rust]", color: "#587082", priority: "Compile" },
    { id: "omega-in-omega-epsilon", name: "Ω in [Ω in Epsilon]", color: "#7d647c", priority: "Compile" },
    { id: "omega-in-omega-omega-rust", name: "Ω in [Ω in [Ω in Rust]]", color: "#a65d53", priority: "Secondary" },
    { id: "omega-in-omega-omega-epsilon", name: "Ω in [Ω in [Ω in Epsilon]]", color: "#8f6b29", priority: "Target", target: true },
  ];

  const CROSS_HOST_COLORS = ["#587082", "#8f6b29", "#a65d53", "#7d647c", "#4f7b7a", "#b86b52", "#676f8a", "#8a9a5b"];

  // Every Psi stage (00..07) in calm mineral/earthy tones matching wiki/status.
  const PSI_STAGES = [
    { key: "psi00_lex", label: "00 lex", color: "#9e9584" },
    { key: "psi01_parse", label: "01 parse", color: "#7f939e" },
    { key: "psi02_resolve", label: "02 resolve", color: "#587082" },
    { key: "psi03_type", label: "03 type", color: "#7d647c" },
    { key: "psi04_prepare", label: "04 prepare", color: "#b59156" },
    { key: "psi05_lower", label: "05 lower", color: "#c2845b" },
    { key: "psi06_check", label: "06 check", color: "#b04d46" },
    { key: "psi07_publish", label: "07 publish", color: "#4a6b43" },
  ];

  // Every emitted Native lowering/emission stage (00..15).
  const NATIVE_STAGES = [
    { key: "nat00_admit", label: "00 admit", color: "#9e9584" },
    { key: "nat01_bind", label: "01 bind", color: "#587082" },
    { key: "nat02_lower", label: "02 lower", color: "#62825b" },
    { key: "nat04_legalize", label: "04 legalize", color: "#8a9a5b" },
    { key: "nat05_select", label: "05 select", color: "#b59156" },
    { key: "nat06_optimize", label: "06 optimize", color: "#c7a65e" },
    { key: "nat07_allocate", label: "07 allocate", color: "#c2845b" },
    { key: "nat08_regalloc", label: "08 regalloc", color: "#b86b52" },
    { key: "nat09_prepare", label: "09 prepare", color: "#b04d46" },
    { key: "nat11_encode", label: "11 encode", color: "#8f5a6d" },
    { key: "nat12_layout", label: "12 layout", color: "#7d647c" },
    { key: "nat13_place", label: "13 place", color: "#676f8a" },
    { key: "nat14_objects", label: "14 objects", color: "#4f7b7a" },
    { key: "nat15_link", label: "15 link", color: "#4a6b43" },
  ];

  // Non-overlapping Build & Dependencies / pre-Product phases outside Psi + Native.
  const BUILD_DEP_STAGES = [
    { key: "open_execute_build", label: "Build eval", color: "#8f6b29" },
    { key: "open_resolve_sources", label: "Dep Builds", color: "#a65d53" },
    { key: "open_dep_handoff", label: "Dep handoff", color: "#b86b52" },
    { key: "product_advisories", label: "Advisories", color: "#7d647c" },
    { key: "product_overhead", label: "Product setup", color: "#676f8a" },
    { key: "unaccounted_ms", label: "Process / unattributed", color: "#a89f91" },
  ];

  // Drill-down sub-stages (Psi 04 preparation + Build/Dependency/Handoff detail).
  const SUB_STAGES = [
    { key: "psi04_access_plans", label: "Psi 04: access plans", color: "#b59156" },
    { key: "psi04_discover", label: "Psi 04: discover values", color: "#c7a65e" },
    { key: "psi04_freeze", label: "Psi 04: freeze", color: "#8a9a5b" },
    { key: "psi04_share_callers", label: "Psi 04: share callers", color: "#62825b" },
    { key: "build_interpret", label: "Build: interpret", color: "#8f6b29" },
    { key: "build_admit", label: "Build: admit", color: "#b86b52" },
    { key: "build_psi", label: "Build: Psi 00..07", color: "#c2845b" },
    { key: "dep_psi", label: "Dep Builds: Psi 00..07", color: "#9e5c52" },
    { key: "dep_handoff_capture", label: "Dep handoff: capture", color: "#a65d53" },
    { key: "build_judgment", label: "Build: judgment", color: "#c2845b" },
    { key: "dep_build_judgment", label: "Dep Builds: judgment", color: "#9e5c52" },
    { key: "source_acquisition", label: "Source acquisition", color: "#7f939e" },
  ];

  // Known methodology / volume-shift markers for Psi 00..07 Stage Deep Dive history.
  const PSI_HISTORY_ANNOTATIONS = [
    {
      revPrefix: "8af32a8",
      label: "#10311 +dep Psi",
      note: "#10311 began counting Build & Dependency Psi 00..07 inside Psi buckets (+18k–20k stdlib insns, inflating blended insns/s).",
    },
    {
      revPrefix: "8cc2caa",
      tooltipOnly: true,
      note: "Includes Build & Dependency stdlib Psi volume from #10311 (pruned in #10383 at adc9ff2).",
    },
    {
      revPrefix: "adc9ff2",
      label: "#10383 −stdlib",
      note: "#10383 pruned unreachable stdlib before Psi 05–07 (−17,829 insns) and added bundled build store reuse.",
    },
  ];

  const ALL_STAGES = [
    ...BUILD_DEP_STAGES.map((s) => ({ ...s, group: "Build & Dependencies", fullLabel: `Build & Deps: ${s.label}` })),
    ...PSI_STAGES.map((s) => ({ ...s, group: "Psi", fullLabel: `Psi ${s.label}` })),
    ...NATIVE_STAGES.map((s) => ({ ...s, group: "Native Lowering", fullLabel: `Native ${s.label}` })),
    ...SUB_STAGES.map((s) => ({ ...s, group: "Sub-Stage", fullLabel: s.label })),
  ];

  const CORE_WORKLOADS = new Set([
    "floor",
    "filesystem",
    "compiler_snapshot",
    "numerical",
    "proof_heavy",
    "generics_heavy",
    "codegen_heavy",
  ]);

  const WORKLOAD_COLORS = {
    filesystem: "#b04d46",
    codegen_heavy: "#8f5a6d",
    numerical: "#c2845b",
    proof_heavy: "#7d647c",
    generics_heavy: "#b59156",
    compiler_snapshot: "#587082",
    floor: "#4a6b43",
    scale_files_1x: "#7f939e",
    scale_files_4x: "#4f7b7a",
    scale_files_16x: "#3b5e63",
    scale_joins_1x: "#c7a65e",
    scale_joins_4x: "#b86b52",
    scale_joins_16x: "#8f423c",
  };

  const SERIES_PALETTE = [
    "#4a6b43", "#587082", "#b04d46", "#8f6b29", "#7d647c", "#c2845b",
    "#4f7b7a", "#8f5a6d", "#62825b", "#b59156", "#676f8a", "#a65d53",
  ];

  const RUNTIME_ITEMS = [
    { key: "omega_lexer", label: "omega_lexer", unit: "MiB/s", color: "#4a6b43", legacyKey: "lexer_mibs" },
    { key: "call_heavy", label: "call_heavy", unit: "M/s", color: "#8f6b29", legacyKey: "call_heavy_ms" },
    { key: "simd", label: "simd", unit: "M/s", color: "#587082", legacyKey: "simd_ms" },
    { key: "aggregate_memory", label: "aggregate_memory", unit: "M/s", color: "#7d647c", legacyKey: "aggregate_memory_ms" },
    { key: "numerical", label: "numerical", unit: "M/s", color: "#a65d53", legacyKey: "numerical_rt_ms" },
  ];

  const state = {
    targets: [],
    machines: {},
    selectedTarget: null,
    selectedMachine: null,
    selectedProfile: "omega-in-rust",
    compareOverlays: new Set(), // profile ids on current host
    compareHosts: new Set(),    // "target/machine" keys on other hosts
    pipeGroup: "core",          // "core" | "scale" | "all"
    overheadMode: "log",
    psiMode: "log",
    nativeMode: "log",
    enabledOverhead: new Set(BUILD_DEP_STAGES.map((s) => s.key)),
    enabledPsi: new Set(PSI_STAGES.map((s) => s.key)),
    enabledNative: new Set(NATIVE_STAGES.map((s) => s.key)),
    rtNorm: "raw",              // "raw" | "rust"
    diveStage: "psi06_check",
    diveMetric: "rate",         // "rate" | "ms" | "vol"
    diveScale: "linear",        // "linear" | "log"
    diveView: "history",        // "history" | "snapshot"
    diveViewUserSet: false,
    enabledDiveWorkloads: new Set(CORE_WORKLOADS),
    binScale: "linear",
    binView: "history",         // "history" | "snapshot"
    binViewUserSet: false,
    enabledBins: null,          // Set<string> initialized per host
    appPrefs: {},               // { [appId]: { view, scale, metric, kernels: Set<string> } }
    chistMetric: "wall",        // "wall" | "rss" | "build"
    chistScale: "log",
    enabledCompileHist: new Set(CORE_WORKLOADS),
    rhistScale: "linear",
    enabledRuntimeHist: new Set(["omega_lexer"]),
  };

  // Drag-toggle state shared across all filter popovers
  let dragToggle = null; // { group, gridId, lastKey, lastCol, lastRow, rowsPerCol }
  let suppressOutsideClose = false;
  const filterMeta = {}; // group -> { items, set, gridId, summaryId, labelPrefix, onChange }

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const mKey = (t, m) => `${t}/${m}`;
  const profSpec = (id) => PROFILES.find((p) => p.id === id) || { id, name: id, color: "#4a6b43" };
  const colorForWorkload = (name, idx = 0) => WORKLOAD_COLORS[name] || SERIES_PALETTE[idx % SERIES_PALETTE.length];
  const isScaleWorkload = (name) => name.startsWith("scale_");

  const fmtMs = (ms) => {
    if (ms == null) return "—";
    if (ms >= 1000) return `${(ms / 1000).toFixed(2)} s`;
    if (ms >= 100) return `${ms.toFixed(0)} ms`;
    return `${ms.toFixed(1)} ms`;
  };
  const fmtSec = (s) => (s == null ? "—" : s >= 60 ? `${Math.floor(s / 60)}m ${Math.round(s % 60)}s` : `${s.toFixed(1)} s`);
  const fmtRss = (mib) => (mib == null ? "—" : mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(0)} MiB`);
  const fmtKib = (kib) => (kib == null ? "—" : kib >= 1024 ? `${(kib / 1024).toFixed(2)} MiB` : `${kib.toFixed(1)} KiB`);
  const fmtKibPair = (a, b) => {
    if (a == null || b == null) return null;
    if (Math.max(a, b) >= 1024) {
      return [`${(a / 1024).toFixed(2)} MiB`, `${(b / 1024).toFixed(2)} MiB`];
    }
    return [`${a.toFixed(1)} KiB`, `${b.toFixed(1)} KiB`];
  };
  const isByteKind = (k) => k === "bytes" || k === "psi_bytes" || k === "emitted_bytes";
  const fmtCount = (n, kind) => {
    if (n == null) return "—";
    if (isByteKind(kind)) {
      if (n >= 1024 * 1024) return `${(n / (1024 * 1024)).toFixed(2)} MiB`;
      if (n >= 1024) return `${(n / 1024).toFixed(1)} KiB`;
      return `${n} B`;
    }
    if (n >= 1e6) return `${(n / 1e6).toFixed(2)}M`;
    if (n >= 1e3) return `${(n / 1e3).toFixed(1)}k`;
    return String(n);
  };
  const fmtNumCompact = (v) => {
    if (v == null) return "—";
    const av = Math.abs(v);
    if (av >= 1000) return v.toFixed(0);
    if (av >= 100) return v.toFixed(0);
    if (av >= 10) return v.toFixed(1);
    return v.toFixed(2);
  };

  function rateUnitSpec(maxRate, kind) {
    const kLabel = (kind || "units")
      .replace("syntax_nodes", "nodes")
      .replace("typed_nodes", "nodes")
      .replace("prepared_bodies", "bodies")
      .replace("lowered_instructions", "insns")
      .replace("checked_instructions", "insns")
      .replace("machine_instructions", "insns")
      .replace("abstract_ops", "ops")
      .replace("target_ops", "ops")
      .replace("psi_ops", "ops")
      .replace("tokens", "tok")
      .replace("symbols", "syms");
    if (isByteKind(kind)) {
      if (maxRate >= 1024 * 1024) return { div: 1024 * 1024, unit: "MiB/s" };
      if (maxRate >= 1024) return { div: 1024, unit: "KiB/s" };
      return { div: 1, unit: "B/s" };
    }
    if (maxRate >= 1e6) return { div: 1e6, unit: `M ${kLabel}/s` };
    if (maxRate >= 1e3) return { div: 1e3, unit: `k ${kLabel}/s` };
    return { div: 1, unit: `${kLabel}/s` };
  }

  function volUnitSpec(maxVol, kind) {
    if (isByteKind(kind)) {
      if (maxVol >= 1024 * 1024) return { div: 1024 * 1024, unit: "MiB" };
      if (maxVol >= 1024) return { div: 1024, unit: "KiB" };
      return { div: 1, unit: "B" };
    }
    if (maxVol >= 1e6) return { div: 1e6, unit: "M" };
    if (maxVol >= 1e3) return { div: 1e3, unit: "k" };
    return { div: 1, unit: "" };
  }

  function currentHost() {
    return state.selectedMachine ? state.machines[mKey(state.selectedTarget, state.selectedMachine)] : null;
  }

  function currentTargetObj() {
    return state.targets.find((t) => t.id === state.selectedTarget);
  }

  function hostShortLabel(targetId, machineId) {
    const tObj = state.targets.find((t) => t.id === targetId);
    const mObj = tObj?.machines?.find((m) => m.id === machineId);
    const shortCpu = mObj?.label ? mObj.label.split("(")[0].split("·")[0].trim() : machineId;
    return `${targetId} (${shortCpu})`;
  }

  // Deterministic color map for cross-host comparisons, independent of toggle order.
  function crossHostColorMap(curKey) {
    const map = new Map();
    let idx = 0;
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        const hk = mKey(t.id, m.id);
        if (hk === curKey || !state.machines[hk]) continue;
        map.set(hk, CROSS_HOST_COLORS[idx % CROSS_HOST_COLORS.length]);
        idx += 1;
      }
    }
    return map;
  }

  function overlayTitleSummary(overlays) {
    if (!overlays.length) return "";
    if (overlays.length === 1) return overlays[0].label;
    const primary = overlays[0];
    const allCross = overlays.slice(1).every((o) => o.isCrossHost);
    const baseName = profSpec(primary.id).name;
    return allCross ? `${baseName} · ${overlays.length} hosts` : `${baseName} · ${overlays.length} overlays`;
  }

  function renderOverlayLegend(el, overlays, opts = {}) {
    if (!el) return;
    const showSingle = Boolean(opts.includeRustRef);
    if (overlays.length <= 1 && !showSingle) {
      el.hidden = true;
      el.innerHTML = "";
      return;
    }
    const chips = overlays.map(
      (o) =>
        `<span class="legend-chip interactive" data-okey="${esc(o.key)}" title="Hover to highlight ${esc(o.label)}"><span class="swatch" style="background:${o.color}"></span>${esc(o.label)}</span>`
    );
    if (opts.includeRustRef) {
      chips.push(
        `<span class="legend-chip interactive" data-okey="ref:rust" title="Hover to highlight Rust Psi 00 reference"><span class="swatch rust-ref"></span>${esc(opts.rustRefLabel || "Rust Psi 00 (ref)")}</span>`
      );
    }
    el.hidden = false;
    el.innerHTML = chips.join("");
  }

  function setPanelOverlayHighlight(panel, okey) {
    if (!panel) return;
    panel.querySelectorAll(".bar-track[data-okey], .stacked-track[data-okey]").forEach((el) => {
      el.classList.toggle("dimmed", Boolean(okey) && el.dataset.okey !== okey);
    });
    panel.querySelectorAll(".overlay-legend .legend-chip[data-okey]").forEach((el) => {
      el.classList.toggle("active-hover", Boolean(okey) && el.dataset.okey === okey);
    });
  }

  // Unified overlay entries: active profile + same-host compare profiles + cross-host targets.
  function activeOverlayEntries(host) {
    const list = [];
    if (!host) return list;
    const curKey = mKey(state.selectedTarget, state.selectedMachine);
    const hostColors = crossHostColorMap(curKey);
    const primary = host.profiles.find((p) => p.id === state.selectedProfile) || host.profiles[0];
    const hasCross = state.compareHosts.size > 0;
    if (primary) {
      list.push({
        key: `prof:${primary.id}`,
        id: primary.id,
        hostKey: curKey,
        label: hasCross
          ? hostShortLabel(state.selectedTarget, state.selectedMachine)
          : profSpec(primary.id).name,
        color: profSpec(primary.id).color,
        prof: primary,
        host,
        isCrossHost: false,
      });
    }
    for (const p of host.profiles) {
      if (p.id !== primary?.id && state.compareOverlays.has(p.id)) {
        list.push({
          key: `prof:${p.id}`,
          id: p.id,
          hostKey: curKey,
          label: profSpec(p.id).name,
          color: profSpec(p.id).color,
          prof: p,
          host,
          isCrossHost: false,
        });
      }
    }
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        const hk = mKey(t.id, m.id);
        if (hk === curKey || !state.compareHosts.has(hk)) continue;
        const otherHost = state.machines[hk];
        if (!otherHost) continue;
        const otherProf = otherHost.profiles.find((p) => p.id === state.selectedProfile) || otherHost.profiles[0];
        if (!otherProf) continue;
        list.push({
          key: `host:${hk}`,
          id: otherProf.id,
          hostKey: hk,
          label: hostShortLabel(t.id, m.id),
          color: hostColors.get(hk) || CROSS_HOST_COLORS[0],
          prof: otherProf,
          host: otherHost,
          isCrossHost: true,
        });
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
        if (m.nativeFile) {
          jobs.push(fetch(`data/${m.nativeFile}`)
            .then((response) => response.ok ? response.json() : null)
            .then((comparison) => { m.nativeComparison = comparison; })
            .catch(() => {}));
        }
        if (m.stage1File) {
          jobs.push(fetch(`data/${m.stage1File}`)
            .then((response) => response.ok ? response.json() : null)
            .then((comparison) => { m.stage1Comparison = comparison; })
            .catch(() => {}));
        }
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

    initStageDiveSelect();
    buildFilterDropdown("overhead", BUILD_DEP_STAGES, state.enabledOverhead, "overheadStageGrid", "overheadStageSummary", "Stages", 8, () => {
      const h = currentHost();
      if (h) renderFusedPipeline(activeOverlayEntries(h));
    });
    buildFilterDropdown("psi", PSI_STAGES, state.enabledPsi, "psiStageGrid", "psiStageSummary", "Stages", 8, () => {
      const h = currentHost();
      if (h) renderFusedPipeline(activeOverlayEntries(h));
    });
    buildFilterDropdown("native", NATIVE_STAGES, state.enabledNative, "nativeStageGrid", "nativeStageSummary", "Stages", 8, () => {
      const h = currentHost();
      if (h) renderFusedPipeline(activeOverlayEntries(h));
    });
    buildFilterDropdown(
      "rhist",
      RUNTIME_ITEMS.map((r) => ({ key: r.key, label: r.label, color: r.color })),
      state.enabledRuntimeHist,
      "runtimeHistGrid",
      "runtimeHistSummary",
      "Kernels",
      8,
      () => renderRuntimeHistory(currentHost())
    );

    wireControls();
    renderHostTabs();
    renderMachineSelect();
    renderDashboard();
  }

  function initStageDiveSelect() {
    const ovOpts = BUILD_DEP_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>Build &amp; Deps: ${esc(s.label)}</option>`
    ).join("");
    const psiOpts = PSI_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>Psi ${esc(s.label)}</option>`
    ).join("");
    const natOpts = NATIVE_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>Native ${esc(s.label)}</option>`
    ).join("");
    const subOpts = SUB_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>${esc(s.label)}</option>`
    ).join("");
    $("stageDiveSelect").innerHTML = `<optgroup label="Build &amp; Dependencies">${ovOpts}</optgroup><optgroup label="Psi Pipeline">${psiOpts}</optgroup><optgroup label="Native Lowering">${natOpts}</optgroup><optgroup label="Sub-Stages (Psi 04 / Build / Handoff)">${subOpts}</optgroup>`;
  }

  // Reusable click-and-drag checkbox grid popover (used for stages, workloads, binaries, kernels).
  function buildFilterDropdown(group, items, enabledSet, gridId, summaryId, labelPrefix, rowsPerCol, onChange) {
    filterMeta[group] = { items, set: enabledSet, gridId, summaryId, labelPrefix, rowsPerCol, onChange };
    const container = $(gridId);
    if (!container) return;

    container.innerHTML = items
      .map((it, idx) => {
        const col = rowsPerCol > 0 ? Math.floor(idx / rowsPerCol) : idx % 2;
        const row = rowsPerCol > 0 ? idx % rowsPerCol : Math.floor(idx / 2);
        const on = enabledSet.has(it.key);
        return `
          <div class="stage-opt ${on ? "" : "off"}" data-group="${esc(group)}" data-key="${esc(it.key)}" data-idx="${idx}" data-col="${col}" data-row="${row}" role="checkbox" aria-checked="${on ? "true" : "false"}" tabindex="0">
            <span class="stage-check" aria-hidden="true">✓</span>
            <span class="swatch" style="background:${it.color}"></span>
            <span class="row-name" style="font-size:11px;font-weight:400" title="${esc(it.label)}">${esc(it.label)}</span>
          </div>`;
      })
      .join("");

    container.querySelectorAll(".stage-opt").forEach((el) => {
      el.addEventListener("pointerdown", (e) => {
        if (e.button !== 0) return;
        e.preventDefault();
        const key = el.dataset.key;
        dragToggle = {
          group,
          gridId,
          lastKey: key,
          lastCol: Number(el.dataset.col),
          lastRow: Number(el.dataset.row),
          rowsPerCol,
        };
        document.body.classList.add("stage-dragging");
        toggleFilterSilent(group, key);
        flushFilterChange(group);
      });

      el.addEventListener("keydown", (e) => {
        if (e.key === " " || e.key === "Enter") {
          e.preventDefault();
          toggleFilterSilent(group, el.dataset.key);
          flushFilterChange(group);
        }
      });
    });

    syncFilterDropdownUI(group);
  }

  function toggleFilterSilent(group, key) {
    const meta = filterMeta[group];
    if (!meta) return;
    if (meta.set.has(key)) meta.set.delete(key);
    else meta.set.add(key);
  }

  function flushFilterChange(group) {
    syncFilterDropdownUI(group);
    const meta = filterMeta[group];
    if (meta?.onChange) meta.onChange();
  }

  function syncFilterDropdownUI(group) {
    const meta = filterMeta[group];
    if (!meta) return;
    const grid = $(meta.gridId);
    const summary = $(meta.summaryId);
    if (!grid || !summary) return;
    const validCount = meta.items.filter((it) => meta.set.has(it.key)).length;
    summary.textContent = `${meta.labelPrefix} (${validCount}/${meta.items.length})`;
    grid.querySelectorAll(".stage-opt").forEach((el) => {
      const on = meta.set.has(el.dataset.key);
      el.classList.toggle("off", !on);
      el.setAttribute("aria-checked", on ? "true" : "false");
    });
  }

  function handleFilterDragMove(e) {
    if (!dragToggle) return;
    if ((e.buttons & 1) === 0) {
      endFilterDrag();
      return;
    }
    const { group, gridId } = dragToggle;
    const grid = $(gridId);
    if (!grid) return;
    const gridRect = grid.getBoundingClientRect();
    if (
      e.clientX < gridRect.left - 120 ||
      e.clientX > gridRect.right + 120 ||
      e.clientY < gridRect.top - 48 ||
      e.clientY > gridRect.bottom + 48
    ) {
      return;
    }

    const filterOptions = Array.from(grid.querySelectorAll(".stage-opt"));
    if (!filterOptions.length) return;

    const pointerX = Math.min(Math.max(e.clientX, gridRect.left), gridRect.right);
    const pointerY = Math.min(Math.max(e.clientY, gridRect.top), gridRect.bottom);
    let nearestOption = null;
    let nearestDistanceSquared = Infinity;
    for (const optionElement of filterOptions) {
      const optionBounds = optionElement.getBoundingClientRect();
      const horizontalDistance = pointerX < optionBounds.left ? optionBounds.left - pointerX : pointerX > optionBounds.right ? pointerX - optionBounds.right : 0;
      const verticalDistance = pointerY < optionBounds.top ? optionBounds.top - pointerY : pointerY > optionBounds.bottom ? pointerY - optionBounds.bottom : 0;
      const distanceSquared = horizontalDistance * horizontalDistance + verticalDistance * verticalDistance;
      if (distanceSquared < nearestDistanceSquared) {
        nearestDistanceSquared = distanceSquared;
        nearestOption = optionElement;
      }
    }
    if (!nearestOption) return;

    const currentKey = nearestOption.dataset.key;
    if (currentKey === dragToggle.lastKey) return;

    const currentColumn = Number(nearestOption.dataset.col);
    const currentRow = Number(nearestOption.dataset.row);
    const meta = filterMeta[group];
    if (dragToggle.rowsPerCol > 0 && currentColumn === dragToggle.lastCol && Math.abs(currentRow - dragToggle.lastRow) > 1) {
      const step = currentRow > dragToggle.lastRow ? 1 : -1;
      for (let rowIndex = dragToggle.lastRow + step; rowIndex !== currentRow + step; rowIndex += step) {
        const optionIndex = currentColumn * dragToggle.rowsPerCol + rowIndex;
        if (optionIndex >= 0 && optionIndex < meta.items.length) {
          toggleFilterSilent(group, meta.items[optionIndex].key);
        }
      }
    } else {
      toggleFilterSilent(group, currentKey);
    }

    dragToggle.lastKey = currentKey;
    dragToggle.lastCol = currentColumn;
    dragToggle.lastRow = currentRow;
    flushFilterChange(group);
  }

  function endFilterDrag() {
    if (!dragToggle) return;
    dragToggle = null;
    document.body.classList.remove("stage-dragging");
    suppressOutsideClose = true;
    setTimeout(() => { suppressOutsideClose = false; }, 0);
  }

  function pickDefaultMachine(preferredId) {
    const list = currentTargetObj()?.machines || [];
    state.selectedMachine = preferredId && list.some((m) => m.id === preferredId) ? preferredId : list[0]?.id || null;
  }

  function updateHash() {
    const hash = state.selectedMachine ? `#${state.selectedTarget}/${state.selectedMachine}` : `#${state.selectedTarget}`;
    history.replaceState(null, "", hash);
  }

  function syncModeButtons(attr, val) {
    document.querySelectorAll(`.mode-btn[${attr}]`).forEach((b) => {
      b.classList.toggle("active", b.getAttribute(attr) === val);
    });
  }

  function wireControls() {
    window.addEventListener("pointermove", handleFilterDragMove);
    window.addEventListener("pointerup", endFilterDrag);
    window.addEventListener("pointercancel", endFilterDrag);
    window.addEventListener("blur", endFilterDrag);

    $("machineSelect").addEventListener("change", (e) => {
      state.selectedMachine = e.target.value;
      state.diveViewUserSet = false;
      state.binViewUserSet = false;
      state.enabledBins = null;
      state.appPrefs = {};
      updateHash();
      renderDashboard();
    });

    document.querySelectorAll(".mode-btn[data-pipe-group]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.pipeGroup = btn.dataset.pipeGroup;
        syncModeButtons("data-pipe-group", state.pipeGroup);
        const h = currentHost();
        if (h) renderFusedPipeline(activeOverlayEntries(h));
      });
    });

    document.querySelectorAll(".mode-btn[data-panel]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const panel = btn.dataset.panel;
        const mode = btn.dataset.mode;
        if (panel === "overhead") state.overheadMode = mode;
        else if (panel === "psi") state.psiMode = mode;
        else state.nativeMode = mode;
        document.querySelectorAll(`.mode-btn[data-panel="${panel}"]`).forEach((b) => {
          b.classList.toggle("active", b.dataset.mode === mode);
        });
        const h = currentHost();
        if (h) renderFusedPipeline(activeOverlayEntries(h));
      });
    });

    document.querySelectorAll(".mode-btn[data-rt-norm]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.rtNorm = btn.dataset.rtNorm;
        syncModeButtons("data-rt-norm", state.rtNorm);
        const h = currentHost();
        if (h) renderRuntime(activeOverlayEntries(h));
      });
    });

    $("isaParityStrip").addEventListener("click", (e) => {
      const chip = e.target.closest(".parity-chip[data-hid]");
      if (!chip) return;
      const hk = chip.dataset.hid;
      if (hk === mKey(state.selectedTarget, state.selectedMachine)) return;
      if (state.compareHosts.has(hk)) state.compareHosts.delete(hk);
      else state.compareHosts.add(hk);
      renderDashboard();
    });

    // Hovering a legend chip or active parity chip highlights that machine's bars in the same panel.
    $("dashBody").addEventListener("mouseover", (e) => {
      const trigger = e.target.closest(".overlay-legend .legend-chip[data-okey], .parity-chip.active[data-okey]");
      if (!trigger) return;
      const panel = trigger.closest(".panel");
      setPanelOverlayHighlight(panel, trigger.dataset.okey);
    });
    $("dashBody").addEventListener("mouseout", (e) => {
      const trigger = e.target.closest(".overlay-legend .legend-chip[data-okey], .parity-chip.active[data-okey]");
      if (!trigger) return;
      if (e.relatedTarget && trigger.contains(e.relatedTarget)) return;
      const panel = trigger.closest(".panel");
      setPanelOverlayHighlight(panel, null);
    });

    document.querySelectorAll(".mode-btn[data-dive-metric]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.diveMetric = btn.dataset.diveMetric;
        syncModeButtons("data-dive-metric", state.diveMetric);
        const h = currentHost();
        if (h) renderStageDive(h, activeOverlayEntries(h));
      });
    });

    document.querySelectorAll(".mode-btn[data-dive-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.diveScale = btn.dataset.diveScale;
        syncModeButtons("data-dive-scale", state.diveScale);
        const h = currentHost();
        if (h) renderStageDive(h, activeOverlayEntries(h));
      });
    });

    document.querySelectorAll(".mode-btn[data-dive-view]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.diveView = btn.dataset.diveView;
        state.diveViewUserSet = true;
        syncModeButtons("data-dive-view", state.diveView);
        const h = currentHost();
        if (h) renderStageDive(h, activeOverlayEntries(h));
      });
    });

    $("stageDiveSelect").addEventListener("change", (e) => {
      state.diveStage = e.target.value;
      const h = currentHost();
      if (h) renderStageDive(h, activeOverlayEntries(h));
    });

    // Clicking any stage segment in Pipeline Phases or a scaling alert chip jumps Stage Deep Dive to that stage.
    const jumpStage = (stageKey) => {
      if (!stageKey) return;
      state.diveStage = stageKey;
      $("stageDiveSelect").value = stageKey;
      const h = currentHost();
      if (h) renderStageDive(h, activeOverlayEntries(h));
      $("stageDivePanel").scrollIntoView({ behavior: "smooth", block: "nearest" });
    };
    $("fusedPipelineRows").addEventListener("click", (e) => {
      const seg = e.target.closest(".seg[data-stage]");
      if (seg) jumpStage(seg.dataset.stage);
    });
    $("scalingStrip").addEventListener("click", (e) => {
      const chip = e.target.closest(".scale-chip[data-stage]");
      if (chip) jumpStage(chip.dataset.stage);
    });

    document.querySelectorAll(".mode-btn[data-bin-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.binScale = btn.dataset.binScale;
        syncModeButtons("data-bin-scale", state.binScale);
        const h = currentHost();
        if (h) renderBinarySizes(h, activeOverlayEntries(h));
      });
    });
    document.querySelectorAll(".mode-btn[data-bin-view]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.binView = btn.dataset.binView;
        state.binViewUserSet = true;
        syncModeButtons("data-bin-view", state.binView);
        const h = currentHost();
        if (h) renderBinarySizes(h, activeOverlayEntries(h));
      });
    });

    const appGrid = $("appGrid");
    appGrid.addEventListener("click", (e) => {
      const viewBtn = e.target.closest(".mode-btn[data-card-view]");
      if (viewBtn) {
        const pref = ensureAppPrefById(viewBtn.dataset.appId);
        pref.view = viewBtn.dataset.cardView;
        const h = currentHost();
        if (h) renderApps(h, activeOverlayEntries(h));
        return;
      }
      const scaleBtn = e.target.closest(".mode-btn[data-card-scale]");
      if (scaleBtn) {
        const pref = ensureAppPrefById(scaleBtn.dataset.appId);
        pref.scale = scaleBtn.dataset.cardScale;
        const h = currentHost();
        if (h) renderApps(h, activeOverlayEntries(h));
        return;
      }
      const metricBtn = e.target.closest(".mode-btn[data-card-metric]");
      if (metricBtn) {
        const pref = ensureAppPrefById(metricBtn.dataset.appId);
        pref.metric = metricBtn.dataset.cardMetric;
        const h = currentHost();
        if (h) renderApps(h, activeOverlayEntries(h));
        return;
      }
      const presetBtn = e.target.closest(".text-btn[data-card-preset]");
      if (presetBtn) {
        const appId = presetBtn.dataset.appId;
        const h = currentHost();
        const overlays = h ? activeOverlayEntries(h) : [];
        const app = overlays[0]?.prof?.apps?.find((a) => a.id === appId);
        if (!app) return;
        const pref = getAppPref(app);
        pref.kernels.clear();
        if (presetBtn.dataset.cardPreset === "all") {
          (app.workloads || []).forEach((w) => pref.kernels.add(w.name));
        }
        renderApps(h, overlays);
      }
    });
    appGrid.addEventListener("change", (e) => {
      const cb = e.target.closest("input[type='checkbox'][data-card-kernel]");
      if (!cb) return;
      const appId = cb.dataset.appId;
      const kname = cb.dataset.cardKernel;
      const h = currentHost();
      const overlays = h ? activeOverlayEntries(h) : [];
      const app = overlays[0]?.prof?.apps?.find((a) => a.id === appId);
      if (!app) return;
      const pref = getAppPref(app);
      if (cb.checked) pref.kernels.add(kname);
      else pref.kernels.delete(kname);
      renderApps(h, overlays);
    });

    document.querySelectorAll(".mode-btn[data-chist-metric]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.chistMetric = btn.dataset.chistMetric;
        syncModeButtons("data-chist-metric", state.chistMetric);
        $("compileHistMenu").hidden = state.chistMetric === "build";
        renderCompileHistory(currentHost());
      });
    });
    document.querySelectorAll(".mode-btn[data-chist-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.chistScale = btn.dataset.chistScale;
        syncModeButtons("data-chist-scale", state.chistScale);
        renderCompileHistory(currentHost());
      });
    });
    document.querySelectorAll(".mode-btn[data-rhist-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.rhistScale = btn.dataset.rhistScale;
        syncModeButtons("data-rhist-scale", state.rhistScale);
        renderRuntimeHistory(currentHost());
      });
    });

    $("overheadAll").addEventListener("click", () => {
      state.enabledOverhead.clear();
      BUILD_DEP_STAGES.forEach((s) => state.enabledOverhead.add(s.key));
      flushFilterChange("overhead");
    });
    $("overheadNone").addEventListener("click", () => {
      state.enabledOverhead.clear();
      flushFilterChange("overhead");
    });
    $("psiAll").addEventListener("click", () => {
      state.enabledPsi.clear();
      PSI_STAGES.forEach((s) => state.enabledPsi.add(s.key));
      flushFilterChange("psi");
    });
    $("psiNone").addEventListener("click", () => {
      state.enabledPsi.clear();
      flushFilterChange("psi");
    });
    $("nativeAll").addEventListener("click", () => {
      state.enabledNative.clear();
      NATIVE_STAGES.forEach((s) => state.enabledNative.add(s.key));
      flushFilterChange("native");
    });
    $("nativeNone").addEventListener("click", () => {
      state.enabledNative.clear();
      flushFilterChange("native");
    });

    document.querySelectorAll("[data-filter-preset]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const [group, preset] = btn.dataset.filterPreset.split(":");
        const meta = filterMeta[group];
        if (!meta) return;
        meta.set.clear();
        if (preset === "all") {
          meta.items.forEach((it) => meta.set.add(it.key));
        } else if (preset === "core") {
          meta.items.forEach((it) => {
            const rawName = it.key.replace(/^cmp:/, "");
            if (CORE_WORKLOADS.has(rawName) || (group === "bin" && (it.cat === "app" || it.cat === "runtime"))) {
              meta.set.add(it.key);
            }
          });
        } else if (preset === "scale") {
          meta.items.forEach((it) => {
            if (isScaleWorkload(it.key)) meta.set.add(it.key);
          });
        } else if (preset === "app") {
          meta.items.forEach((it) => { if (it.cat === "app") meta.set.add(it.key); });
        } else if (preset === "runtime") {
          meta.items.forEach((it) => { if (it.cat === "runtime") meta.set.add(it.key); });
        } else if (preset === "lexer") {
          meta.set.add("omega_lexer");
        } else if (preset === "kernels") {
          ["call_heavy", "simd", "aggregate_memory", "numerical"].forEach((k) => meta.set.add(k));
        }
        flushFilterChange(group);
      });
    });

    // Close open dropdown popovers on outside click
    const POPOVER_IDS = [
      "compareMenu", "overheadStageMenu", "psiStageMenu", "nativeStageMenu",
      "diveWorkloadsMenu", "binFilterMenu",
      "compileHistMenu", "runtimeHistMenu",
    ];
    document.addEventListener("click", (e) => {
      if (suppressOutsideClose) return;
      for (const id of POPOVER_IDS) {
        const menu = $(id);
        if (menu && menu.open && !menu.contains(e.target)) menu.open = false;
      }
      document.querySelectorAll(".app-kernel-menu[open]").forEach((menu) => {
        if (!menu.contains(e.target)) menu.open = false;
      });
    });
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
        state.compareHosts.delete(mKey(state.selectedTarget, state.selectedMachine));
        state.diveViewUserSet = false;
        state.binViewUserSet = false;
        state.enabledBins = null;
        state.appPrefs = {};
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

    const curKey = mKey(state.selectedTarget, state.selectedMachine);
    const profItems = PROFILES.filter((p) => p.id !== state.selectedProfile).map((p) => ({
      id: p.id,
      label: p.name,
      color: p.color,
      live: host.profiles.some((hp) => hp.id === p.id),
    }));

    const otherHosts = [];
    const hostColors = crossHostColorMap(curKey);
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        const hk = mKey(t.id, m.id);
        if (hk === curKey || !state.machines[hk]) continue;
        otherHosts.push({
          hk,
          label: hostShortLabel(t.id, m.id),
          color: hostColors.get(hk) || CROSS_HOST_COLORS[0],
        });
      }
    }

    const activeProfCount = profItems.filter((i) => i.live && state.compareOverlays.has(i.id)).length;
    const activeHostCount = otherHosts.filter((h) => state.compareHosts.has(h.hk)).length;
    const totalActive = activeProfCount + activeHostCount;
    summary.textContent = totalActive > 0 ? `Compare (${totalActive})` : "Compare";

    let html = `<div class="cmp-group-head">Profiles on this host</div>`;
    html += profItems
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

    if (otherHosts.length) {
      html += `<div class="cmp-group-head">Other targets / hosts</div>`;
      html += otherHosts
        .map((oh) => {
          const checked = state.compareHosts.has(oh.hk);
          return `
            <label class="cmp-opt">
              <input type="checkbox" data-hid="${esc(oh.hk)}" ${checked ? "checked" : ""} />
              <span class="swatch" style="background:${oh.color}"></span>
              <span>${esc(oh.label)}</span>
            </label>`;
        })
        .join("");
    }

    box.innerHTML = html;
    box.querySelectorAll("input[data-cid]").forEach((cb) => {
      cb.addEventListener("change", () => {
        if (cb.checked) state.compareOverlays.add(cb.dataset.cid);
        else state.compareOverlays.delete(cb.dataset.cid);
        renderDashboard();
      });
    });
    box.querySelectorAll("input[data-hid]").forEach((cb) => {
      cb.addEventListener("change", () => {
        if (cb.checked) state.compareHosts.add(cb.dataset.hid);
        else state.compareHosts.delete(cb.dataset.hid);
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
    const metaPill = $("metaPill");
    metaPill.textContent = `${host.revision.slice(0, 7)} · ${host.date}`;
    const tipParts = [`revision: ${host.revision}`];
    if (host.omega_sha256) tipParts.push(`omega sha256: ${host.omega_sha256.slice(0, 16)}…`);
    if (host.rust_lexer_sha256) tipParts.push(`rust_lexer sha256: ${host.rust_lexer_sha256.slice(0, 16)}…`);
    metaPill.title = tipParts.join(" · ");

    if (!host.profiles.some((p) => p.id === state.selectedProfile)) {
      state.selectedProfile = host.profiles[0]?.id;
    }
    const active = host.profiles.find((p) => p.id === state.selectedProfile) || host.profiles[0];
    const overlays = activeOverlayEntries(host);
    const profHist = (host.history || []).filter((pt) => pt.profile === active.id);

    // Smart view defaults: History when >= 2 commits exist, Snapshot on single-commit hosts.
    const stageHistPts = profHist.filter((pt) => pt.stages && Object.keys(pt.stages).length > 0);
    if (!state.diveViewUserSet) {
      state.diveView = stageHistPts.length >= 2 ? "history" : "snapshot";
      syncModeButtons("data-dive-view", state.diveView);
    }
    const binHistPts = profHist.filter((pt) => pt.bin_kib && Object.keys(pt.bin_kib).length > 0);
    if (!state.binViewUserSet) {
      state.binView = binHistPts.length >= 2 ? "history" : "snapshot";
      syncModeButtons("data-bin-view", state.binView);
    }

    // Build dynamic workload/binary/app filter popovers for current host
    const passingNames = (active.compile?.workloads || []).filter((w) => w.status === "PASS").map((w) => w.name);
    const wItems = passingNames.map((n, i) => ({ key: n, label: n, color: colorForWorkload(n, i) }));
    buildFilterDropdown("dive", wItems, state.enabledDiveWorkloads, "diveWorkloadsGrid", "diveWorkloadsSummary", "Workloads", 0, () => {
      renderStageDive(currentHost(), activeOverlayEntries(currentHost()));
    });
    buildFilterDropdown("chist", wItems, state.enabledCompileHist, "compileHistGrid", "compileHistSummary", "Workloads", 0, () => {
      renderCompileHistory(currentHost());
    });

    const binItems = extractBinaryItems(active);
    if (!state.enabledBins) {
      state.enabledBins = new Set(
        binItems
          .filter((it) => it.cat === "app" || it.cat === "runtime" || CORE_WORKLOADS.has(it.name))
          .map((it) => it.id)
      );
    }
    buildFilterDropdown(
      "bin",
      binItems.map((it, i) => ({
        key: it.id,
        label: it.name,
        cat: it.cat,
        color: it.cat === "app" ? "#8f6b29" : it.cat === "runtime" ? "#4a6b43" : colorForWorkload(it.name, i),
      })),
      state.enabledBins,
      "binFilterGrid",
      "binFilterSummary",
      "Binaries",
      0,
      () => renderBinarySizes(currentHost(), activeOverlayEntries(currentHost()))
    );

    syncFilterDropdownUI("overhead");
    syncFilterDropdownUI("psi");
    syncFilterDropdownUI("native");
    syncFilterDropdownUI("rhist");
    $("compileHistMenu").hidden = state.chistMetric === "build";

    renderProfiles(host, active, overlays);
    renderStats(host, active);
    renderFusedPipeline(overlays);
    renderStageDive(host, overlays);
    renderRuntime(overlays);
    renderBinarySizes(host, overlays);
    renderApps(host, overlays);
    renderCompileHistory(host);
    renderRuntimeHistory(host);
    renderRawTables(host, active);
  }

  function renderProfiles(host, active, overlays) {
    const grid = $("profileGrid");
    const overlayEl = $("overlayLegend");
    if (overlays.length > 1) {
      overlayEl.innerHTML = `<span class="overlay-legend-inline">${overlays
        .map((o) => `<span class="legend-chip"><span class="swatch" style="background:${o.color}"></span>${esc(o.label)}</span>`)
        .join("")}</span>`;
    } else {
      overlayEl.textContent = "";
    }

    grid.innerHTML = PROFILES.map((spec) => {
      const found = host.profiles.find((p) => p.id === spec.id);
      const isAct = found && active && found.id === active.id;
      const isCmp = found && !isAct && state.compareOverlays.has(spec.id);
      if (found) {
        return `
          <button class="profile-card ${isAct ? "active" : ""}" data-prof="${esc(spec.id)}" type="button">
            <div class="profile-top">
              <span class="profile-name">${esc(spec.name)}</span>
              <span class="badge live">${isCmp ? "OVERLAY" : "LIVE"}</span>
            </div>
            <div class="profile-metrics">
              <span>Build <b>${fmtSec(found.build_wall_s)}</b></span>
              <span>Compile <b>${found.compile ? `${found.compile.passed}/${found.compile.total}` : "—"}</b></span>
              <span>Runtime <b>${found.runtime ? `${found.runtime.passed}/${found.runtime.total}` : "—"}</b></span>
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

  function deltaBadgeHtml(curr, prev, lowerIsBetter, titleSuffix) {
    if (curr == null || prev == null || prev === 0) return "";
    const pct = ((curr - prev) / prev) * 100;
    if (Math.abs(pct) < 0.5) {
      return `<span class="delta-pill flat" title="${esc(titleSuffix)}">0%</span>`;
    }
    const isGood = lowerIsBetter ? pct < 0 : pct > 0;
    const arrow = pct < 0 ? "▼" : "▲";
    const sign = pct > 0 ? "+" : "";
    return `<span class="delta-pill ${isGood ? "good" : "bad"}" title="${esc(titleSuffix)}">${arrow} ${sign}${pct.toFixed(1)}%</span>`;
  }

  function renderStats(host, prof) {
    const passing = (prof.compile?.workloads || []).filter((w) => w.status === "PASS" && w.wall_ms != null);
    const minW = passing.length ? Math.min(...passing.map((w) => w.wall_ms)) : null;
    const maxW = passing.length ? Math.max(...passing.map((w) => w.wall_ms)) : null;
    const rssVals = passing.map((w) => w.rss_mib).filter((v) => v != null);
    const minRss = rssVals.length ? Math.min(...rssVals) : null;
    const maxRss = rssVals.length ? Math.max(...rssVals) : null;
    const liveTargets = state.targets.filter((t) => (t.machines || []).some((m) => state.machines[mKey(t.id, m.id)])).length;

    const hist = (host.history || []).filter((pt) => pt.profile === prof.id);
    const currH = hist.length >= 2 ? hist[hist.length - 1] : null;
    const prevH = hist.length >= 2 ? hist[hist.length - 2] : null;
    const prevRev = prevH ? `vs ${prevH.revision.slice(0, 7)}` : "";

    const sumCoreWall = (pt) => {
      if (!pt) return null;
      const vals = Array.from(CORE_WORKLOADS).map((n) => pt.wall_ms?.[n] ?? pt[`${n}_ms`]).filter((v) => v != null);
      return vals.length ? vals.reduce((a, b) => a + b, 0) : null;
    };
    const buildDelta = deltaBadgeHtml(currH?.build_wall_s, prevH?.build_wall_s, true, `Compiler build ${prevRev}`);
    const compileDelta = deltaBadgeHtml(sumCoreWall(currH), sumCoreWall(prevH), true, `Core 7 compile total ${prevRev}`);
    const rssDelta = deltaBadgeHtml(currH?.peak_rss_mib, prevH?.peak_rss_mib, true, `Peak compile RSS ${prevRev}`);
    const rtDelta = deltaBadgeHtml(currH?.lexer_mibs, prevH?.lexer_mibs, false, `omega_lexer throughput ${prevRev}`);

    $("statGrid").innerHTML = `
      <div class="stat-card">
        <div class="stat-label">Compiler Build</div>
        <div class="stat-val-row"><div class="stat-val">${fmtSec(prof.build_wall_s)}</div>${buildDelta}</div>
        <div class="stat-sub">${esc(profSpec(prof.id).name)} (release)</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Compile Suite</div>
        <div class="stat-val-row"><div class="stat-val">${prof.compile ? `${prof.compile.passed} / ${prof.compile.total}` : "—"}</div>${compileDelta}</div>
        <div class="stat-sub">${fmtMs(minW)} – ${fmtMs(maxW)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Peak Compile RSS</div>
        <div class="stat-val-row"><div class="stat-val">${fmtRss(maxRss)}</div>${rssDelta}</div>
        <div class="stat-sub">${fmtRss(minRss)} – ${fmtRss(maxRss)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Runtime Suite</div>
        <div class="stat-val-row"><div class="stat-val sage">${prof.runtime ? `${prof.runtime.passed} / ${prof.runtime.total}` : "—"}</div>${rtDelta}</div>
        <div class="stat-sub">native/Psi AGREE · ${liveTargets}/${state.targets.length} targets</div>
      </div>`;
  }

  // Build a non-overlapping Build & Dependencies stage map for workload `w`.
  // Gracefully falls back to `unaccounted_ms = max(0, wall_ms - psi - native)`
  // for older host JSON snapshots collected before `overhead_stages` existed.
  function effectiveBuildDepMap(w) {
    if (!w || w.status !== "PASS" || w.wall_ms == null) return null;
    const raw = w.build_dep_stages || w.overhead_stages;
    if (raw) {
      return { ...raw, unaccounted_ms: w.unaccounted_ms || 0 };
    }
    const psiSum = Object.values(w.psi_stages || {}).reduce((a, b) => a + (b || 0), 0);
    const natSum = Object.values(w.native_stages || {}).reduce((a, b) => a + (b || 0), 0);
    const unacc = Math.max(0, w.wall_ms - psiSum - natSum);
    return { unaccounted_ms: Math.round(unacc * 10) / 10 };
  }

  function buildStageSideMetrics(overlays, passingNames, getMap, stages, enabledSet) {
    const activeStages = stages.filter((st) => enabledSet.has(st.key));
    const sumSelected = (stageMap) => {
      if (!stageMap) return null;
      return activeStages.reduce((acc, st) => acc + (stageMap[st.key] || 0), 0);
    };
    const allTotals = overlays.flatMap((o) =>
      passingNames
        .map((n) => sumSelected(getMap(o.prof.compile?.workloads?.find((w) => w.name === n))))
        .filter((v) => v != null)
    );
    const maxTotal = Math.max(...allTotals, 0);
    const logUnit = Math.max(maxTotal / 50, 0.05);
    const maxLog = maxTotal > 0 ? Math.log(maxTotal / logUnit + 1) : 1;
    return { activeStages, sumSelected, maxTotal, logUnit, maxLog };
  }

  function renderSideBarsHtml(overlays, wname, getMap, prefix, mode, metrics, emptyLabel) {
    const primary = overlays[0];
    const w0 = primary.prof.compile?.workloads?.find((x) => x.name === wname);
    const map0 = getMap(w0);
    const compact = overlays.length > 1;

    if (!map0) {
      return {
        barsHtml: `<div class="stacked-track"><span class="track-na">${esc(emptyLabel || "check-only")}</span></div>`,
        valHtml: "—",
      };
    }

    const bars = overlays
      .map((o) => {
        const w = o.prof.compile?.workloads?.find((x) => x.name === wname);
        const stMap = getMap(w);
        const accentAttr = compact ? ` style="--overlay-accent:${o.color}"` : "";
        const accentCls = compact ? "compact has-overlay-accent" : "";
        if (!stMap) {
          return `<div class="stacked-track ${accentCls}" data-okey="${esc(o.key)}"${accentAttr}><span class="track-na">${esc(emptyLabel || "check-only")}</span></div>`;
        }
        const total = metrics.sumSelected(stMap);
        if (!total || total <= 0) {
          return `<div class="stacked-track ${accentCls}" data-okey="${esc(o.key)}"${accentAttr}></div>`;
        }

        let barWidthPct = 100;
        if (mode === "linear") {
          barWidthPct = metrics.maxTotal > 0 ? Math.max(2, (total / metrics.maxTotal) * 100) : 0;
        } else if (mode === "log") {
          barWidthPct = Math.max(4, (Math.log(total / metrics.logUnit + 1) / metrics.maxLog) * 100);
        }

        const segs = metrics.activeStages
          .map((st) => {
            const val = stMap[st.key] || 0;
            if (val <= 0) return "";
            const share = (val / total) * 100;
            const wallPct = w?.wall_ms > 0 ? ` · ${((val / w.wall_ms) * 100).toFixed(1)}% of wall` : "";
            let extra = "";
            if (st.key === "psi04_prepare" && w?.sub_stages?.psi04_access_plans != null) {
              extra = ` (access plans: ${fmtMs(w.sub_stages.psi04_access_plans)})`;
            } else if (st.key === "open_dep_handoff" && w?.sub_stages?.dep_handoff_capture != null) {
              extra = ` (handoff capture: ${fmtMs(w.sub_stages.dep_handoff_capture)})`;
            } else if (st.key === "open_resolve_sources" && (w?.sub_stages?.dep_psi != null || w?.sub_stages?.build_interpret != null)) {
              const parts = [];
              if (w.sub_stages.dep_psi != null) parts.push(`Dep Psi: ${fmtMs(w.sub_stages.dep_psi)}`);
              if (w.sub_stages.build_interpret != null) parts.push(`Build interpret: ${fmtMs(w.sub_stages.build_interpret)}`);
              extra = ` (${parts.join(", ")})`;
            } else if (st.key === "open_execute_build" && (w?.sub_stages?.build_psi != null || w?.sub_stages?.build_interpret != null)) {
              const parts = [];
              if (w.sub_stages.build_psi != null) parts.push(`Build Psi: ${fmtMs(w.sub_stages.build_psi)}`);
              if (w.sub_stages.build_interpret != null) parts.push(`Build interpret: ${fmtMs(w.sub_stages.build_interpret)}`);
              extra = ` (${parts.join(", ")})`;
            } else if (st.key === "unaccounted_ms" && !(w?.build_dep_stages || w?.overhead_stages)) {
              extra = " (Build & Dependencies — legacy snapshot)";
            }
            return `<div class="seg" data-stage="${esc(st.key)}" style="width:${share.toFixed(2)}%;background:${st.color}" title="${esc(o.label)} · ${esc(prefix)} ${esc(st.label)}: ${fmtMs(val)} (${share.toFixed(1)}%${wallPct})${esc(extra)} — click to inspect"></div>`;
          })
          .join("");

        return `<div class="stacked-track ${accentCls}" data-okey="${esc(o.key)}"${accentAttr}><div class="stacked-bar" style="width:${barWidthPct.toFixed(1)}%">${segs}</div></div>`;
      })
      .join("");

    return {
      barsHtml: `<div class="overlay-stack">${bars}</div>`,
      valHtml: fmtMs(metrics.sumSelected(map0)),
    };
  }

  function renderScalingStrip(prof) {
    const strip = $("scalingStrip");
    const ws = prof.compile?.workloads || [];
    const byName = new Map(ws.filter((w) => w.status === "PASS").map((w) => [w.name, w]));

    const families = [
      { id: "scale_files", label: "scale_files" },
      { id: "scale_joins", label: "scale_joins" },
    ];
    const parts = [];
    for (const fam of families) {
      const w1 = byName.get(`${fam.id}_1x`);
      const w4 = byName.get(`${fam.id}_4x`);
      const w16 = byName.get(`${fam.id}_16x`);
      if (!w1 || !w4 || !w16) continue;
      const r1 = w1.wall_ms > 0 ? w4.wall_ms / w1.wall_ms : null;
      const r2 = w4.wall_ms > 0 ? w16.wall_ms / w4.wall_ms : null;

      const flags = [];
      for (const st of ALL_STAGES) {
        if (st.group !== "Psi" && st.group !== "Native Lowering") continue;
        const field = st.group === "Psi" ? "psi_stages" : "native_stages";
        const v1 = w1[field]?.[st.key] || 0;
        const v4 = w4[field]?.[st.key] || 0;
        const v16 = w16[field]?.[st.key] || 0;
        const step1 = v1 >= 0.8 ? v4 / v1 : 0;
        const step2 = v4 >= 0.8 ? v16 / v4 : 0;
        const worst = Math.max(step1, step2);
        if (worst > 5.0 && Math.max(v4, v16) >= 5.0) {
          flags.push({ st, worst, v1, v4, v16 });
        }
      }
      flags.sort((a, b) => b.worst - a.worst);
      const chips = flags.length
        ? flags
            .slice(0, 3)
            .map(
              (f) =>
                `<span class="scale-chip warn" data-stage="${esc(f.st.key)}" title="${esc(fam.label)} ${esc(f.st.fullLabel)}: ${fmtMs(f.v1)} → ${fmtMs(f.v4)} → ${fmtMs(f.v16)} — click to inspect">${esc(f.st.fullLabel)} ${f.worst.toFixed(1)}×</span>`
            )
            .join(" ")
        : `<span class="scale-chip ok">linear (≤ 5×)</span>`;
      const wallTxt = r1 != null && r2 != null ? `wall ${r1.toFixed(1)}× → ${r2.toFixed(1)}×` : "";
      parts.push(`<span><b>${esc(fam.label)}</b> (${wallTxt}): ${chips}</span>`);
    }

    if (!parts.length) {
      strip.hidden = true;
      strip.innerHTML = "";
    } else {
      strip.hidden = false;
      strip.innerHTML = `<span><b>4× Scaling Check</b></span>${parts.join("")}`;
    }
  }

  function renderFusedPipeline(overlays) {
    const primary = overlays[0];
    $("pipelineProfileLabel").textContent = overlayTitleSummary(overlays);
    renderOverlayLegend($("pipelineLegend"), overlays);

    let passingNames = (primary.prof.compile?.workloads || [])
      .filter((w) => w.status === "PASS" && w.wall_ms != null)
      .map((w) => w.name);

    if (state.pipeGroup === "core") {
      passingNames = passingNames.filter((n) => !isScaleWorkload(n));
    } else if (state.pipeGroup === "scale") {
      passingNames = passingNames.filter((n) => isScaleWorkload(n));
    }

    const ovMetrics = buildStageSideMetrics(overlays, passingNames, effectiveBuildDepMap, BUILD_DEP_STAGES, state.enabledOverhead);
    const psiMetrics = buildStageSideMetrics(overlays, passingNames, (w) => w?.psi_stages, PSI_STAGES, state.enabledPsi);
    const natMetrics = buildStageSideMetrics(overlays, passingNames, (w) => w?.native_stages, NATIVE_STAGES, state.enabledNative);

    $("fusedPipelineRows").innerHTML = passingNames
      .map((wname) => {
        const w0 = primary.prof.compile?.workloads?.find((w) => w.name === wname);
        const ov = renderSideBarsHtml(overlays, wname, effectiveBuildDepMap, "Build & Deps", state.overheadMode, ovMetrics, "—");
        const psi = renderSideBarsHtml(overlays, wname, (w) => w?.psi_stages, "Psi", state.psiMode, psiMetrics, "—");
        const nat = renderSideBarsHtml(overlays, wname, (w) => w?.native_stages, "Native", state.nativeMode, natMetrics, "check-only");
        const spread = w0?.wall_spread_pct;
        const noisyHtml =
          spread != null && spread > 10
            ? `<span class="noise-pill" title="High wall-time spread: ${fmtMs(w0.wall_min_ns ? w0.wall_min_ns / 1e6 : w0.wall_min_ms)}..${fmtMs(w0.wall_max_ms)} (spread ${spread.toFixed(1)}%)">±${spread.toFixed(0)}%</span>`
            : "";
        const wallTip =
          w0?.wall_min_ms != null && w0?.wall_max_ms != null
            ? `${wname} · total wall ${fmtMs(w0.wall_ms)} [${fmtMs(w0.wall_min_ms)}..${fmtMs(w0.wall_max_ms)}, spread ${spread.toFixed(1)}%]`
            : `${wname} · total wall ${fmtMs(w0?.wall_ms)}`;
        return `
          <div class="fused-row fused-row-3">
            <div class="wl-cell" title="${esc(wallTip)}">
              <div class="row-name">${esc(wname)}</div>
              <div class="wl-sub"><span>${fmtMs(w0?.wall_ms)}</span>${noisyHtml}</div>
            </div>
            ${ov.barsHtml}
            <div class="row-val">${ov.valHtml}</div>
            <div class="fused-divider" aria-hidden="true"></div>
            <div class="psi-bars">${psi.barsHtml}</div>
            <div class="row-val psi-val">${psi.valHtml}</div>
            <div class="fused-divider" aria-hidden="true"></div>
            <div class="nat-bars">${nat.barsHtml}</div>
            <div class="row-val nat-val">${nat.valHtml}</div>
          </div>`;
      })
      .join("");

    renderScalingStrip(primary.prof);
  }

  function renderStageDive(host, overlays) {
    const primary = overlays[0];
    const stKey = state.diveStage;
    const stSpec = ALL_STAGES.find((s) => s.key === stKey) || ALL_STAGES[0];
    $("stageDiveProfileLabel").textContent = `${stSpec.fullLabel} · ${overlayTitleSummary(overlays)}`;

    // Omega vs Rust Psi 00 lexer parity callout strip inside Psi 00: lex.
    const parityEl = $("stageDiveParity");
    const lex = primary.prof?.runtime?.lexer;
    if (stKey === "psi00_lex" && lex && lex.rust_mibs != null) {
      const maxLex = Math.max(lex.omega_mibs, lex.rust_mibs, 1);
      const pct = ((lex.omega_mibs / lex.rust_mibs) * 100).toFixed(1);
      const binPair = fmtKibPair(lex.omega_bin_kib, lex.rust_bin_kib);
      const binTxt = binPair ? ` · Binary <b>${binPair[0]}</b> vs ${binPair[1]}` : "";
      parityEl.hidden = false;
      parityEl.innerHTML = `
        <div class="dive-parity">
          <span><b>Omega Lexer vs Rust Psi 00</b> · ${lex.omega_mibs.toFixed(1)} vs ${lex.rust_mibs.toFixed(1)} MiB/s (<b>${pct}%</b>)${binTxt} · RSS <b>${lex.omega_rss_mib.toFixed(1)}</b> vs ${lex.rust_rss_mib.toFixed(1)} MiB</span>
          <div class="dive-parity-bars">
            <div class="bar-track compact" title="Omega Lexer: ${lex.omega_mibs.toFixed(1)} MiB/s"><div class="bar-fill" style="width:${((lex.omega_mibs / maxLex) * 100).toFixed(1)}%;background:${primary.color}"></div></div>
            <div class="bar-track compact" title="Rust Psi 00: ${lex.rust_mibs.toFixed(1)} MiB/s"><div class="bar-fill" style="width:${((lex.rust_mibs / maxLex) * 100).toFixed(1)}%;background:#6b7c8a"></div></div>
          </div>
        </div>`;
    } else {
      parityEl.hidden = true;
      parityEl.innerHTML = "";
    }

    const histBox = $("stageDiveHistory");
    const snapBox = $("stageDiveSnapshot");
    const metricSwitchBtns = document.querySelectorAll(".mode-btn[data-dive-metric]");
    metricSwitchBtns.forEach((b) => { b.disabled = state.diveView === "snapshot"; });

    const passingNames = (primary.prof.compile?.workloads || [])
      .filter((w) => w.status === "PASS")
      .map((w) => w.name)
      .filter((n) => state.enabledDiveWorkloads.has(n));

    if (state.diveView === "history") {
      histBox.hidden = false;
      snapBox.hidden = true;
      renderOverlayLegend($("stageDiveLegend"), []);
      renderStageDiveHistory(host, primary, stKey, stSpec, passingNames);
    } else {
      histBox.hidden = true;
      snapBox.hidden = false;
      renderOverlayLegend($("stageDiveLegend"), overlays);
      renderStageDiveSnapshot(overlays, stKey, stSpec, passingNames);
    }
  }

  function renderStageDiveHistory(host, primary, stKey, stSpec, selectedWorkloads) {
    const histBox = $("stageDiveHistory");
    if (!selectedWorkloads.length) {
      histBox.innerHTML = `<div class="ts-empty">Select at least one workload in the Workloads filter above.</div>`;
      return;
    }

    const profHist = (host.history || []).filter((pt) => pt.profile === primary.id);
    const isTimeOnly = stSpec.group === "Build & Dependencies" || stSpec.group === "Sub-Stage";
    const metric = isTimeOnly ? "ms" : state.diveMetric; // "rate" | "ms" | "vol"
    const tupleIdx = metric === "ms" ? 0 : metric === "rate" ? 1 : 2;

    // Infer display unit from latest profile's stage_metrics
    const sampleMetrics = selectedWorkloads
      .map((n) => primary.prof.compile?.workloads?.find((w) => w.name === n)?.stage_metrics?.[stKey])
      .filter(Boolean);
    const inKind = sampleMetrics.find((m) => m.in_kind)?.in_kind || "units";

    const rawVals = [];
    for (const pt of profHist) {
      const sm = pt.stages?.[stKey];
      if (!sm) continue;
      for (const wn of selectedWorkloads) {
        const v = sm[wn]?.[tupleIdx];
        if (v != null && v > 0) rawVals.push(v);
      }
    }
    const maxRaw = Math.max(...rawVals, 0);
    if (!rawVals.length) {
      histBox.innerHTML = `<div class="ts-empty">No historical ${metric === "rate" ? "throughput" : metric === "vol" ? "volume" : "timing"} data recorded for <b>${esc(stSpec.fullLabel)}</b> yet. Switch to Snapshot or select another stage.</div>`;
      return;
    }

    let div = 1;
    let unit = "ms";
    if (metric === "rate") {
      const u = rateUnitSpec(maxRaw, inKind);
      div = u.div;
      unit = ` ${u.unit}`;
    } else if (metric === "vol") {
      const u = volUnitSpec(maxRaw, inKind);
      div = u.div;
      unit = u.unit ? ` ${u.unit}` : "";
    } else {
      unit = " ms";
    }

    const seriesList = selectedWorkloads.map((wn, idx) => ({
      label: wn,
      color: colorForWorkload(wn, idx),
      points: profHist,
      fn: (pt) => {
        const v = pt.stages?.[stKey]?.[wn]?.[tupleIdx];
        return v != null ? v / div : null;
      },
    }));

    // On Psi 00 Throughput (MiB/s), overlay Rust Psi 00 lexer reference if unit is MiB/s
    if (stKey === "psi00_lex" && metric === "rate" && unit.trim() === "MiB/s") {
      const hasRust = profHist.some((pt) => pt.rust_lexer_mibs != null);
      if (hasRust) {
        seriesList.push({
          label: "Rust Psi 00 (ref)",
          color: "#6b7c8a",
          dashed: true,
          points: profHist,
          fn: (pt) => pt.rust_lexer_mibs ?? null,
        });
      }
    }

    const annotations = stSpec.group === "Psi" ? PSI_HISTORY_ANNOTATIONS : [];
    mountSeriesChart(histBox, profHist, seriesList, unit, state.diveScale === "log", { wide: true, annotations });
  }

  function renderStageDiveSnapshot(overlays, stKey, stSpec, passingNames) {
    const primary = overlays[0];
    if (!passingNames.length) {
      $("stageDiveHead").innerHTML = "";
      $("stageDiveRows").innerHTML = `<div class="ts-empty">Select at least one workload in the Workloads filter above.</div>`;
      return;
    }

    const getMetric = (o, wname) => {
      const w = o.prof.compile?.workloads?.find((x) => x.name === wname);
      if (!w) return null;
      if (stSpec.group === "Build & Dependencies") {
        const ov = effectiveBuildDepMap(w);
        const ms = ov?.[stKey];
        if (ms == null) return null;
        return { ms, in_units: null, out_units: null, rate: null, wall_ms: w.wall_ms };
      }
      if (stSpec.group === "Sub-Stage") {
        const ms = w.sub_stages?.[stKey];
        if (ms == null) return null;
        return { ms, in_units: null, out_units: null, rate: null, wall_ms: w.wall_ms };
      }
      return w.stage_metrics?.[stKey] || null;
    };
    const allMetrics = overlays.flatMap((o) => passingNames.map((n) => getMetric(o, n))).filter(Boolean);
    const isTimeOnly = stSpec.group === "Build & Dependencies" || stSpec.group === "Sub-Stage";
    if (isTimeOnly) {
      const allMs = allMetrics.map((m) => m.ms).filter((v) => v != null && v > 0);
      const maxMs = Math.max(...allMs, 0);
      const compact = overlays.length > 1;
      $("stageDiveHead").innerHTML = `
        <div>Workload</div>
        <div>Duration (ms)</div>
        <div class="right">Time</div>
        <div class="fused-divider"></div>
        <div>Share of Total Wall</div>
        <div class="right">% of Wall</div>`;
      const barPct = (val, maxVal) => {
        if (!val || val <= 0 || maxVal <= 0) return 0;
        if (state.diveScale === "log") {
          const unit = Math.max(maxVal / 50, 0.05);
          return Math.max(4, (Math.log(val / unit + 1) / Math.log(maxVal / unit + 1)) * 100);
        }
        return Math.max(2, (val / maxVal) * 100);
      };
      $("stageDiveRows").innerHTML = passingNames
        .map((wname) => {
          const m0 = getMetric(primary, wname);
          if (!m0) {
            return `
              <div class="dive-row">
                <div class="row-name">${esc(wname)}</div>
                <div class="bar-track"><span class="track-na">not recorded</span></div>
                <div class="row-val">—</div>
                <div class="fused-divider"></div>
                <div class="bar-track vol-bars"><span class="track-na">—</span></div>
                <div class="row-val vol-val">—</div>
              </div>`;
          }
          const msBars = overlays
            .map((o) => {
              const m = getMetric(o, wname);
              if (!m) return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}"><span class="track-na">—</span></div>`;
              const col = overlays.length > 1 ? o.color : stSpec.color;
              return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(o.label)} · ${esc(stSpec.fullLabel)}: ${fmtMs(m.ms)}"><div class="bar-fill" style="width:${barPct(m.ms, maxMs).toFixed(1)}%;background:${col}"></div></div>`;
            })
            .join("");
          const pctBars = overlays
            .map((o) => {
              const m = getMetric(o, wname);
              if (!m || !m.wall_ms) return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}"></div>`;
              const share = Math.min(100, (m.ms / m.wall_ms) * 100);
              const col = overlays.length > 1 ? o.color : "#6b7c8a";
              return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(o.label)}: ${share.toFixed(1)}% of ${fmtMs(m.wall_ms)} wall"><div class="bar-fill" style="width:${Math.max(share > 0 ? 2 : 0, share).toFixed(1)}%;background:${col}"></div></div>`;
            })
            .join("");
          const share0 = m0.wall_ms > 0 ? `${((m0.ms / m0.wall_ms) * 100).toFixed(1)}%` : "—";
          return `
            <div class="dive-row">
              <div class="row-name" title="${esc(wname)}">${esc(wname)}</div>
              <div class="overlay-stack">${msBars}</div>
              <div class="row-val">${fmtMs(m0.ms)}</div>
              <div class="fused-divider" aria-hidden="true"></div>
              <div class="overlay-stack vol-bars">${pctBars}</div>
              <div class="row-val vol-val">${share0}<small>of ${fmtMs(m0.wall_ms)}</small></div>
            </div>`;
        })
        .join("");
      return;
    }
    const sampleWithKind = allMetrics.find((m) => m.in_kind);
    const inKind = sampleWithKind?.in_kind || "units";
    const outKind = allMetrics.find((m) => m.out_kind)?.out_kind || inKind;

    const allRates = allMetrics.map((m) => m.rate).filter((v) => v != null && v > 0);
    const allVols = allMetrics.map((m) => m.in_units).filter((v) => v != null && v > 0);
    const maxRate = Math.max(...allRates, 0);
    const maxVol = Math.max(...allVols, 0);
    const uSpec = rateUnitSpec(maxRate, inKind);
    const compact = overlays.length > 1;

    $("stageDiveHead").innerHTML = `
      <div>Workload</div>
      <div>Throughput (${esc(uSpec.unit)})</div>
      <div class="right">Rate</div>
      <div class="fused-divider"></div>
      <div>Work Volume (${esc(inKind)})</div>
      <div class="right">In → Out · Time</div>`;

    const barPct = (val, maxVal) => {
      if (!val || val <= 0 || maxVal <= 0) return 0;
      if (state.diveScale === "log") {
        const unit = Math.max(maxVal / 50, 0.05);
        return Math.max(4, (Math.log(val / unit + 1) / Math.log(maxVal / unit + 1)) * 100);
      }
      return Math.max(2, (val / maxVal) * 100);
    };

    const fmtRate = (r) => {
      if (r == null) return "—";
      const scaled = r / uSpec.div;
      return `${scaled >= 100 ? scaled.toFixed(0) : scaled >= 10 ? scaled.toFixed(1) : scaled.toFixed(2)} ${uSpec.unit}`;
    };

    $("stageDiveRows").innerHTML = passingNames
      .map((wname) => {
        const m0 = getMetric(primary, wname);
        if (!m0) {
          return `
            <div class="dive-row">
              <div class="row-name">${esc(wname)}</div>
              <div class="bar-track"><span class="track-na">check-only</span></div>
              <div class="row-val">—</div>
              <div class="fused-divider"></div>
              <div class="bar-track vol-bars"><span class="track-na">check-only</span></div>
              <div class="row-val vol-val">—</div>
            </div>`;
        }

        const rateBars = overlays
          .map((o) => {
            const m = getMetric(o, wname);
            if (!m || m.rate == null) {
              return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}"><span class="track-na">${m && m.ms === 0 ? "< 0.01 ms" : "—"}</span></div>`;
            }
            const col = overlays.length > 1 ? o.color : stSpec.color;
            return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(o.label)} · ${esc(stSpec.fullLabel)}: ${fmtRate(m.rate)}"><div class="bar-fill" style="width:${barPct(m.rate, maxRate).toFixed(1)}%;background:${col}"></div></div>`;
          })
          .join("");

        const volBars = overlays
          .map((o) => {
            const m = getMetric(o, wname);
            if (!m || m.in_units == null) return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}"></div>`;
            const col = overlays.length > 1 ? o.color : "#6b7c8a";
            return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(o.label)}: ${m.in_units.toLocaleString()} ${esc(inKind)} -> ${(m.out_units ?? 0).toLocaleString()} ${esc(outKind)} in ${fmtMs(m.ms)}"><div class="bar-fill" style="width:${barPct(m.in_units, maxVol).toFixed(1)}%;background:${col}"></div></div>`;
          })
          .join("");

        const ioSummary =
          m0.in_units != null && m0.out_units != null
            ? `${fmtCount(m0.in_units, m0.in_kind)} → ${fmtCount(m0.out_units, m0.out_kind)}`
            : m0.in_units != null
              ? fmtCount(m0.in_units, m0.in_kind)
              : "—";

        return `
          <div class="dive-row">
            <div class="row-name" title="${esc(wname)}">${esc(wname)}</div>
            <div class="overlay-stack">${rateBars}</div>
            <div class="row-val">${fmtRate(m0.rate)}</div>
            <div class="fused-divider" aria-hidden="true"></div>
            <div class="overlay-stack vol-bars">${volBars}</div>
            <div class="row-val vol-val">${esc(ioSummary)}<small>${fmtMs(m0.ms)}</small></div>
          </div>`;
      })
      .join("");
  }

  function renderIsaParityStrip() {
    const strip = $("isaParityStrip");
    if (!strip) return;
    const curKey = mKey(state.selectedTarget, state.selectedMachine);
    const entries = [];
    for (const t of state.targets) {
      for (const m of t.machines || []) {
        const hk = mKey(t.id, m.id);
        const h = state.machines[hk];
        const prof = h?.profiles?.find((p) => p.id === state.selectedProfile) || h?.profiles?.[0];
        const lex = prof?.runtime?.lexer;
        if (!lex || !lex.rust_mibs || lex.rust_mibs <= 0) continue;
        const lexPct = (lex.omega_mibs / lex.rust_mibs) * 100;
        const simd = prof.runtime.kernels?.find((k) => k.name === "simd");
        const prism = prof.runtime.kernels?.find((k) => k.name === "prism_dsp");
        const simdNorm = simd ? (simd.rate / lex.rust_mibs) * 100 : null;
        const prismNorm = prism ? (prism.rate / lex.rust_mibs) * 100 : null;
        entries.push({ hk, label: hostShortLabel(t.id, m.id), lexPct, simdNorm, prismNorm });
      }
    }
    if (entries.length < 2) {
      strip.hidden = true;
      strip.innerHTML = "";
      return;
    }
    const hostColors = crossHostColorMap(curKey);
    const primaryColor = profSpec(state.selectedProfile).color;
    const primaryOkey = `prof:${state.selectedProfile}`;
    strip.hidden = false;
    strip.innerHTML = `
      <span title="Normalized by each host's Rust Psi 00 lexer speed to separate ISA/codegen parity from CPU clock speed"><b>ISA Parity (÷ Rust Psi 00)</b></span>
      ${entries
        .map((e) => {
          const isCur = e.hk === curKey;
          const isCmp = state.compareHosts.has(e.hk);
          const active = isCur || isCmp;
          const color = isCur ? primaryColor : hostColors.get(e.hk) || CROSS_HOST_COLORS[0];
          const okey = isCur ? primaryOkey : `host:${e.hk}`;
          const swatchHtml = active
            ? `<span class="swatch" style="background:${color}"></span>`
            : "";
          const simdTxt = e.simdNorm != null ? ` · simd <b>${e.simdNorm.toFixed(1)}</b>` : "";
          const prismTxt = e.prismNorm != null ? ` · prism <b>${e.prismNorm.toFixed(1)}</b>` : "";
          const tip = isCur
            ? "Currently selected host (hover to highlight)"
            : isCmp
              ? "Click to remove from overlay comparison (hover to highlight)"
              : "Click to add to cross-host overlay comparison";
          return `<button class="parity-chip ${active ? "active" : ""}" data-hid="${esc(e.hk)}"${active ? ` data-okey="${esc(okey)}"` : ""} type="button" title="${esc(tip)}">${swatchHtml}${esc(e.label)}: lex <b>${e.lexPct.toFixed(1)}%</b>${simdTxt}${prismTxt}</button>`;
        })
        .join("")}`;
  }

  function renderNativeComparison() {
    const machine = currentTargetObj()?.machines?.find((item) => item.id === state.selectedMachine);
    const comparison = machine?.nativeComparison;
    $("nativeComparison").hidden = !comparison;
    if (!comparison) return;

    const medianMs = (values) => {
      const sorted = [...values].sort((a, b) => a - b);
      const mid = Math.floor(sorted.length / 2);
      return sorted.length % 2 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
    };
    $("nativeData").href = `data/${machine.nativeFile}`;
    $("nativeDetails").textContent = `${machine.label} · ${comparison.os} · ${comparison.date} · Omega ${comparison.revision.slice(0, 11)} · Rust ${comparison.rust}`;
    $("nativeRows").innerHTML = comparison.samples.map((sample) => {
      const omega = medianMs(sample.omega_ms);
      const rust = medianMs(sample.rust_ms);
      const ratio = Math.max(omega, rust) / Math.min(omega, rust);
      const faster = omega === rust ? "Tie" : `${omega < rust ? "Omega" : "Rust"} ${ratio.toFixed(2)}×`;
      return `<tr><td>${sample.kind === "build" ? "Build" : "Runtime"}</td><th scope="row">${esc(sample.label)}</th>
        <td>${esc(sample.work)}</td><td class="num">${omega.toFixed(2)}</td><td class="num">${rust.toFixed(2)}</td>
        <td class="num"><strong>${faster}</strong></td></tr>`;
    }).join("");
    $("nativeMethod").textContent = "Medians of 10 paired native runs and 6 paired builds. All five checksums and all three sample outputs matched. " + comparison.method;
  }

  function renderStage1Comparison() {
    const machine = currentTargetObj()?.machines?.find((item) => item.id === state.selectedMachine);
    const comparison = machine?.stage1Comparison;
    $("stage1Comparison").hidden = !comparison;
    if (!comparison) return;
    $("stage1Details").textContent = `${machine.label} · ${comparison.revision.slice(0, 12)} · One thread, median of ten native runs on identical bytes. Omega counts tokens. Rust writes token-start masks. Input loading and count verification are outside the timer.`;
    $("stage1Rows").innerHTML = comparison.samples.map((sample) => `<tr>
      <th scope="row">${esc(sample.label)}</th><td>${sample.bytes.toLocaleString()}</td>
      <td>${sample.gib_s.omega.toFixed(3)}</td><td>${sample.gib_s.rust.toFixed(3)}</td></tr>`).join("");
  }

  function renderRuntime(overlays) {
    renderNativeComparison();
    renderStage1Comparison();
    const primary = overlays[0];
    $("runtimeProfileLabel").textContent = overlayTitleSummary(overlays);
    const normByRust = state.rtNorm === "rust";
    const subLabel = $("runtimeSubLabel");
    if (subLabel) {
      subLabel.textContent = normByRust
        ? "hardware-normalized (÷ Rust Psi 00) · native/Psi AGREE"
        : "native/Psi AGREE";
    }
    const rt = primary?.prof?.runtime;
    if (!rt) {
      renderOverlayLegend($("runtimeLegend"), []);
      $("kernelRows").innerHTML = "";
      renderIsaParityStrip();
      return;
    }
    const hasPrimaryRustRef = rt.lexer?.rust_mibs > 0;
    renderOverlayLegend($("runtimeLegend"), overlays, {
      includeRustRef: !normByRust && hasPrimaryRustRef,
      rustRefLabel: `Rust Psi 00 (${primary.label})`,
    });

    const noiseTag = (pct) =>
      pct != null && pct > 10
        ? ` <span class="noise-pill" title="High kernel timing spread (${pct.toFixed(1)}%)">±${pct.toFixed(0)}%</span>`
        : "";

    const rows = [];
    const lexOverlays = overlays.filter((o) => o.prof.runtime?.lexer);
    if (lexOverlays.length) {
      if (normByRust) {
        const pctBars = lexOverlays
          .map((o) => {
            const lx = o.prof.runtime.lexer;
            if (!lx.rust_mibs || lx.rust_mibs <= 0) return null;
            return {
              okey: o.key,
              label: o.label,
              val: (lx.omega_mibs / lx.rust_mibs) * 100,
              color: o.color,
              sub: `${lx.omega_mibs.toFixed(1)} / ${lx.rust_mibs.toFixed(1)} MiB/s`,
            };
          })
          .filter(Boolean);
        const maxPct = Math.max(100, ...pctBars.map((b) => b.val));
        const compact = pctBars.length > 1;
        const p0 = rt.lexer?.rust_mibs > 0 ? (rt.lexer.omega_mibs / rt.lexer.rust_mibs) * 100 : null;
        rows.push(`
          <div class="bar-row">
            <div class="row-name">omega_lexer${noiseTag(rt.lexer?.omega_spread_pct)}</div>
            <div class="overlay-stack">
              ${pctBars
                .map(
                  (b) =>
                    `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(b.okey)}" title="${esc(b.label)}: ${b.val.toFixed(1)}% of Rust Psi 00 (${esc(b.sub)})"><div class="bar-fill" style="width:${((b.val / maxPct) * 100).toFixed(1)}%;background:${b.color}"></div></div>`
                )
                .join("")}
            </div>
            <div class="row-val">${p0 != null ? `${p0.toFixed(1)}% Rust` : "—"}<small>${rt.lexer.omega_mibs.toFixed(1)} / ${rt.lexer.rust_mibs?.toFixed(1) ?? "—"} MiB/s</small></div>
          </div>`);
      } else {
        const lexBars = lexOverlays.map((o) => ({
          okey: o.key,
          label: o.label,
          val: o.prof.runtime.lexer.omega_mibs,
          rustVal: o.prof.runtime.lexer.rust_mibs,
          color: o.color,
          sub: `${o.prof.runtime.lexer.omega_ms.toFixed(0)} ms · ${o.prof.runtime.lexer.omega_rss_mib} MiB`,
        }));
        const allLexVals = lexBars.flatMap((b) => (b.rustVal ? [b.val, b.rustVal] : [b.val]));
        const maxLex = Math.max(1, ...allLexVals);
        const hasRustRef = rt.lexer?.rust_mibs > 0;
        const compact = lexBars.length > 1 || hasRustRef;
        const parityTxt = hasRustRef ? `${((rt.lexer.omega_mibs / rt.lexer.rust_mibs) * 100).toFixed(1)}% of Rust` : `${rt.lexer.omega_ms.toFixed(0)} ms`;
        const binPair = fmtKibPair(rt.lexer.omega_bin_kib, rt.lexer.rust_bin_kib);
        const binTxt = binPair ? `${binPair[0]} vs ${binPair[1]}` : `${rt.lexer.omega_bin_kib} KiB`;
        const rustBarHtml = hasRustRef
          ? `<div class="bar-track compact" data-okey="ref:rust" title="Rust Psi 00 (${esc(primary.label)}): ${rt.lexer.rust_mibs.toFixed(1)} MiB/s (${rt.lexer.rust_ms.toFixed(0)} ms)"><div class="bar-fill rust-ref" style="width:${((rt.lexer.rust_mibs / maxLex) * 100).toFixed(1)}%"></div></div>`
          : "";
        rows.push(`
          <div class="bar-row">
            <div class="row-name">omega_lexer${noiseTag(rt.lexer?.omega_spread_pct)}</div>
            <div class="overlay-stack">
              ${lexBars
                .map(
                  (b) =>
                    `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(b.okey)}" title="${esc(b.label)}: ${b.val.toFixed(1)} MiB/s (${esc(b.sub)})"><div class="bar-fill" style="width:${((b.val / maxLex) * 100).toFixed(1)}%;background:${b.color}"></div></div>`
                )
                .join("")}
              ${rustBarHtml}
            </div>
            <div class="row-val">${rt.lexer.omega_mibs.toFixed(1)} MiB/s<small>${esc(parityTxt)} · ${esc(binTxt)}</small></div>
          </div>`);
      }
    }

    const kernelNames = (rt.kernels || []).map((k) => k.name);
    const kCompact = overlays.length > 1;
    const microRows = [];

    for (const kname of kernelNames) {
      const k0 = rt.kernels.find((k) => k.name === kname);
      const kernelVal = (o) => {
        const k = o.prof.runtime?.kernels?.find((x) => x.name === kname);
        if (!k) return null;
        if (!normByRust) return { val: k.rate, k };
        const rustMibs = o.prof.runtime?.lexer?.rust_mibs;
        if (!rustMibs || rustMibs <= 0) return null;
        return { val: (k.rate / rustMibs) * 100, k };
      };
      const entries = overlays.map((o) => ({ o, res: kernelVal(o) })).filter((x) => x.res);
      const maxForKernel = Math.max(1e-6, ...entries.map((x) => x.res.val));
      const bars = entries
        .map(({ o, res }) => {
          const tip = normByRust
            ? `${o.label}: ${res.val.toFixed(1)} (M/s per 100 MiB/s Rust; raw ${res.k.rate.toFixed(1)} ${res.k.unit})`
            : `${o.label}: ${res.k.rate.toFixed(1)} ${res.k.unit} (${res.k.ms.toFixed(0)} ms)`;
          return `<div class="bar-track ${kCompact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(tip)}"><div class="bar-fill" style="width:${((res.val / maxForKernel) * 100).toFixed(1)}%;background:${o.color}"></div></div>`;
        })
        .join("");
      const v0 = kernelVal(primary);
      const valMain = normByRust
        ? v0
          ? `${v0.val.toFixed(1)} idx`
          : "—"
        : `${k0.rate.toFixed(1)} ${esc(k0.unit)}`;
      const valSub = normByRust
        ? `${k0.rate.toFixed(1)} ${esc(k0.unit)} · ${k0.ms.toFixed(0)} ms`
        : `${k0.ms.toFixed(0)} ms · ${k0.bin_kib} KiB`;
      microRows.push(`
        <div class="bar-row">
          <div class="row-name">${esc(kname)}${noiseTag(k0.spread_pct)}</div>
          <div class="overlay-stack">${bars}</div>
          <div class="row-val">${valMain}<small>${valSub}</small></div>
        </div>`);
    }

    $("kernelRows").innerHTML = rows.join("");
    const microDetails = $("microKernelsDetails");
    const microGrid = $("microKernelRows");
    const microCount = $("microKernelsCount");
    if (microDetails && microGrid) {
      if (microRows.length) {
        microDetails.hidden = false;
        microGrid.innerHTML = microRows.join("");
        if (microCount) microCount.textContent = `(${microRows.length} synthetic kernel${microRows.length === 1 ? "" : "s"})`;
      } else {
        microDetails.hidden = true;
        microGrid.innerHTML = "";
      }
    }
    renderIsaParityStrip();
  }

  function extractBinaryItems(prof) {
    const items = [];
    for (const app of prof.apps || []) {
      if (app.id === "omega_lexer") continue;
      if (app.build?.omega_bin_kib != null) {
        items.push({ id: `app:${app.id}`, name: app.name, cat: "app", kib: app.build.omega_bin_kib });
      }
    }
    if (prof.runtime?.lexer?.omega_bin_kib != null) {
      items.push({ id: "rt:omega_lexer", name: "omega_lexer", cat: "runtime", kib: prof.runtime.lexer.omega_bin_kib });
    }
    for (const k of prof.runtime?.kernels || []) {
      if (k.bin_kib != null) {
        items.push({ id: `rt:${k.name}`, name: k.name, cat: "runtime", kib: k.bin_kib });
      }
    }
    for (const w of prof.compile?.workloads || []) {
      if (w.status === "PASS" && w.bin_kib != null) {
        items.push({ id: `cmp:${w.name}`, name: w.name, cat: "compile", kib: w.bin_kib });
      }
    }
    return items;
  }

  function renderBinarySizes(host, overlays) {
    const primary = overlays[0];
    $("binProfileLabel").textContent = overlayTitleSummary(overlays);

    const allPrimaryItems = extractBinaryItems(primary.prof);
    const filteredItems = allPrimaryItems.filter((it) => !state.enabledBins || state.enabledBins.has(it.id));

    const histBox = $("binSizeHistory");
    const snapBox = $("binSizeRows");

    if (state.binView === "history") {
      renderOverlayLegend($("binLegend"), []);
      histBox.hidden = false;
      snapBox.hidden = true;
      if (!filteredItems.length) {
        histBox.innerHTML = `<div class="ts-empty">Select at least one binary in the Binaries filter above.</div>`;
        return;
      }
      const profHist = (host.history || []).filter((pt) => pt.profile === primary.id && pt.bin_kib);
      const seriesList = filteredItems.map((it, i) => ({
        label: it.name,
        color: it.cat === "app" ? "#8f6b29" : it.cat === "runtime" ? "#4a6b43" : colorForWorkload(it.name, i),
        points: profHist,
        fn: (pt) => pt.bin_kib?.[it.id] ?? null,
      }));
      mountSeriesChart(histBox, profHist, seriesList, " KiB", state.binScale === "log", { wide: true });
      return;
    }

    renderOverlayLegend($("binLegend"), overlays);
    histBox.hidden = true;
    snapBox.hidden = false;
    if (!filteredItems.length) {
      snapBox.innerHTML = `<div class="ts-empty" style="grid-column:1/-1">Select at least one binary in the Binaries filter above.</div>`;
      return;
    }

    const byOverlay = overlays.map((o) => new Map(extractBinaryItems(o.prof).map((it) => [it.id, it.kib])));
    const allKib = byOverlay.flatMap((m) => filteredItems.map((it) => m.get(it.id))).filter((v) => v != null);
    const maxKib = Math.max(1, ...allKib);
    const compact = overlays.length > 1;

    const widthPct = (kib) => {
      if (!kib || kib <= 0) return 0;
      if (state.binScale === "linear") return Math.max(2, (kib / maxKib) * 100);
      return Math.max(4, (Math.log(kib + 1) / Math.log(maxKib + 1)) * 100);
    };

    snapBox.innerHTML = filteredItems
      .map((item) => {
        const bars = overlays
          .map((o, idx) => {
            const kib = byOverlay[idx].get(item.id);
            if (kib == null) return "";
            return `<div class="bar-track ${compact ? "compact" : ""}" data-okey="${esc(o.key)}" title="${esc(o.label)} · ${esc(item.name)} (${item.cat}): ${fmtKib(kib)}"><div class="bar-fill" style="width:${widthPct(kib).toFixed(1)}%;background:${o.color}"></div></div>`;
          })
          .join("");
        return `
          <div class="bin-row">
            <div class="bin-name">
              <span class="cat-tag ${item.cat}">${esc(item.cat)}</span>
              <span class="row-name" title="${esc(item.name)}">${esc(item.name)}</span>
            </div>
            <div class="overlay-stack">${bars}</div>
            <div class="row-val">${fmtKib(item.kib)}</div>
          </div>`;
      })
      .join("");
  }

  function buildAppPinAnnotations(appPts, appId) {
    const anns = [];
    let prevRev = null;
    for (const pt of appPts) {
      const rev = pt.apps?.[appId]?.revision || pt.app_revisions?.[appId] || null;
      if (!rev) continue;
      if (prevRev != null && rev !== prevRev && pt.revision) {
        anns.push({
          revPrefix: pt.revision.slice(0, 7),
          label: `pin ${rev.slice(0, 7)}`,
          note: `${appId} pinned revision rolled ${prevRev.slice(0, 7)} → ${rev.slice(0, 7)}`,
        });
      }
      prevRev = rev;
    }
    return anns;
  }

  function ensureAppPrefById(appId) {
    if (!state.appPrefs[appId]) {
      state.appPrefs[appId] = { view: "snapshot", scale: "log", metric: "share", kernels: null };
    }
    return state.appPrefs[appId];
  }

  function getAppPref(app) {
    const pref = ensureAppPrefById(app.id);
    const allNames = (app.workloads || []).map((w) => w.name);
    if (!pref.kernels) {
      pref.kernels = new Set(allNames);
    }
    return pref;
  }

  function renderAppCardControls(app, pref, hasAnyComp, isOpen) {
    const allWls = app.workloads || [];
    const selCount = allWls.filter((w) => pref.kernels.has(w.name)).length;
    const kernelMenuHtml = allWls.length > 1
      ? `
        <details class="stage-menu app-kernel-menu" data-app-id="${esc(app.id)}"${isOpen ? " open" : ""}>
          <summary class="ctrl-btn compact-btn">Workloads (${selCount}/${allWls.length})</summary>
          <div class="stage-popover wide-pop right-pop">
            <div class="stage-pop-head">
              <span>${esc(app.name)} Workloads</span>
              <div class="stage-bulk">
                <button class="text-btn" data-card-preset="all" data-app-id="${esc(app.id)}" type="button">All</button>
                <span class="sep">/</span>
                <button class="text-btn" data-card-preset="none" data-app-id="${esc(app.id)}" type="button">None</button>
              </div>
            </div>
            <div class="stage-grid-8x1">
              ${allWls
                .map((w, idx) => {
                  const col = SERIES_PALETTE[idx % SERIES_PALETTE.length];
                  const chk = pref.kernels.has(w.name) ? " checked" : "";
                  return `<label class="stage-chk"><input type="checkbox" data-card-kernel="${esc(w.name)}" data-app-id="${esc(app.id)}"${chk} /><span class="swatch" style="background:${col}"></span><span>${esc(w.label)}</span></label>`;
                })
                .join("")}
            </div>
          </div>
        </details>`
      : "";
    const metricHtml = pref.view === "history" && hasAnyComp
      ? `
        <div class="mode-switch" role="group" aria-label="${esc(app.name)} history metric">
          <button class="mode-btn ${pref.metric === "share" ? "active" : ""}" data-card-metric="share" data-app-id="${esc(app.id)}" type="button">% of Comparator</button>
          <button class="mode-btn ${pref.metric === "rate" ? "active" : ""}" data-card-metric="rate" data-app-id="${esc(app.id)}" type="button">Throughput</button>
        </div>`
      : "";
    return `
      <div class="head-controls">
        ${kernelMenuHtml}
        ${metricHtml}
        <div class="mode-switch" role="group" aria-label="${esc(app.name)} scale mode">
          <button class="mode-btn ${pref.scale === "log" ? "active" : ""}" data-card-scale="log" data-app-id="${esc(app.id)}" type="button">Log</button>
          <button class="mode-btn ${pref.scale === "linear" ? "active" : ""}" data-card-scale="linear" data-app-id="${esc(app.id)}" type="button">Linear</button>
        </div>
        <div class="mode-switch" role="group" aria-label="${esc(app.name)} view mode">
          <button class="mode-btn ${pref.view === "snapshot" ? "active" : ""}" data-card-view="snapshot" data-app-id="${esc(app.id)}" type="button">Snapshot</button>
          <button class="mode-btn ${pref.view === "history" ? "active" : ""}" data-card-view="history" data-app-id="${esc(app.id)}" type="button">History</button>
        </div>
      </div>`;
  }

  function renderApps(host, overlays) {
    const primary = overlays[0];
    const apps = primary?.prof?.apps || [];
    const section = $("appSection");
    if (!apps.length) {
      section.hidden = true;
      return;
    }
    section.hidden = false;
    $("appProfileLabel").textContent = overlayTitleSummary(overlays);

    const openMenus = new Set(
      Array.from(document.querySelectorAll(".app-kernel-menu[open]")).map((el) => el.dataset.appId)
    );

    const cmpColor = "#6b7c8a";
    const profHist = (host.history || []).filter((pt) => pt.profile === primary.id);

    $("appGrid").innerHTML = apps
      .map((app, appIdx) => {
        const pref = getAppPref(app);
        const b = app.build || {};
        const kpiParts = [];
        const hasComp = Boolean(app.comparator);
        const hasAnyComp = (app.workloads || []).some((w) => w.rust_rate != null && w.rust_rate > 0);
        const revChip = app.revision
          ? `<span class="rev-pill" title="Pinned app revision ${esc(app.revision)}">@ ${esc(app.revision.slice(0, 7))}</span>`
          : "";
        if (b.omega_wall_s != null && b.rust_wall_s != null) {
          kpiParts.push(`<span>Build <b>${fmtSec(b.omega_wall_s)}</b> vs ${fmtSec(b.rust_wall_s)}</span>`);
        } else if (b.omega_wall_s != null) {
          const verb = app.kind === "proof" ? "Check" : "Build";
          kpiParts.push(`<span>${verb} <b>${fmtSec(b.omega_wall_s)}</b></span>`);
        }
        if (b.omega_bin_kib != null && b.rust_bin_kib != null) {
          const ratio = (b.rust_bin_kib / Math.max(b.omega_bin_kib, 0.1)).toFixed(1);
          const pair = fmtKibPair(b.omega_bin_kib, b.rust_bin_kib);
          kpiParts.push(`<span>Binary <b>${pair[0]}</b> vs ${pair[1]} (${ratio}× smaller)</span>`);
        } else if (b.omega_bin_kib != null) {
          kpiParts.push(`<span>Binary <b>${fmtKib(b.omega_bin_kib)}</b></span>`);
        }
        if (b.omega_rss_mib != null && b.rust_rss_mib != null) {
          kpiParts.push(`<span>RSS <b>${b.omega_rss_mib.toFixed(1)} MiB</b> vs ${b.rust_rss_mib.toFixed(1)} MiB</span>`);
        }

        const wlist = (app.workloads || []).filter((w) => pref.kernels.has(w.name));
        const cmpSuffix = hasComp ? ` <span class="panel-sub">vs ${esc(app.comparator)}</span>` : "";
        const controlsHtml = renderAppCardControls(app, pref, hasAnyComp, openMenus.has(app.id));

        if (pref.view === "history") {
          return `
            <div class="app-card">
              <div class="panel-head">
                <span class="app-title-group">
                  <span class="panel-title">${esc(app.name)}${revChip}${cmpSuffix}</span>
                  <span class="badge live">${esc(app.verify || "VERIFIED")}</span>
                </span>
                ${controlsHtml}
              </div>
              ${kpiParts.length ? `<div class="app-kpis">${kpiParts.join("")}</div>` : ""}
              <div id="appHistSlot_${appIdx}"></div>
            </div>`;
        }

        // Snapshot mode (also supports cross-host comparison overlays if another target has the same app!)
        const overlayApps = overlays
          .map((o) => ({ o, app: (o.prof.apps || []).find((a) => a.id === app.id) }))
          .filter((x) => x.app);

        const legendChips = [
          ...overlayApps.map((x) => `<span class="legend-chip"><span class="swatch" style="background:${x.o.color}"></span>${esc(x.o.label)}</span>`),
          ...(hasComp ? [`<span class="legend-chip"><span class="swatch" style="background:${cmpColor}"></span>${esc(app.comparator)}</span>`] : []),
        ].join("");

        const rowsHtml = wlist.length
          ? wlist
              .map((w) => {
                const hasRowComp = w.rust_rate != null && w.rust_rate > 0;
                const allRates = overlayApps.flatMap((x) => {
                  const mw = x.app.workloads?.find((k) => k.name === w.name);
                  return mw ? [mw.omega_rate || 0, mw.rust_rate || 0] : [];
                });
                const maxVal = Math.max(...allRates, 1);
                const pctWidth = (v) => {
                  if (!v || v <= 0) return 0;
                  if (pref.scale === "linear") return Math.max(2, (v / maxVal) * 100);
                  return Math.max(4, (Math.log(v + 1) / Math.log(maxVal + 1)) * 100);
                };
                const sharePct = hasRowComp ? ((w.omega_rate / w.rust_rate) * 100).toFixed(1) : null;
                const omBars = overlayApps
                  .map((x) => {
                    const mw = x.app.workloads?.find((k) => k.name === w.name);
                    if (!mw) return "";
                    const sp = mw.rust_rate > 0 ? ` (${((mw.omega_rate / mw.rust_rate) * 100).toFixed(1)}% of ${app.comparator})` : "";
                    return `<div class="bar-track compact" title="${esc(x.o.label)} · ${esc(w.label)}: ${mw.omega_rate.toFixed(1)} ${esc(mw.unit)} (${fmtMs(mw.omega_ms)})${sp}"><div class="bar-fill" style="width:${pctWidth(mw.omega_rate).toFixed(1)}%;background:${x.o.color}"></div></div>`;
                  })
                  .join("");
                const compBar = hasRowComp
                  ? `<div class="bar-track compact" title="${esc(app.comparator)} (${esc(primary.label)}) · ${esc(w.label)}: ${w.rust_rate.toFixed(1)} ${esc(w.unit)} (${fmtMs(w.rust_ms)})"><div class="bar-fill" style="width:${pctWidth(w.rust_rate).toFixed(1)}%;background:${cmpColor}"></div></div>`
                  : "";
                const subText = hasRowComp
                  ? `vs ${w.rust_rate.toFixed(1)} ${esc(w.unit)} · ${sharePct}%`
                  : `${fmtMs(w.omega_ms)} · ${esc(w.verify || "CHECKED")}`;
                return `
                  <div class="app-row">
                    <div class="app-row-name" title="${esc(w.label)}">${esc(w.label)}</div>
                    <div class="overlay-stack">
                      ${omBars}
                      ${compBar}
                    </div>
                    <div class="row-val">${w.omega_rate.toFixed(1)} ${esc(w.unit)}<small>${subText}</small></div>
                  </div>`;
              })
              .join("")
          : `<div class="ts-empty">Select at least one workload in the Workloads filter above.</div>`;

        return `
          <div class="app-card">
            <div class="panel-head">
              <span class="app-title-group">
                <span class="panel-title">${esc(app.name)}${revChip}${cmpSuffix}</span>
                <span class="badge live">${esc(app.verify || "VERIFIED")}</span>
              </span>
              ${controlsHtml}
            </div>
            <div class="app-legend">
              ${legendChips}
              <span class="panel-sub">${esc(app.summary || "")}</span>
            </div>
            ${kpiParts.length ? `<div class="app-kpis">${kpiParts.join("")}</div>` : ""}
            <div class="app-rows">${rowsHtml}</div>
          </div>`;
      })
      .join("");

    apps.forEach((app, appIdx) => {
      const pref = getAppPref(app);
      if (pref.view !== "history") return;
      const slot = $(`appHistSlot_${appIdx}`);
      if (!slot) return;
      const wlist = (app.workloads || []).filter((w) => pref.kernels.has(w.name));
      if (!wlist.length) {
        slot.innerHTML = `<div class="ts-empty">Select at least one workload in the Workloads filter above.</div>`;
        return;
      }
      const appPts = profHist.filter((pt) => pt.apps?.[app.id]);
      if (!appPts.length) {
        slot.innerHTML = `<div class="ts-empty">No historical points recorded for ${esc(app.name)} yet.</div>`;
        return;
      }
      const hasAnyComp = wlist.some((w) => w.rust_rate != null && w.rust_rate > 0);
      const isShare = pref.metric === "share" && hasAnyComp;
      const unit = isShare ? "%" : ` ${wlist[0]?.unit || "MiB/s"}`;
      const seriesList = wlist.map((w, idx) => ({
        label: w.label,
        color: SERIES_PALETTE[idx % SERIES_PALETTE.length],
        points: appPts,
        fn: (pt) => {
          const tup = pt.apps?.[app.id]?.workloads?.[w.name];
          if (!tup || tup[0] == null) return null;
          if (isShare) return tup[1] > 0 ? (tup[0] / tup[1]) * 100 : null;
          return tup[0];
        },
      }));
      const pinAnnotations = buildAppPinAnnotations(appPts, app.id);
      mountSeriesChart(slot, appPts, seriesList, unit, pref.scale === "log", {
        wide: true,
        annotations: pinAnnotations,
      });
    });
  }

  function niceTicks(maximumValue, logScale) {
    if (logScale) {
      const ticks = [0];
      let powerOfTen = 1;
      while (powerOfTen < maximumValue * 0.9) {
        ticks.push(powerOfTen);
        if (powerOfTen * 3 < maximumValue * 0.85 && ticks.length < 5) ticks.push(powerOfTen * 3);
        powerOfTen *= 10;
        if (ticks.length >= 6) break;
      }
      ticks.push(maximumValue);
      return ticks;
    }
    const rawStep = maximumValue / 3;
    const magnitude = Math.pow(10, Math.floor(Math.log10(Math.max(rawStep, 1e-6))));
    const normalizedStep = rawStep / magnitude;
    const step = (normalizedStep <= 1 ? 1 : normalizedStep <= 2 ? 2 : normalizedStep <= 5 ? 5 : 10) * magnitude;
    const ticks = [0];
    for (let tickValue = step; tickValue <= maximumValue * 1.01; tickValue += step) {
      ticks.push(tickValue);
      if (ticks.length >= 5) break;
    }
    return ticks;
  }

  // Interactive SVG time-series chart with hover crosshair, floating tooltip,
  // right-edge collision-avoided labels, and dashed reference line support.
  function mountSeriesChart(container, points, seriesList, unit, logScale, opts = {}) {
    const uniqueRevs = [];
    for (const pt of points) {
      if (!uniqueRevs.some((r) => r.revision === pt.revision && r.date === pt.date)) {
        uniqueRevs.push(pt);
      }
    }
    const allVals = seriesList.flatMap((s) => (s.points || points).map(s.fn).filter((v) => v != null && isFinite(v)));
    if (!uniqueRevs.length || !allVals.length) {
      container.innerHTML = `<div class="ts-empty">No historical data points available for this selection yet.</div>`;
      return;
    }

    const resolvedAnn = (opts.annotations || [])
      .map((a) => {
        const revIdx = uniqueRevs.findIndex((r) => r.revision && r.revision.startsWith(a.revPrefix));
        return revIdx >= 0 ? { ...a, revIdx } : null;
      })
      .filter(Boolean);
    const visibleAnn = resolvedAnn.filter((a) => !a.tooltipOnly);

    const w = opts.wide ? 920 : 540;
    const h = opts.wide ? 235 : 195;
    const pL = 62;
    const pR = opts.wide ? 128 : 94;
    const pT = visibleAnn.length ? 26 : 16;
    const pB = 30;
    const pw = w - pL - pR;
    const ph = h - pT - pB;

    const maxRaw = Math.max(...allVals, 1e-3) * 1.12;
    const logUnit = Math.max(maxRaw / 60, 0.05);
    const maxLog = Math.log(maxRaw / logUnit + 1);
    const mapY = (v) => {
      if (logScale) {
        const frac = v <= 0 ? 0 : Math.log(v / logUnit + 1) / maxLog;
        return pT + ph - Math.min(1, Math.max(0, frac)) * ph;
      }
      return pT + ph - (v / maxRaw) * ph;
    };

    const ticks = niceTicks(maxRaw, logScale);
    const grid = ticks
      .map((val) => {
        const y = mapY(val);
        const lbl = val === 0 ? "0" : fmtNumCompact(val);
        return `
          <line x1="${pL}" y1="${y.toFixed(1)}" x2="${w - pR}" y2="${y.toFixed(1)}" stroke="rgba(46,42,36,0.11)" stroke-dasharray="3 3"/>
          <text x="${pL - 7}" y="${(y + 3.5).toFixed(1)}" text-anchor="end" font-family="ui-monospace, monospace" font-size="10" fill="#8a7f70">${lbl}${esc(unit)}</text>`;
      })
      .join("");

    const xForIdx = (idx) => (uniqueRevs.length === 1 ? pL + pw / 2 : pL + (idx / (uniqueRevs.length - 1)) * pw);
    const xPos = (pt) => {
      const idx = uniqueRevs.findIndex((r) => r.revision === pt.revision && r.date === pt.date);
      return xForIdx(idx < 0 ? 0 : idx);
    };

    const maxLabels = opts.wide ? 9 : 5;
    const stepX = Math.max(1, Math.ceil(uniqueRevs.length / maxLabels));
    const xLabels = uniqueRevs
      .map((pt, idx) => {
        if (idx !== 0 && idx !== uniqueRevs.length - 1 && idx % stepX !== 0) return "";
        const x = xForIdx(idx);
        return `<text x="${x.toFixed(1)}" y="${h - 8}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="#8a7f70">${esc(pt.revision.slice(0, 7))} (${esc(pt.date.slice(5))})</text>`;
      })
      .join("");

    const endLabels = [];
    const seriesCoords = [];

    const drawn = seriesList
      .map((s, sIdx) => {
        const pts = (s.points || points)
          .map((pt) => {
            const v = s.fn(pt);
            if (v == null || !isFinite(v)) return null;
            const revIdx = uniqueRevs.findIndex((r) => r.revision === pt.revision && r.date === pt.date);
            const baseX = xForIdx(revIdx < 0 ? 0 : revIdx);
            const x = uniqueRevs.length === 1 ? baseX + (sIdx - (seriesList.length - 1) / 2) * 26 : baseX;
            const y = mapY(v);
            return { x, y, v, pt, revIdx };
          })
          .filter(Boolean);
        seriesCoords.push({ s, pts });
        if (!pts.length) return "";

        const d = pts.map((c, i) => `${i === 0 ? "M" : "L"}${c.x.toFixed(1)},${c.y.toFixed(1)}`).join(" ");
        const dashAttr = s.dashed ? ` stroke-dasharray="5 4" stroke-opacity="0.85"` : "";
        const dots = pts
          .map(
            (c) =>
              `<circle class="ts-dot" data-rev="${c.revIdx}" cx="${c.x.toFixed(1)}" cy="${c.y.toFixed(1)}" r="${s.dashed ? 3 : 3.6}" fill="${s.color}" stroke="#f8f4ea" stroke-width="1.4"/>`
          )
          .join("");

        const last = pts[pts.length - 1];
        endLabels.push({
          y: last.y,
          rawY: last.y,
          text: `${fmtNumCompact(last.v)}${unit}`,
          name: s.label,
          color: s.color,
        });

        return `${pts.length > 1 ? `<path d="${d}" fill="none" stroke="${s.color}" stroke-width="${s.dashed ? 1.7 : 2.1}" stroke-linecap="round"${dashAttr}/>` : ""}${dots}`;
      })
      .join("");

    // Collapse identical coincident end labels (e.g. 6 binaries at 32.3 KiB -> "32.3 KiB (×6)")
    // then apply vertical collision avoidance so right-edge labels never overlap.
    endLabels.sort((a, b) => a.y - b.y);
    const mergedLabels = [];
    for (const el of endLabels) {
      const prev = mergedLabels[mergedLabels.length - 1];
      if (prev && prev.baseText === el.text && Math.abs(prev.rawY - el.rawY) < 4) {
        prev.count += 1;
        prev.text = `${prev.baseText} (×${prev.count})`;
      } else {
        mergedLabels.push({ ...el, baseText: el.text, count: 1 });
      }
    }
    const minimumLabelGap = 12.5;
    for (let labelIndex = 1; labelIndex < mergedLabels.length; labelIndex++) {
      if (mergedLabels[labelIndex].y - mergedLabels[labelIndex - 1].y < minimumLabelGap) {
        mergedLabels[labelIndex].y = mergedLabels[labelIndex - 1].y + minimumLabelGap;
      }
    }
    for (let labelIndex = mergedLabels.length - 2; labelIndex >= 0; labelIndex--) {
      if (mergedLabels[labelIndex + 1].y > pT + ph + 4) {
        mergedLabels[labelIndex + 1].y = pT + ph + 4;
      }
      if (mergedLabels[labelIndex + 1].y - mergedLabels[labelIndex].y < minimumLabelGap) {
        mergedLabels[labelIndex].y = mergedLabels[labelIndex + 1].y - minimumLabelGap;
      }
    }

    const endLabelSvg = mergedLabels
      .map((el) => {
        const xTxt = w - pR + 8;
        return `<text x="${xTxt.toFixed(1)}" y="${(el.y + 3.5).toFixed(1)}" font-family="ui-monospace, monospace" font-size="9.5" font-weight="600" fill="${el.color}">${esc(el.text)}</text>`;
      })
      .join("");

    const legend = seriesList
      .map(
        (s) =>
          `<span class="legend-chip ${s.dashed ? "dashed" : ""}"><span class="swatch" style="background:${s.color}"></span>${esc(s.label)}</span>`
      )
      .join("");

    const annPositions = visibleAnn
      .map((a) => ({ ...a, x: xForIdx(a.revIdx), labelX: xForIdx(a.revIdx) }))
      .sort((a, b) => a.x - b.x);
    const minimumAnnotationGap = 96;
    for (let annotationIndex = 1; annotationIndex < annPositions.length; annotationIndex++) {
      if (annPositions[annotationIndex].labelX - annPositions[annotationIndex - 1].labelX < minimumAnnotationGap) {
        const midpoint = (annPositions[annotationIndex - 1].labelX + annPositions[annotationIndex].labelX) / 2;
        annPositions[annotationIndex - 1].labelX = Math.max(pL + 40, midpoint - minimumAnnotationGap / 2);
        annPositions[annotationIndex].labelX = Math.min(w - pR - 40, midpoint + minimumAnnotationGap / 2);
      }
    }
    const annotationSvg = annPositions
      .map(
        (a) => `
          <g class="ts-ann">
            <title>${esc(a.note)}</title>
            <line x1="${a.x.toFixed(1)}" y1="${pT}" x2="${a.x.toFixed(1)}" y2="${pT + ph}" stroke="rgba(143,107,41,0.45)" stroke-dasharray="3 3"/>
            <text x="${a.labelX.toFixed(1)}" y="${(pT - 7).toFixed(1)}" text-anchor="middle" font-family="ui-monospace, monospace" font-size="8.5" font-weight="600" fill="#8f6b29">${esc(a.label)}</text>
          </g>`
      )
      .join("");

    const singleNote =
      uniqueRevs.length === 1
        ? `<div class="ts-note">1 commit recorded on this host — trend lines connect automatically at 2+ commits.</div>`
        : visibleAnn.length
          ? `<div class="ts-note">Methodology markers: ${visibleAnn.map((a) => esc(a.label)).join(" · ")} — hover a marked commit for details.</div>`
          : "";

    container.innerHTML = `
      <div class="hist-legend">${legend}</div>
      <div class="ts-wrap">
        <svg class="ts-svg" viewBox="0 0 ${w} ${h}">
          ${grid}
          ${annotationSvg}
          ${xLabels}
          <line class="ts-crosshair" x1="0" y1="${pT}" x2="0" y2="${pT + ph}" stroke="rgba(46,42,36,0.3)" stroke-dasharray="2 2" visibility="hidden"/>
          ${drawn}
          ${endLabelSvg}
          <rect class="ts-hit" x="${pL}" y="${pT}" width="${pw}" height="${ph}" fill="transparent" style="cursor:crosshair"/>
        </svg>
      </div>
      ${singleNote}`;

    const svg = container.querySelector(".ts-svg");
    const crosshair = svg.querySelector(".ts-crosshair");
    const hit = svg.querySelector(".ts-hit");
    const tooltip = $("chartTooltip");

    const showAt = (e) => {
      const rect = svg.getBoundingClientRect();
      const svgX = ((e.clientX - rect.left) / rect.width) * w;
      let nearestRevisionIndex = 0;
      let nearestDistance = Infinity;
      for (let revisionIndex = 0; revisionIndex < uniqueRevs.length; revisionIndex++) {
        const distance = Math.abs(xForIdx(revisionIndex) - svgX);
        if (distance < nearestDistance) {
          nearestDistance = distance;
          nearestRevisionIndex = revisionIndex;
        }
      }
      const crosshairX = xForIdx(nearestRevisionIndex);
      crosshair.setAttribute("x1", crosshairX.toFixed(1));
      crosshair.setAttribute("x2", crosshairX.toFixed(1));
      crosshair.setAttribute("visibility", "visible");

      svg.querySelectorAll(".ts-dot").forEach((dot) => {
        dot.setAttribute("r", Number(dot.dataset.rev) === nearestRevisionIndex ? "5.2" : "3.4");
      });

      const rev = uniqueRevs[nearestRevisionIndex];
      const rows = [];
      for (const sc of seriesCoords) {
        const hitPt = sc.pts.find((p) => p.revIdx === nearestRevisionIndex);
        if (hitPt) rows.push({ label: sc.s.label, color: sc.s.color, v: hitPt.v, dashed: sc.s.dashed });
      }
      rows.sort((a, b) => b.v - a.v);

      const hitAnn = resolvedAnn.find((a) => a.revIdx === nearestRevisionIndex);
      const annHtml = hitAnn ? `<div class="tt-note">${esc(hitAnn.note)}</div>` : "";

      tooltip.innerHTML = `
        <div class="tt-head"><span>${esc(rev.revision.slice(0, 10))}</span><span>${esc(rev.date)}</span></div>
        ${rows
          .map(
            (r) => `
            <div class="tt-row">
              <span class="tt-label"><span class="swatch" style="background:${r.color}"></span>${esc(r.label)}</span>
              <span class="tt-val">${fmtNumCompact(r.v)}${esc(unit)}</span>
            </div>`
          )
          .join("")}${annHtml}`;
      tooltip.hidden = false;
      const ttRect = tooltip.getBoundingClientRect();
      let left = e.clientX + 14;
      let top = e.clientY - 14;
      if (left + ttRect.width > window.innerWidth - 10) left = e.clientX - ttRect.width - 14;
      if (top + ttRect.height > window.innerHeight - 10) top = window.innerHeight - ttRect.height - 10;
      if (top < 10) top = 10;
      tooltip.style.left = `${left}px`;
      tooltip.style.top = `${top}px`;
    };

    const hideTip = () => {
      crosshair.setAttribute("visibility", "hidden");
      svg.querySelectorAll(".ts-dot").forEach((dot) => dot.setAttribute("r", "3.6"));
      tooltip.hidden = true;
    };

    hit.addEventListener("pointermove", showAt);
    hit.addEventListener("pointerleave", hideTip);
  }

  function renderCompileHistory(host) {
    const box = $("compileHistChart");
    if (!host) {
      box.innerHTML = "";
      return;
    }
    const overlays = activeOverlayEntries(host);
    const primary = overlays[0];
    const profHist = (host.history || []).filter((pt) => pt.profile === primary.id);
    if (!profHist.length) {
      box.innerHTML = `<div class="ts-empty">No compile history recorded yet.</div>`;
      return;
    }

    if (state.chistMetric === "build") {
      const series = overlays.map((o) => ({
        label: `${o.label} · build`,
        color: o.color,
        points: (o.host.history || []).filter((pt) => pt.profile === o.id),
        fn: (pt) => pt.build_wall_s,
      }));
      const allPts = series.flatMap((s) => s.points);
      mountSeriesChart(box, allPts, series, " s", state.chistScale === "log");
      return;
    }

    const selected = Array.from(state.enabledCompileHist);
    if (!selected.length) {
      box.innerHTML = `<div class="ts-empty">Select at least one workload in the Workloads filter above.</div>`;
      return;
    }

    if (state.chistMetric === "rss") {
      const series = selected.map((wn, i) => ({
        label: wn,
        color: colorForWorkload(wn, i),
        points: profHist,
        fn: (pt) => pt.rss_mib?.[wn] ?? null,
      }));
      mountSeriesChart(box, profHist, series, " MiB", state.chistScale === "log");
      return;
    }

    // Wall time (seconds)
    const series = selected.map((wn, i) => ({
      label: wn,
      color: colorForWorkload(wn, i),
      points: profHist,
      fn: (pt) => {
        const ms = pt.wall_ms?.[wn] ?? pt[`${wn}_ms`];
        return ms != null ? ms / 1000.0 : null;
      },
    }));
    mountSeriesChart(box, profHist, series, " s", state.chistScale === "log");
  }

  function renderRuntimeHistory(host) {
    const box = $("runtimeHistChart");
    if (!host) {
      box.innerHTML = "";
      return;
    }
    const primary = activeOverlayEntries(host)[0];
    const profHist = (host.history || []).filter((pt) => pt.profile === primary.id);
    if (!profHist.length) {
      box.innerHTML = `<div class="ts-empty">No runtime history recorded yet.</div>`;
      return;
    }

    const chosen = RUNTIME_ITEMS.filter((r) => state.enabledRuntimeHist.has(r.key));
    if (!chosen.length) {
      box.innerHTML = `<div class="ts-empty">Select at least one kernel in the Kernels filter above.</div>`;
      return;
    }

    const units = new Set(chosen.map((c) => c.unit));
    const unit = units.size === 1 ? ` ${chosen[0].unit}` : "";

    const series = chosen.map((item) => ({
      label: units.size > 1 ? `${item.label} (${item.unit})` : item.label,
      color: item.color,
      points: profHist,
      fn: (pt) => pt.runtime_rates?.[item.key] ?? pt[item.legacyKey] ?? null,
    }));

    // Plot Rust Psi 00 as a dashed comparator reference when omega_lexer is selected
    if (state.enabledRuntimeHist.has("omega_lexer") && profHist.some((pt) => (pt.runtime_rates?.rust_psi00_lexer ?? pt.rust_lexer_mibs) != null)) {
      series.push({
        label: units.size > 1 ? "Rust Psi 00 (MiB/s)" : "Rust Psi 00 (ref)",
        color: "#6b7c8a",
        dashed: true,
        points: profHist,
        fn: (pt) => pt.runtime_rates?.rust_psi00_lexer ?? pt.rust_lexer_mibs ?? null,
      });
    }

    mountSeriesChart(box, profHist, series, unit, state.rhistScale === "log");
  }

  function renderRawTables(host, prof) {
    const passing = (prof.compile?.workloads || []).filter((w) => w.status === "PASS");

    const hasOverhead = passing.some((w) => w.build_dep_stages || w.overhead_stages);
    const hasSpread = passing.some((w) => w.wall_spread_pct != null);

    const psiRows = passing
      .map((w) => {
        const s = w.psi_stages || {};
        const ov = effectiveBuildDepMap(w) || {};
        const ovTotal = Object.values(ov).reduce((a, b) => a + (b || 0), 0);
        const cells = PSI_STAGES.map((st) => `<td class="num">${fmtMs(s[st.key])}</td>`).join("");
        const spreadCell = hasSpread
          ? `<td class="num">${w.wall_spread_pct != null ? `${w.wall_spread_pct.toFixed(1)}%` : "—"}</td>`
          : "";
        return `<tr><td>${esc(w.name)}</td><td class="num">${fmtMs(w.wall_ms)}</td>${spreadCell}<td class="num">${fmtMs(ovTotal)}</td><td class="num">${fmtRss(w.rss_mib)}</td><td class="num">${fmtKib(w.bin_kib)}</td>${cells}</tr>`;
      })
      .join("");

    const ovRows = hasOverhead
      ? passing
          .map((w) => {
            const ov = effectiveBuildDepMap(w) || {};
            const cells = BUILD_DEP_STAGES.map((st) => `<td class="num">${fmtMs(ov[st.key])}</td>`).join("");
            const accessPlans = w.sub_stages?.psi04_access_plans;
            return `<tr><td>${esc(w.name)}</td>${cells}<td class="num">${fmtMs(accessPlans)}</td></tr>`;
          })
          .join("")
      : "";

    const natRows = passing
      .map((w) => {
        const s = w.native_stages;
        const cells = NATIVE_STAGES.map((st) => `<td class="num">${s ? fmtMs(s[st.key]) : "—"}</td>`).join("");
        return `<tr><td>${esc(w.name)}</td>${cells}</tr>`;
      })
      .join("");

    const appRows = (prof.apps || [])
      .flatMap((app) =>
        (app.workloads || []).map((w) => {
          const hasCmp = w.rust_rate != null && w.rust_rate > 0;
          const pct = hasCmp ? `${((w.omega_rate / w.rust_rate) * 100).toFixed(1)}%` : "—";
          const cmpCell = hasCmp ? `${w.rust_rate.toFixed(1)} ${esc(w.unit)}` : "—";
          const cmpMsCell = w.rust_ms != null ? fmtMs(w.rust_ms) : "—";
          return `<tr><td>${esc(app.name)}</td><td>${esc(w.label)}</td><td class="num">${w.omega_rate.toFixed(1)} ${esc(w.unit)}</td><td class="num">${cmpCell}</td><td class="num">${pct}</td><td class="num">${fmtMs(w.omega_ms)}</td><td class="num">${cmpMsCell}</td></tr>`;
        })
      )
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
          <td class="num">${fmtRss(r.peak_rss_mib)}</td>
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
              <th>Psi Stages</th><th class="num">Wall</th>${hasSpread ? `<th class="num">Spread</th>` : ""}<th class="num">Build &amp; Deps</th><th class="num">RSS</th><th class="num">Binary</th>
              ${PSI_STAGES.map((st) => `<th class="num">${esc(st.label)}</th>`).join("")}
            </tr>
          </thead>
          <tbody>${psiRows}</tbody>
        </table>
      </div>
      ${
        ovRows
          ? `<div class="table-wrap">
              <table class="raw-table">
                <thead>
                  <tr>
                    <th>Build &amp; Dependencies</th>
                    ${BUILD_DEP_STAGES.map((st) => `<th class="num">${esc(st.label)}</th>`).join("")}
                    <th class="num">Psi 04 access plans</th>
                  </tr>
                </thead>
                <tbody>${ovRows}</tbody>
              </table>
            </div>`
          : ""
      }
      <div class="table-wrap">
        <table class="raw-table">
          <thead>
            <tr>
              <th>Native Lowering</th>
              ${NATIVE_STAGES.map((st) => `<th class="num">${esc(st.label)}</th>`).join("")}
            </tr>
          </thead>
          <tbody>${natRows}</tbody>
        </table>
      </div>
      ${
        appRows
          ? `<div class="table-wrap">
              <table class="raw-table">
                <thead>
                  <tr>
                    <th>App</th><th>Workload</th><th class="num">Omega</th><th class="num">Comparator</th><th class="num">Ratio</th><th class="num">Omega ms</th><th class="num">Comparator ms</th>
                  </tr>
                </thead>
                <tbody>${appRows}</tbody>
              </table>
            </div>`
          : ""
      }
      <div class="table-wrap">
        <table class="raw-table">
          <thead>
            <tr>
              <th>Date</th><th>Commit</th><th>Profile</th><th class="num">Build</th><th class="num">Peak RSS</th>
              <th class="num">floor</th><th class="num">compiler_snapshot</th><th class="num">numerical</th><th class="num">filesystem</th><th class="num">omega_lexer</th>
            </tr>
          </thead>
          <tbody>${hRows}</tbody>
        </table>
      </div>`;
  }

  init();
})();
