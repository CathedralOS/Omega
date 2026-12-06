(() => {
  const PROFILES = [
    { id: "omega-in-rust", name: "Ω in Rust", color: "#4a6b43", priority: "Baseline" },
    { id: "omega-in-omega-rust", name: "Ω in [Ω in Rust]", color: "#587082", priority: "Compile" },
    { id: "omega-in-omega-epsilon", name: "Ω in [Ω in Epsilon]", color: "#7d647c", priority: "Compile" },
    { id: "omega-in-omega-omega-rust", name: "Ω in [Ω in [Ω in Rust]]", color: "#a65d53", priority: "Secondary" },
    { id: "omega-in-omega-omega-epsilon", name: "Ω in [Ω in [Ω in Epsilon]]", color: "#8f6b29", priority: "Target", target: true },
  ];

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

  const COMPILE_HIST_OPTS = [
    { key: "build_wall_s", label: "Compiler itself (build)", unit: "s", color: "#587082", scale: 1 },
    { key: "all_workloads", label: "All workloads (log)", unit: "s", color: "#4a6b43", scale: 0.001 },
    { key: "filesystem_ms", label: "filesystem", unit: "s", color: "#b5695f", scale: 0.001 },
    { key: "codegen_heavy_ms", label: "codegen_heavy", unit: "s", color: "#8f5a6d", scale: 0.001 },
    { key: "numerical_ms", label: "numerical", unit: "s", color: "#c28c68", scale: 0.001 },
    { key: "proof_heavy_ms", label: "proof_heavy", unit: "s", color: "#7d647c", scale: 0.001 },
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

  const ALL_STAGES = [
    ...PSI_STAGES.map((s) => ({ ...s, group: "Psi", fullLabel: `Psi ${s.label}` })),
    ...NATIVE_STAGES.map((s) => ({ ...s, group: "Native Lowering", fullLabel: `Native ${s.label}` })),
  ];

  const state = {
    targets: [],
    machines: {},
    selectedTarget: null,
    selectedMachine: null,
    selectedProfile: "omega-in-rust",
    compareOverlays: new Set(),
    psiMode: "log",
    nativeMode: "log",
    diveStage: "psi00_lex",
    diveScale: "linear",
    binScale: "linear",
    appScale: "log",
    enabledPsi: new Set(PSI_STAGES.map((s) => s.key)),
    enabledNative: new Set(NATIVE_STAGES.map((s) => s.key)),
    compileHistKey: "build_wall_s",
    runtimeHistKey: "lexer_mibs",
  };

  let dragToggle = null; // { panel: "psi" | "native", lastKey: string, lastCol: number, lastRow: number }
  let suppressOutsideClose = false;

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const fmtMs = (ms) => {
    if (ms == null) return "—";
    if (ms >= 1000) return `${(ms / 1000).toFixed(2)} s`;
    if (ms >= 100) return `${ms.toFixed(0)} ms`;
    return `${ms.toFixed(1)} ms`;
  };
  const fmtSec = (s) => (s == null ? "—" : s >= 60 ? `${Math.floor(s / 60)}m ${Math.round(s % 60)}s` : `${s.toFixed(1)} s`);
  const fmtRss = (mib) => (mib == null ? "—" : mib >= 1024 ? `${(mib / 1024).toFixed(2)} GiB` : `${mib.toFixed(0)} MiB`);
  const fmtKib = (kib) => (kib == null ? "—" : kib >= 1024 ? `${(kib / 1024).toFixed(2)} MiB` : `${kib.toFixed(1)} KiB`);
  // Format a paired comparison using one consistent unit across both values.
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
  // Choose one shared display scale & unit suffix across all workloads for a stage's throughput.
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
    initStageDiveSelect();
    buildStageDropdown("psi", PSI_STAGES, $("psiStageGrid"));
    buildStageDropdown("native", NATIVE_STAGES, $("nativeStageGrid"));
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

  function initStageDiveSelect() {
    const psiOpts = PSI_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>Psi ${esc(s.label)}</option>`
    ).join("");
    const natOpts = NATIVE_STAGES.map(
      (s) => `<option value="${esc(s.key)}" ${s.key === state.diveStage ? "selected" : ""}>Native ${esc(s.label)}</option>`
    ).join("");
    $("stageDiveSelect").innerHTML = `<optgroup label="Psi Pipeline">${psiOpts}</optgroup><optgroup label="Native Lowering">${natOpts}</optgroup>`;
  }

  // Build dropdown stage lists once so click-and-drag across items/columns stays uninterrupted.
  function buildStageDropdown(panel, stages, container) {
    const rowsPerCol = 8;
    container.innerHTML = stages
      .map((st, idx) => {
        const col = Math.floor(idx / rowsPerCol);
        const row = idx % rowsPerCol;
        return `
        <div class="stage-opt" data-panel="${panel}" data-stage="${esc(st.key)}" data-idx="${idx}" data-col="${col}" data-row="${row}" role="checkbox" aria-checked="true" tabindex="0">
          <span class="stage-check" aria-hidden="true">✓</span>
          <span class="swatch" style="background:${st.color}"></span>
          <span>${esc(st.label)}</span>
        </div>`;
      })
      .join("");

    container.querySelectorAll(".stage-opt").forEach((el) => {
      el.addEventListener("pointerdown", (e) => {
        if (e.button !== 0) return;
        e.preventDefault();
        const key = el.dataset.stage;
        const col = Number(el.dataset.col);
        const row = Number(el.dataset.row);
        dragToggle = { panel, lastKey: key, lastCol: col, lastRow: row };
        document.body.classList.add("stage-dragging");
        toggleStageSilent(panel, key);
        flushStageChange(panel);
      });

      el.addEventListener("keydown", (e) => {
        if (e.key === " " || e.key === "Enter") {
          e.preventDefault();
          toggleStageSilent(panel, el.dataset.stage);
          flushStageChange(panel);
        }
      });
    });
  }

  function toggleStageSilent(panel, key) {
    const set = panel === "psi" ? state.enabledPsi : state.enabledNative;
    if (set.has(key)) set.delete(key);
    else set.add(key);
  }

  function flushStageChange(panel) {
    syncStageDropdownUI(panel);
    const host = currentHost();
    if (host) renderFusedPipeline(activeProfileList(host));
  }

  // Hit-test pointer against stage grid rects so dragging works smoothly across
  // column gaps (col 2 <-> col 1), stays active when mousing outside the popover,
  // and toggles any stage again when dragging back over it.
  function handleStageDragMove(e) {
    if (!dragToggle) return;
    if ((e.buttons & 1) === 0) {
      endStageDrag();
      return;
    }
    const { panel } = dragToggle;
    const grid = $(panel === "psi" ? "psiStageGrid" : "nativeStageGrid");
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

    const opts = Array.from(grid.querySelectorAll(".stage-opt"));
    if (!opts.length) return;

    const cx = Math.min(Math.max(e.clientX, gridRect.left), gridRect.right);
    const cy = Math.min(Math.max(e.clientY, gridRect.top), gridRect.bottom);
    let best = null;
    let bestDist = Infinity;
    for (const el of opts) {
      const r = el.getBoundingClientRect();
      const dx = cx < r.left ? r.left - cx : cx > r.right ? cx - r.right : 0;
      const dy = cy < r.top ? r.top - cy : cy > r.bottom ? cy - r.bottom : 0;
      const d = dx * dx + dy * dy;
      if (d < bestDist) {
        bestDist = d;
        best = el;
      }
    }
    if (!best) return;

    const curKey = best.dataset.stage;
    if (curKey === dragToggle.lastKey) return;

    const curCol = Number(best.dataset.col);
    const curRow = Number(best.dataset.row);
    const stages = panel === "psi" ? PSI_STAGES : NATIVE_STAGES;
    const rowsPerCol = 8;

    if (curCol === dragToggle.lastCol && Math.abs(curRow - dragToggle.lastRow) > 1) {
      const step = curRow > dragToggle.lastRow ? 1 : -1;
      for (let r = dragToggle.lastRow + step; r !== curRow + step; r += step) {
        const idx = curCol * rowsPerCol + r;
        if (idx >= 0 && idx < stages.length) {
          toggleStageSilent(panel, stages[idx].key);
        }
      }
    } else {
      toggleStageSilent(panel, curKey);
    }

    dragToggle.lastKey = curKey;
    dragToggle.lastCol = curCol;
    dragToggle.lastRow = curRow;
    flushStageChange(panel);
  }

  function endStageDrag() {
    if (!dragToggle) return;
    dragToggle = null;
    document.body.classList.remove("stage-dragging");
    suppressOutsideClose = true;
    setTimeout(() => { suppressOutsideClose = false; }, 0);
  }

  function syncStageDropdownUI(panel) {
    const isPsi = panel === "psi";
    const set = isPsi ? state.enabledPsi : state.enabledNative;
    const stages = isPsi ? PSI_STAGES : NATIVE_STAGES;
    const grid = $(isPsi ? "psiStageGrid" : "nativeStageGrid");
    const summary = $(isPsi ? "psiStageSummary" : "nativeStageSummary");

    summary.textContent = `Stages (${set.size}/${stages.length})`;
    grid.querySelectorAll(".stage-opt").forEach((el) => {
      const on = set.has(el.dataset.stage);
      el.classList.toggle("off", !on);
      el.setAttribute("aria-checked", on ? "true" : "false");
    });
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
    window.addEventListener("pointermove", handleStageDragMove);
    window.addEventListener("pointerup", endStageDrag);
    window.addEventListener("pointercancel", endStageDrag);
    window.addEventListener("blur", endStageDrag);

    $("machineSelect").addEventListener("change", (e) => {
      state.selectedMachine = e.target.value;
      updateHash();
      renderDashboard();
    });

    document.querySelectorAll(".mode-btn[data-panel]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const panel = btn.dataset.panel;
        const mode = btn.dataset.mode;
        if (panel === "psi") state.psiMode = mode;
        else state.nativeMode = mode;
        document.querySelectorAll(`.mode-btn[data-panel="${panel}"]`).forEach((b) => {
          b.classList.toggle("active", b.dataset.mode === mode);
        });
        const host = currentHost();
        if (host) renderFusedPipeline(activeProfileList(host));
      });
    });

    document.querySelectorAll(".mode-btn[data-dive-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.diveScale = btn.dataset.diveScale;
        document.querySelectorAll(".mode-btn[data-dive-scale]").forEach((b) => {
          b.classList.toggle("active", b.dataset.diveScale === state.diveScale);
        });
        const host = currentHost();
        if (host) renderStageDive(activeProfileList(host));
      });
    });

    $("stageDiveSelect").addEventListener("change", (e) => {
      state.diveStage = e.target.value;
      const host = currentHost();
      if (host) renderStageDive(activeProfileList(host));
    });

    // Clicking any stage segment in the Fused Pipeline jumps Stage Deep Dive to that stage.
    $("fusedPipelineRows").addEventListener("click", (e) => {
      const seg = e.target.closest(".seg[data-stage]");
      if (!seg) return;
      state.diveStage = seg.dataset.stage;
      $("stageDiveSelect").value = state.diveStage;
      const host = currentHost();
      if (host) renderStageDive(activeProfileList(host));
    });

    document.querySelectorAll(".mode-btn[data-bin-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.binScale = btn.dataset.binScale;
        document.querySelectorAll(".mode-btn[data-bin-scale]").forEach((b) => {
          b.classList.toggle("active", b.dataset.binScale === state.binScale);
        });
        const host = currentHost();
        if (host) renderBinarySizes(activeProfileList(host));
      });
    });

    document.querySelectorAll(".mode-btn[data-app-scale]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.appScale = btn.dataset.appScale;
        document.querySelectorAll(".mode-btn[data-app-scale]").forEach((b) => {
          b.classList.toggle("active", b.dataset.appScale === state.appScale);
        });
        const host = currentHost();
        if (host) {
          const active = host.profiles.find((p) => p.id === state.selectedProfile) || host.profiles[0];
          renderApps(active);
        }
      });
    });

    $("psiAll").addEventListener("click", () => {
      state.enabledPsi = new Set(PSI_STAGES.map((s) => s.key));
      syncStageDropdownUI("psi");
      const host = currentHost();
      if (host) renderFusedPipeline(activeProfileList(host));
    });
    $("psiNone").addEventListener("click", () => {
      state.enabledPsi = new Set();
      syncStageDropdownUI("psi");
      const host = currentHost();
      if (host) renderFusedPipeline(activeProfileList(host));
    });
    $("nativeAll").addEventListener("click", () => {
      state.enabledNative = new Set(NATIVE_STAGES.map((s) => s.key));
      syncStageDropdownUI("native");
      const host = currentHost();
      if (host) renderFusedPipeline(activeProfileList(host));
    });
    $("nativeNone").addEventListener("click", () => {
      state.enabledNative = new Set();
      syncStageDropdownUI("native");
      const host = currentHost();
      if (host) renderFusedPipeline(activeProfileList(host));
    });

    $("compileHistSelect").addEventListener("change", (e) => {
      state.compileHistKey = e.target.value;
      renderHistory(currentHost());
    });
    $("runtimeHistSelect").addEventListener("change", (e) => {
      state.runtimeHistKey = e.target.value;
      renderHistory(currentHost());
    });

    // Close dropdown popovers on outside click (but never right after releasing a drag).
    document.addEventListener("click", (e) => {
      if (suppressOutsideClose) return;
      for (const id of ["compareMenu", "psiStageMenu", "nativeStageMenu"]) {
        const menu = $(id);
        if (menu && menu.open && !menu.contains(e.target)) menu.open = false;
      }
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

    syncStageDropdownUI("psi");
    syncStageDropdownUI("native");

    renderProfiles(host, active, overlayProfiles);
    renderStats(active);
    renderFusedPipeline(overlayProfiles);
    renderStageDive(overlayProfiles);
    renderRuntime(overlayProfiles);
    renderBinarySizes(overlayProfiles);
    renderApps(active);
    renderHistory(host);
    renderRawTables(host, active);
  }

  function renderProfiles(host, active, overlayProfiles) {
    const grid = $("profileGrid");
    const legendParts = overlayProfiles.map((p) => profSpec(p.id).name);
    $("overlayLegend").textContent = legendParts.length > 1 ? `Overlaying: ${legendParts.join(" vs ")}` : "";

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

  function renderStats(prof) {
    const passing = (prof.compile?.workloads || []).filter((w) => w.status === "PASS" && w.wall_ms != null);
    const minW = passing.length ? Math.min(...passing.map((w) => w.wall_ms)) : null;
    const maxW = passing.length ? Math.max(...passing.map((w) => w.wall_ms)) : null;
    const rssVals = passing.map((w) => w.rss_mib).filter((v) => v != null);
    const minRss = rssVals.length ? Math.min(...rssVals) : null;
    const maxRss = rssVals.length ? Math.max(...rssVals) : null;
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
        <div class="stat-label">Peak Compile RSS</div>
        <div class="stat-val">${fmtRss(maxRss)}</div>
        <div class="stat-sub">${fmtRss(minRss)} – ${fmtRss(maxRss)}</div>
      </div>
      <div class="stat-card">
        <div class="stat-label">Runtime Suite</div>
        <div class="stat-val sage">${prof.runtime ? `${prof.runtime.passed} / ${prof.runtime.total}` : "—"}</div>
        <div class="stat-sub">native/Psi AGREE · ${liveTargets}/${state.targets.length} targets</div>
      </div>`;
  }

  function buildStageSideMetrics(profs, passingNames, field, stages, enabledSet) {
    const activeStages = stages.filter((st) => enabledSet.has(st.key));
    const sumSelected = (stageMap) => {
      if (!stageMap) return null;
      return activeStages.reduce((acc, st) => acc + (stageMap[st.key] || 0), 0);
    };
    const allTotals = profs.flatMap((p) =>
      passingNames
        .map((n) => sumSelected(p.compile?.workloads?.find((w) => w.name === n)?.[field]))
        .filter((v) => v != null)
    );
    const maxTotal = Math.max(...allTotals, 0);
    const logUnit = Math.max(maxTotal / 50, 0.05);
    const maxLog = maxTotal > 0 ? Math.log(maxTotal / logUnit + 1) : 1;
    return { activeStages, sumSelected, maxTotal, logUnit, maxLog };
  }

  function renderSideBarsHtml(profs, wname, field, prefix, mode, metrics) {
    const primary = profs[0];
    const w0 = primary.compile?.workloads?.find((x) => x.name === wname);
    const map0 = w0?.[field];
    const compact = profs.length > 1;

    if (!map0) {
      return {
        barsHtml: `<div class="stacked-track"><span class="track-na">check-only</span></div>`,
        valHtml: "—",
      };
    }

    const bars = profs
      .map((p) => {
        const w = p.compile?.workloads?.find((x) => x.name === wname);
        const stMap = w?.[field];
        if (!stMap) {
          return `<div class="stacked-track ${compact ? "compact" : ""}"><span class="track-na">check-only</span></div>`;
        }
        const total = metrics.sumSelected(stMap);
        if (!total || total <= 0) {
          return `<div class="stacked-track ${compact ? "compact" : ""}"></div>`;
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
            return `<div class="seg" data-stage="${esc(st.key)}" style="width:${share.toFixed(2)}%;background:${st.color}" title="${esc(profSpec(p.id).name)} · ${esc(prefix)} ${esc(st.label)}: ${fmtMs(val)} (${share.toFixed(1)}%) — click to inspect"></div>`;
          })
          .join("");

        return `<div class="stacked-track ${compact ? "compact" : ""}"><div class="stacked-bar" style="width:${barWidthPct.toFixed(1)}%">${segs}</div></div>`;
      })
      .join("");

    return {
      barsHtml: `<div class="overlay-stack">${bars}</div>`,
      valHtml: fmtMs(metrics.sumSelected(map0)),
    };
  }

  function renderFusedPipeline(profs) {
    const primary = profs[0];
    $("pipelineProfileLabel").textContent = profs.map((p) => profSpec(p.id).name).join(" vs ");

    const passingNames = (primary.compile?.workloads || [])
      .filter((w) => w.status === "PASS" && w.wall_ms != null)
      .map((w) => w.name);

    const psiMetrics = buildStageSideMetrics(profs, passingNames, "psi_stages", PSI_STAGES, state.enabledPsi);
    const natMetrics = buildStageSideMetrics(profs, passingNames, "native_stages", NATIVE_STAGES, state.enabledNative);

    $("fusedPipelineRows").innerHTML = passingNames
      .map((wname) => {
        const psi = renderSideBarsHtml(profs, wname, "psi_stages", "Psi", state.psiMode, psiMetrics);
        const nat = renderSideBarsHtml(profs, wname, "native_stages", "Native", state.nativeMode, natMetrics);
        return `
          <div class="fused-row">
            <div class="row-name" title="${esc(wname)}">${esc(wname)}</div>
            ${psi.barsHtml}
            <div class="row-val">${psi.valHtml}</div>
            <div class="fused-divider" aria-hidden="true"></div>
            <div class="nat-bars">${nat.barsHtml}</div>
            <div class="row-val nat-val">${nat.valHtml}</div>
          </div>`;
      })
      .join("");
  }


  function renderStageDive(profs) {
    const primary = profs[0];
    const stKey = state.diveStage;
    const stSpec = ALL_STAGES.find((s) => s.key === stKey) || ALL_STAGES[0];
    $("stageDiveProfileLabel").textContent = profs.map((p) => profSpec(p.id).name).join(" vs ");

    // Show Omega vs Rust Psi 00 lexer parity strip right inside Psi 00: lex (uniform MiB/s + MiB).
    const parityEl = $("stageDiveParity");
    const lex = primary?.runtime?.lexer;
    if (stKey === "psi00_lex" && lex && lex.rust_mibs != null) {
      const maxLex = Math.max(lex.omega_mibs, lex.rust_mibs, 1);
      const pct = ((lex.omega_mibs / lex.rust_mibs) * 100).toFixed(1);
      const binPair = fmtKibPair(lex.omega_bin_kib, lex.rust_bin_kib);
      const binTxt = binPair ? ` · Binary <b>${binPair[0]}</b> vs ${binPair[1]}` : "";
      const omColor = profSpec(primary.id).color;
      parityEl.hidden = false;
      parityEl.innerHTML = `
        <div class="dive-parity">
          <span><b>Omega Lexer vs Rust Psi 00</b> · ${lex.omega_mibs.toFixed(1)} vs ${lex.rust_mibs.toFixed(1)} MiB/s (<b>${pct}%</b>)${binTxt} · RSS <b>${lex.omega_rss_mib.toFixed(1)}</b> vs ${lex.rust_rss_mib.toFixed(1)} MiB</span>
          <div class="dive-parity-bars">
            <div class="bar-track compact" title="Omega Lexer: ${lex.omega_mibs.toFixed(1)} MiB/s"><div class="bar-fill" style="width:${((lex.omega_mibs / maxLex) * 100).toFixed(1)}%;background:${omColor}"></div></div>
            <div class="bar-track compact" title="Rust Psi 00: ${lex.rust_mibs.toFixed(1)} MiB/s"><div class="bar-fill" style="width:${((lex.rust_mibs / maxLex) * 100).toFixed(1)}%;background:#6b7c8a"></div></div>
          </div>
        </div>`;
    } else {
      parityEl.hidden = true;
      parityEl.innerHTML = "";
    }

    const passingNames = (primary.compile?.workloads || [])
      .filter((w) => w.status === "PASS")
      .map((w) => w.name);

    const getMetric = (p, wname) => p.compile?.workloads?.find((w) => w.name === wname)?.stage_metrics?.[stKey] || null;
    const allMetrics = profs.flatMap((p) => passingNames.map((n) => getMetric(p, n))).filter(Boolean);
    const sampleWithKind = allMetrics.find((m) => m.in_kind);
    const inKind = sampleWithKind?.in_kind || "units";
    const outKind = allMetrics.find((m) => m.out_kind)?.out_kind || inKind;

    const allRates = allMetrics.map((m) => m.rate).filter((v) => v != null && v > 0);
    const allVols = allMetrics.map((m) => m.in_units).filter((v) => v != null && v > 0);
    const maxRate = Math.max(...allRates, 0);
    const maxVol = Math.max(...allVols, 0);
    const uSpec = rateUnitSpec(maxRate, inKind);
    const compact = profs.length > 1;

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

        const rateBars = profs
          .map((p) => {
            const m = getMetric(p, wname);
            if (!m || m.rate == null) {
              return `<div class="bar-track ${compact ? "compact" : ""}"><span class="track-na">${m && m.ms === 0 ? "< 0.01 ms" : "—"}</span></div>`;
            }
            const col = profs.length > 1 ? profSpec(p.id).color : stSpec.color;
            return `<div class="bar-track ${compact ? "compact" : ""}" title="${esc(profSpec(p.id).name)} · ${esc(stSpec.fullLabel)}: ${fmtRate(m.rate)}"><div class="bar-fill" style="width:${barPct(m.rate, maxRate).toFixed(1)}%;background:${col}"></div></div>`;
          })
          .join("");

        const volBars = profs
          .map((p) => {
            const m = getMetric(p, wname);
            if (!m || m.in_units == null) return `<div class="bar-track ${compact ? "compact" : ""}"></div>`;
            const col = profs.length > 1 ? profSpec(p.id).color : "#6b7c8a";
            return `<div class="bar-track ${compact ? "compact" : ""}" title="${esc(profSpec(p.id).name)}: ${m.in_units.toLocaleString()} ${esc(inKind)} -> ${(m.out_units ?? 0).toLocaleString()} ${esc(outKind)} in ${fmtMs(m.ms)}"><div class="bar-fill" style="width:${barPct(m.in_units, maxVol).toFixed(1)}%;background:${col}"></div></div>`;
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

  function renderRuntime(profs) {
    const primary = profs[0];
    const rt = primary?.runtime;
    if (!rt) {
      $("kernelRows").innerHTML = "";
      return;
    }

    const rows = [];
    const lexBars = profs
      .filter((p) => p.runtime?.lexer)
      .map((p) => ({
        label: profSpec(p.id).name,
        val: p.runtime.lexer.omega_mibs,
        color: profSpec(p.id).color,
        sub: `${p.runtime.lexer.omega_ms.toFixed(0)} ms · ${p.runtime.lexer.omega_rss_mib} MiB`,
      }));
    if (lexBars.length) {
      const maxLex = Math.max(1, ...lexBars.map((b) => b.val));
      const compact = lexBars.length > 1;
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
          <div class="row-val">${rt.lexer.omega_mibs.toFixed(1)} MiB/s<small>${rt.lexer.omega_ms.toFixed(0)} ms · ${rt.lexer.omega_bin_kib} KiB</small></div>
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

  function extractBinaryItems(prof) {
    const items = [];
    // Apps (dedupe omega_lexer since it's already in runtime kernels)
    for (const app of prof.apps || []) {
      if (app.id === "omega_lexer") continue;
      if (app.build?.omega_bin_kib != null) {
        items.push({ id: `app:${app.id}`, name: app.name, cat: "app", kib: app.build.omega_bin_kib });
      }
    }
    // Runtime kernels
    if (prof.runtime?.lexer?.omega_bin_kib != null) {
      items.push({ id: "rt:omega_lexer", name: "omega_lexer", cat: "runtime", kib: prof.runtime.lexer.omega_bin_kib });
    }
    for (const k of prof.runtime?.kernels || []) {
      if (k.bin_kib != null) {
        items.push({ id: `rt:${k.name}`, name: k.name, cat: "runtime", kib: k.bin_kib });
      }
    }
    // Compile suite native executables
    for (const w of prof.compile?.workloads || []) {
      if (w.status === "PASS" && w.bin_kib != null) {
        items.push({ id: `cmp:${w.name}`, name: w.name, cat: "compile", kib: w.bin_kib });
      }
    }
    return items;
  }

  function renderBinarySizes(profs) {
    const primary = profs[0];
    $("binProfileLabel").textContent = profs.map((p) => profSpec(p.id).name).join(" vs ");

    const primaryItems = extractBinaryItems(primary);
    const byProf = profs.map((p) => new Map(extractBinaryItems(p).map((it) => [it.id, it.kib])));
    const allKib = byProf.flatMap((m) => Array.from(m.values())).filter((v) => v != null);
    const maxKib = Math.max(1, ...allKib);
    const compact = profs.length > 1;

    const widthPct = (kib) => {
      if (!kib || kib <= 0) return 0;
      if (state.binScale === "linear") return Math.max(2, (kib / maxKib) * 100);
      return Math.max(4, (Math.log(kib + 1) / Math.log(maxKib + 1)) * 100);
    };

    $("binSizeRows").innerHTML = primaryItems
      .map((item) => {
        const bars = profs
          .map((p, idx) => {
            const kib = byProf[idx].get(item.id);
            if (kib == null) return "";
            return `<div class="bar-track ${compact ? "compact" : ""}" title="${esc(profSpec(p.id).name)} · ${esc(item.name)} (${item.cat}): ${fmtKib(kib)}"><div class="bar-fill" style="width:${widthPct(kib).toFixed(1)}%;background:${profSpec(p.id).color}"></div></div>`;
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


  function renderApps(prof) {
    const apps = prof?.apps || [];
    const section = $("appSection");
    if (!apps.length) {
      section.hidden = true;
      return;
    }
    section.hidden = false;
    $("appProfileLabel").textContent = profSpec(prof.id).name;

    const omColor = profSpec(prof.id).color;
    const cmpColor = "#6b7c8a";

    $("appGrid").innerHTML = apps
      .map((app) => {
        const b = app.build || {};
        const kpiParts = [];
        if (b.omega_wall_s != null && b.rust_wall_s != null) {
          kpiParts.push(`<span>Build <b>${fmtSec(b.omega_wall_s)}</b> vs ${fmtSec(b.rust_wall_s)}</span>`);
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

        const wlist = app.workloads || [];
        const rowsHtml = wlist
          .map((w) => {
            const maxVal = Math.max(w.omega_rate || 0, w.rust_rate || 0, 1);
            const pctWidth = (v) => {
              if (!v || v <= 0) return 0;
              if (state.appScale === "linear") return Math.max(2, (v / maxVal) * 100);
              return Math.max(4, (Math.log(v + 1) / Math.log(maxVal + 1)) * 100);
            };
            const sharePct = w.rust_rate > 0 ? ((w.omega_rate / w.rust_rate) * 100).toFixed(1) : "—";
            return `
              <div class="app-row">
                <div class="app-row-name" title="${esc(w.label)}">${esc(w.label)}</div>
                <div class="overlay-stack">
                  <div class="bar-track compact" title="Omega · ${esc(w.label)}: ${w.omega_rate.toFixed(1)} ${esc(w.unit)} (${fmtMs(w.omega_ms)})">
                    <div class="bar-fill" style="width:${pctWidth(w.omega_rate).toFixed(1)}%;background:${omColor}"></div>
                  </div>
                  <div class="bar-track compact" title="${esc(app.comparator)} · ${esc(w.label)}: ${w.rust_rate.toFixed(1)} ${esc(w.unit)} (${fmtMs(w.rust_ms)})">
                    <div class="bar-fill" style="width:${pctWidth(w.rust_rate).toFixed(1)}%;background:${cmpColor}"></div>
                  </div>
                </div>
                <div class="row-val">${w.omega_rate.toFixed(1)} ${esc(w.unit)}<small>vs ${w.rust_rate.toFixed(1)} ${esc(w.unit)} · ${sharePct}%</small></div>
              </div>`;
          })
          .join("");

        return `
          <div class="app-card">
            <div class="panel-head">
              <span class="panel-title">${esc(app.name)} <span class="panel-sub">vs ${esc(app.comparator)}</span></span>
              <span class="badge live">${esc(app.verify || "VERIFIED")}</span>
            </div>
            <div class="app-legend">
              <span class="legend-chip"><span class="swatch" style="background:${omColor}"></span>${esc(profSpec(prof.id).name)}</span>
              <span class="legend-chip"><span class="swatch" style="background:${cmpColor}"></span>${esc(app.comparator)}</span>
              <span class="panel-sub">${esc(app.summary || "")}</span>
            </div>
            ${kpiParts.length ? `<div class="app-kpis">${kpiParts.join("")}</div>` : ""}
            <div class="app-rows">${rowsHtml}</div>
          </div>`;
      })
      .join("");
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

    const allVals = seriesList.flatMap((s) => (s.points || points).map(s.fn).filter((v) => v != null));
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
    $("runtimeHistChart").innerHTML = renderSeriesSvg(hist, rtSeries, rOpt.unit, false);
  }

  function renderRawTables(host, prof) {
    const passing = (prof.compile?.workloads || []).filter((w) => w.status === "PASS");

    const psiRows = passing
      .map((w) => {
        const s = w.psi_stages || {};
        const cells = PSI_STAGES.map((st) => `<td class="num">${fmtMs(s[st.key])}</td>`).join("");
        return `<tr><td>${esc(w.name)}</td><td class="num">${fmtMs(w.wall_ms)}</td><td class="num">${fmtRss(w.rss_mib)}</td><td class="num">${fmtKib(w.bin_kib)}</td>${cells}</tr>`;
      })
      .join("");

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
          const pct = w.rust_rate > 0 ? `${((w.omega_rate / w.rust_rate) * 100).toFixed(1)}%` : "—";
          return `<tr><td>${esc(app.name)}</td><td>${esc(w.label)}</td><td class="num">${w.omega_rate.toFixed(1)} ${esc(w.unit)}</td><td class="num">${w.rust_rate.toFixed(1)} ${esc(w.unit)}</td><td class="num">${pct}</td><td class="num">${fmtMs(w.omega_ms)}</td><td class="num">${fmtMs(w.rust_ms)}</td></tr>`;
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
              <th>Psi Stages</th><th class="num">Wall</th><th class="num">RSS</th><th class="num">Binary</th>
              ${PSI_STAGES.map((st) => `<th class="num">${esc(st.label)}</th>`).join("")}
            </tr>
          </thead>
          <tbody>${psiRows}</tbody>
        </table>
      </div>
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
