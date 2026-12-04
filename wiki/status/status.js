/* Renders wiki/status/status.json without external dependencies. */
(function () {
  const TARGETS = [
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "windows_x86_64",
    "windows_arm64",
  ];

  const LABELS = {
    pass: "Pass",
    partial: "Partial",
    open: "Open",
    fail: "Fail",
    rejected: "Rejected",
    incomplete: "Expected incomplete",
    checked: "Checked",
    "no-oracle": "No oracle",
    "not-host-runnable": "Host N/A",
    not_run: "Not run",
  };

  const REPO_URL = "https://github.com/CathedralOS/Omega";

  function esc(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function escCode(s) {
    return esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
  }

  function statusClass(st) {
    if (st === "pass") return "pass";
    if (st === "partial" || st === "checked" || st === "not-host-runnable" || st === "no-oracle") return "partial";
    if (st === "open" || st === "fail") return "open";
    return "not-run";
  }

  function render(data) {
    const shortSha = (data.commit || "unknown").slice(0, 12);
    const runHosts = data.hosts.filter((h) => h.status !== "not_run");
    const dirtyAny = runHosts.some((h) => h.dirty);

    document.getElementById("schemaVer").textContent = data.schema_version || 1;
    document.getElementById("metaLine").innerHTML = [
      `Revision <a class="mono" href="${REPO_URL}/tree/${esc(data.commit)}" target="_blank" rel="noopener">${esc(shortSha)}</a>`,
      `Profile <strong class="mono">${esc(data.profile || "dev")}</strong>`,
      dirtyAny ? `<strong style="color:var(--clay)">Dirty worktree</strong>` : "Clean commit",
    ].join(" · ");

    const evidenceEl = document.getElementById("evidenceLink");
    if (data.release_url) {
      evidenceEl.innerHTML = `Raw receipts &amp; logs: <a href="${esc(data.release_url)}" target="_blank" rel="noopener">GitHub Release bundle ↗</a>`;
    } else {
      evidenceEl.textContent = "Raw evidence bundle: not attached yet (inventory snapshot)";
    }

    // KPI Strip
    const totalFailures = data.failure_clusters.reduce((acc, c) => acc + c.count, 0);
    const totalSamples = data.inventory ? data.inventory.total_samples : 0;
    const groupSummary = data.inventory && data.inventory.groups
      ? Object.entries(data.inventory.groups).map(([k, v]) => `${v} ${k}`).join(" · ")
      : "";

    document.getElementById("kpiStrip").innerHTML = [
      {
        label: "Samples in repository",
        value: totalSamples.toLocaleString(),
        sub: groupSummary || "Across samples/",
      },
      {
        label: "Hosted targets reported",
        value: `${runHosts.length} / ${TARGETS.length}`,
        sub: runHosts.length === 0 ? "Awaiting first full sample-gate run" : `${TARGETS.length - runHosts.length} not run in this snapshot`,
      },
      {
        label: "Open failure clusters",
        value: runHosts.length === 0 ? "—" : totalFailures.toLocaleString(),
        sub: runHosts.length === 0 ? "Populates after sample-gate run" : `${data.failure_clusters.length} distinct diagnostics`,
      },
      {
        label: "Release benchmarks",
        value: data.benchmarks ? "Published" : "Pending",
        sub: data.benchmarks ? "Release profile · runtime inputs" : "Gated on release-profile runtime run",
      },
    ]
      .map(
        (k) => `<div class="kpi">
          <div class="kpi-label">${esc(k.label)}</div>
          <div class="kpi-value">${esc(k.value)}</div>
          <div class="kpi-sub">${esc(k.sub)}</div>
        </div>`
      )
      .join("");

    // Section 01: Feature Map
    const features = data.features || [];
    const areas = ["All", ...Array.from(new Set(features.map((f) => f.area)))];
    const countByStatus = (id) => (id === "all" ? features.length : features.filter((f) => f.rust_status === id).length);
    const statuses = [
      { id: "all", label: `All (${countByStatus("all")})` },
      { id: "implemented", label: `Rust implemented (${countByStatus("implemented")})` },
      { id: "in_progress", label: `Rust in progress (${countByStatus("in_progress")})` },
      { id: "planned", label: `Planned (${countByStatus("planned")})` },
    ];
    let activeArea = "All";
    let activeStatus = "all";

    function renderFeatures() {
      const areaEl = document.getElementById("areaFilters");
      const statusEl = document.getElementById("statusFilters");
      areaEl.innerHTML = areas
        .map((a) => `<button type="button" class="host-tab" data-area="${esc(a)}" aria-selected="${a === activeArea}">${esc(a)}</button>`)
        .join("");
      areaEl.querySelectorAll("button").forEach((b) => {
        b.onclick = () => {
          activeArea = b.dataset.area;
          renderFeatures();
        };
      });

      statusEl.innerHTML = statuses
        .map((s) => `<button type="button" class="host-tab" data-st="${esc(s.id)}" aria-selected="${s.id === activeStatus}">${esc(s.label)}</button>`)
        .join("");
      statusEl.querySelectorAll("button").forEach((b) => {
        b.onclick = () => {
          activeStatus = b.dataset.st;
          renderFeatures();
        };
      });

      const filtered = features.filter(
        (f) => (activeArea === "All" || f.area === activeArea) && (activeStatus === "all" || f.rust_status === activeStatus)
      );
      const pillInfo = {
        implemented: { cls: "pass", label: "Implemented" },
        in_progress: { cls: "partial", label: "In progress" },
        planned: { cls: "not-run", label: "Planned" },
      };
      const renderPill = (st) => {
        const p = pillInfo[st] || { cls: "not-run", label: st };
        return `<span class="pill ${p.cls}" style="cursor:default"><i class="dot ${p.cls}"></i>${esc(p.label)}</span>`;
      };
      document.getElementById("featuresBody").innerHTML = filtered
        .map((f) => {
          const specLink = `<a href="${REPO_URL}/blob/${esc(data.commit)}/${esc(f.spec)}" target="_blank" rel="noopener">Spec ↗</a>`;
          const taskLink = f.task
            ? `<a href="${REPO_URL}/blob/${esc(data.commit)}/TASKS.md" target="_blank" rel="noopener" title="${esc(f.task)}">Task ↗</a>`
            : "";
          return `<tr>
            <td><strong>${escCode(f.name)}</strong></td>
            <td class="subcopy" style="white-space:nowrap">${esc(f.area)}</td>
            <td style="white-space:nowrap">${renderPill(f.rust_status)}</td>
            <td style="white-space:nowrap">${renderPill(f.omega_status)}</td>
            <td class="subcopy" style="color:var(--ink)">${escCode(f.summary)}</td>
            <td><div class="ref-links">${specLink}${taskLink}</div></td>
          </tr>`;
        })
        .join("");
    }
    renderFeatures();

    // Section 02: Gates Matrix
    let selectedGate = { r: 0, c: 0 };
    function renderGates() {
      const tbody = document.getElementById("gatesBody");
      tbody.innerHTML = data.gates
        .map((gate, rIdx) => {
          const cells = TARGETS.map((t, cIdx) => {
            const st = (gate.targets && gate.targets[t]) || "not_run";
            const cls = statusClass(st);
            const sel = selectedGate.r === rIdx && selectedGate.c === cIdx;
            return `<td>
              <button type="button" class="pill ${cls}" data-r="${rIdx}" data-c="${cIdx}" aria-selected="${sel}">
                <i class="dot ${cls}"></i>${esc(LABELS[st] || st)}
              </button>
            </td>`;
          }).join("");
          return `<tr><td><strong>${esc(gate.label)}</strong><div class="subcopy" style="font-size:0.74rem">${esc(gate.subtitle || "")}</div></td>${cells}</tr>`;
        })
        .join("");

      tbody.querySelectorAll("button").forEach((btn) => {
        btn.onclick = () => {
          selectedGate = { r: Number(btn.dataset.r), c: Number(btn.dataset.c) };
          renderGates();
        };
      });

      const gate = data.gates[selectedGate.r];
      const target = TARGETS[selectedGate.c];
      const st = (gate.targets && gate.targets[target]) || "not_run";
      const host = data.hosts.find((h) => h.target === target);
      const digest = host && host.report_sha256 ? ` · report SHA-256 <code>${esc(host.report_sha256.slice(0, 12))}</code>` : "";
      document.getElementById("gateDetail").innerHTML =
        `<strong>${esc(gate.label)}</strong> on <code class="mono">${esc(target)}</code> (${esc(LABELS[st] || st)}): ${esc(gate.note)}${digest}`;
    }
    renderGates();

    // Section 2: Unfiltered Sample Suite
    const tabsEl = document.getElementById("hostTabs");
    const suiteEl = document.getElementById("suiteContainer");
    let activeHost = data.categories_by_host.length ? data.categories_by_host[0].target : null;

    function renderSuite() {
      if (!activeHost) {
        tabsEl.innerHTML = "";
        const rows = Object.entries((data.inventory && data.inventory.groups) || {})
          .map(([grp, count]) => `<tr><td class="mono">samples/${esc(grp)}/</td><td class="num">${count.toLocaleString()}</td><td class="num">—</td></tr>`)
          .join("");
        suiteEl.innerHTML = `
          <div class="notice-box" style="margin-bottom:1rem">
            <strong>No host sample-gate report is packed in this snapshot yet.</strong>
            Run <code>mbx xtask sample-gate --out build/gate.json</code> and <code>mbx xtask status-pack</code> to populate per-category outcomes without cherry-picking.
            Below is the live repository inventory at <code>${esc(shortSha)}</code>.
          </div>
          <div class="table-wrap">
            <table class="data-table">
              <thead><tr><th>Sample group</th><th class="num">Programs in repo</th><th class="num">Last gate result</th></tr></thead>
              <tbody>${rows}</tbody>
            </table>
          </div>`;
        return;
      }

      tabsEl.innerHTML = data.categories_by_host
        .map(
          (hc) => `<button type="button" role="tab" class="host-tab" data-target="${esc(hc.target)}" aria-selected="${hc.target === activeHost}">${esc(hc.target)}</button>`
        )
        .join("");
      tabsEl.querySelectorAll("button").forEach((btn) => {
        btn.onclick = () => {
          activeHost = btn.dataset.target;
          renderSuite();
        };
      });

      const current = data.categories_by_host.find((hc) => hc.target === activeHost);
      const rowsHtml = current.categories
        .map(
          (c) => `<tr>
            <td class="mono">${esc(c.category)}</td>
            <td class="num" style="color:var(--sage);font-weight:600">${c.counts.pass}</td>
            <td class="num">${c.counts.rejected}</td>
            <td class="num">${c.counts.incomplete ?? 0}</td>
            <td class="num">${c.counts.checked}</td>
            <td class="num">${c.counts.not_host_runnable + c.counts.no_oracle}</td>
            <td class="num" style="${c.counts.fail > 0 ? "color:var(--clay);font-weight:600" : ""}">${c.counts.fail}</td>
            <td class="num"><strong>${c.counts.total}</strong></td>
          </tr>`
        )
        .join("");

      suiteEl.innerHTML = `<div class="table-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th>Category</th>
              <th class="num">Native + Psi pass</th>
              <th class="num">Expected rejection</th>
              <th class="num">Expected incomplete</th>
              <th class="num">Check-only</th>
              <th class="num">Host N/A / no-oracle</th>
              <th class="num">Failed</th>
              <th class="num">Total</th>
            </tr>
          </thead>
          <tbody>${rowsHtml}</tbody>
        </table>
      </div>`;
    }
    renderSuite();

    // Open Failure Clusters
    const failWrap = document.getElementById("failuresWrap");
    if (data.failure_clusters.length > 0) {
      failWrap.hidden = false;
      document.getElementById("failuresBody").innerHTML = data.failure_clusters
        .map(
          (f) => `<tr>
            <td class="num" style="color:var(--clay);font-weight:600">${f.count}</td>
            <td class="mono">${esc(f.target)}</td>
            <td class="mono">${esc(f.diagnostic)}</td>
            <td class="mono"><a href="${REPO_URL}/tree/${esc(data.commit)}/${esc(f.example)}" target="_blank" rel="noopener">${esc(f.example)}</a></td>
          </tr>`
        )
        .join("");
    }

    // Section 3: Real Programs
    document.getElementById("programsGrid").innerHTML = data.flagship_programs
      .map((p) => {
        const pills = TARGETS.map((t) => {
          const st = (p.results && p.results[t]) || "not_run";
          const cls = statusClass(st);
          const shortTarget = t.replace("windows_", "win_").replace("linux_", "lin_").replace("macos_", "mac_");
          return `<span class="mini-pill ${cls}" title="${esc(t)}: ${esc(LABELS[st] || st)}">${esc(shortTarget)}: ${esc(LABELS[st] || st)}</span>`;
        }).join("");
        return `<article class="program-card">
          <div class="program-head">
            <a class="program-name" href="${REPO_URL}/tree/${esc(data.commit)}/${esc(p.path)}" target="_blank" rel="noopener">${esc(p.name)} ↗</a>
          </div>
          <div class="program-path">${esc(p.path)}</div>
          <p class="program-desc">${esc(p.description)}</p>
          <div class="target-pills">${pills}</div>
        </article>`;
      })
      .join("");

    // Section 4: Benchmarks
    const benchEl = document.getElementById("benchmarksBody");
    if (!data.benchmarks) {
      benchEl.innerHTML = `<p class="subcopy">
        <strong>Pending release-profile runtime-input run.</strong>
        Performance claims are intentionally withheld until a release-profile compiler runs the runtime-input
        <code>omega-bench-workload</code> suite with verified checksum parity against <code>clang -O2</code> and <code>rustc -O</code>.
      </p>`;
    } else {
      benchEl.innerHTML = `<pre class="cmd-block"><code>${esc(JSON.stringify(data.benchmarks, null, 2))}</code></pre>`;
    }
  }

  document.getElementById("copyReproBtn").onclick = () => {
    const cmd = "mbx xtask sample-gate --out build/gate.json";
    navigator.clipboard?.writeText(cmd);
    const lbl = document.getElementById("copyReproLabel");
    lbl.textContent = "Copied";
    setTimeout(() => {
      lbl.textContent = "Copy";
    }, 1400);
  };

  fetch("status.json")
    .then((r) => {
      if (!r.ok) throw new Error(`HTTP ${r.status}`);
      return r.json();
    })
    .then(render)
    .catch((err) => {
      document.getElementById("metaLine").textContent = `Could not load status.json (${err.message})`;
    });
})();
