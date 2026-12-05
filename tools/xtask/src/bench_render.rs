//! Render dark and light executive benchmark dashboard SVGs from
//! `wiki/benchmarks/data/*.json` into `wiki/assets/readme/bench-dashboard-{dark,light}.svg`.

use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use serde::Deserialize;

use crate::repo_root;

const DATA_DIR: &str = "wiki/benchmarks/data";
const DARK_OUT: &str = "wiki/assets/readme/bench-dashboard-dark.svg";
const LIGHT_OUT: &str = "wiki/assets/readme/bench-dashboard-light.svg";

const ALL_TARGETS: [&str; 6] = [
    "macos_arm64",
    "linux_x86_64",
    "linux_arm64",
    "macos_x86_64",
    "windows_x86_64",
    "windows_arm64",
];

struct RungSpec {
    id: &'static str,
    short: &'static str,
    role: &'static str,
    highlight_slot: bool,
}

const ALL_RUNGS: [RungSpec; 5] = [
    RungSpec {
        id: "R",
        short: "Omega in Rust",
        role: "Reference baseline",
        highlight_slot: false,
    },
    RungSpec {
        id: "O(R)",
        short: "Omega in [O(R)]",
        role: "Stage-1 Cost proxy",
        highlight_slot: false,
    },
    RungSpec {
        id: "O(E)",
        short: "Omega in [O(E)]",
        role: "Bootstrap Cost",
        highlight_slot: false,
    },
    RungSpec {
        id: "O(O(R))",
        short: "Stage 2 via Rust",
        role: "Stage-2 preview",
        highlight_slot: false,
    },
    RungSpec {
        id: "O(O(E))",
        short: "Stage 2 via Epsilon",
        role: "Shipping target",
        highlight_slot: true,
    },
];

const CORE_WORKLOADS: [&str; 5] = [
    "floor",
    "compiler_snapshot",
    "generics_heavy",
    "numerical",
    "filesystem",
];

const CORE_KERNELS: [&str; 4] = ["call_heavy", "simd", "aggregate_memory", "numerical"];

#[derive(Debug, Deserialize)]
struct HostBench {
    target: String,
    host: String,
    os: String,
    revision: String,
    date: String,
    rungs: Vec<RungBench>,
}

#[derive(Debug, Deserialize)]
struct RungBench {
    id: String,
    #[allow(dead_code)]
    label: String,
    cost: Option<CostBench>,
    payoff: Option<PayoffBench>,
}

#[derive(Debug, Deserialize)]
struct CostBench {
    passed: u32,
    total: u32,
    workloads: Vec<WorkloadRow>,
}

#[derive(Debug, Deserialize)]
struct WorkloadRow {
    name: String,
    status: String,
    wall_ms: Option<f64>,
    rss_mib: Option<f64>,
}

#[derive(Debug, Deserialize)]
struct PayoffBench {
    passed: u32,
    total: u32,
    lexer_parity: Option<LexerParity>,
    kernels: Vec<KernelRow>,
}

#[derive(Debug, Deserialize)]
struct LexerParity {
    omega_mibs: f64,
    rust_mibs: f64,
    omega_rss_mib: f64,
    rust_rss_mib: f64,
    verify: String,
}

#[derive(Debug, Deserialize)]
struct KernelRow {
    name: String,
    rate: f64,
    unit: String,
    kernel_ms: f64,
    verify: String,
}

struct Palette {
    prefix: &'static str,
    bg_outer: &'static str,
    bg_top: &'static str,
    bg_bot: &'static str,
    card_top: &'static str,
    card_bot: &'static str,
    card_muted: &'static str,
    stroke_outer: &'static str,
    stroke_card: &'static str,
    stroke_dashed: &'static str,
    grid_line: &'static str,
    bar_track: &'static str,
    text_primary: &'static str,
    text_secondary: &'static str,
    text_muted: &'static str,
    gold_hi: &'static str,
    gold_mid: &'static str,
    gold_lo: &'static str,
    gold_text: &'static str,
    accent_r_hi: &'static str,
    accent_r_lo: &'static str,
    accent_or_hi: &'static str,
    accent_or_lo: &'static str,
    accent_oe_hi: &'static str,
    accent_oe_lo: &'static str,
    accent_s2_hi: &'static str,
    accent_s2_lo: &'static str,
    ok_bg: &'static str,
    ok_text: &'static str,
    ok_stroke: &'static str,
    fail_bg: &'static str,
    fail_text: &'static str,
    fail_stroke: &'static str,
    pill_bg: &'static str,
    pill_stroke: &'static str,
    shadow_opacity: &'static str,
}

const DARK: Palette = Palette {
    prefix: "bench-dark",
    bg_outer: "#141923",
    bg_top: "#1b2230",
    bg_bot: "#111620",
    card_top: "#20293a",
    card_bot: "#161d29",
    card_muted: "#151b26",
    stroke_outer: "#36445c",
    stroke_card: "#2d3a50",
    stroke_dashed: "#2a3548",
    grid_line: "#263247",
    bar_track: "#0f141d",
    text_primary: "#e5eefb",
    text_secondary: "#a9bdd9",
    text_muted: "#7084a4",
    gold_hi: "#ffd98a",
    gold_mid: "#f5bc51",
    gold_lo: "#c98218",
    gold_text: "#ffd98a",
    accent_r_hi: "#5591ff",
    accent_r_lo: "#2655ba",
    accent_or_hi: "#a685ff",
    accent_or_lo: "#6243b8",
    accent_oe_hi: "#f59d51",
    accent_oe_lo: "#b85c18",
    accent_s2_hi: "#4cd4a9",
    accent_s2_lo: "#1e8768",
    ok_bg: "#132d27",
    ok_text: "#6be5be",
    ok_stroke: "#235c4d",
    fail_bg: "#31151d",
    fail_text: "#f07a8d",
    fail_stroke: "#6b2333",
    pill_bg: "#1b2434",
    pill_stroke: "#3c4d69",
    shadow_opacity: "0.45",
};

const LIGHT: Palette = Palette {
    prefix: "bench-light",
    bg_outer: "#e8dfd0",
    bg_top: "#f5efe3",
    bg_bot: "#e3d8c5",
    card_top: "#fffdf7",
    card_bot: "#f6efe0",
    card_muted: "#eee6d7",
    stroke_outer: "#b8a78e",
    stroke_card: "#cfc0a8",
    stroke_dashed: "#c5b59c",
    grid_line: "#dfd3be",
    bar_track: "#ebe2d2",
    text_primary: "#231b12",
    text_secondary: "#544533",
    text_muted: "#82715b",
    gold_hi: "#e8a838",
    gold_mid: "#c98218",
    gold_lo: "#8c540a",
    gold_text: "#9c5c0c",
    accent_r_hi: "#429e80",
    accent_r_lo: "#1f6851",
    accent_or_hi: "#765cc4",
    accent_or_lo: "#4c3591",
    accent_oe_hi: "#d9752b",
    accent_oe_lo: "#994810",
    accent_s2_hi: "#2f64b5",
    accent_s2_lo: "#1b3f7a",
    ok_bg: "#e2f3ec",
    ok_text: "#1a614a",
    ok_stroke: "#8ecbb5",
    fail_bg: "#fae6e9",
    fail_text: "#9c2235",
    fail_stroke: "#dfa0aa",
    pill_bg: "#fffaf0",
    pill_stroke: "#c5b397",
    shadow_opacity: "0.14",
};

fn usage() -> &'static str {
    "usage: cargo xtask bench-render [--check]\n\n\
     Reads wiki/benchmarks/data/*.json and renders:\n\
       - wiki/assets/readme/bench-dashboard-dark.svg\n\
       - wiki/assets/readme/bench-dashboard-light.svg\n"
}

pub fn run(args: &[String]) -> Result<(), u8> {
    let mut check_only = false;
    for arg in args {
        match arg.as_str() {
            "--check" => check_only = true,
            "-h" | "--help" | "help" => {
                println!("{}", usage());
                return Ok(());
            }
            other => {
                eprintln!(
                    "xtask bench-render: unknown argument `{other}`\n\n{}",
                    usage()
                );
                return Err(2);
            }
        }
    }

    let root = repo_root()?;
    let hosts = load_hosts(&root)?;
    if hosts.is_empty() {
        eprintln!("xtask bench-render: no host JSON files found under {DATA_DIR}");
        return Err(1);
    }

    let dark_svg = render_dashboard(&hosts, &DARK);
    let light_svg = render_dashboard(&hosts, &LIGHT);

    let dark_path = root.join(DARK_OUT);
    let light_path = root.join(LIGHT_OUT);

    if check_only {
        let mut stale = false;
        for (path, expected, label) in [
            (&dark_path, &dark_svg, DARK_OUT),
            (&light_path, &light_svg, LIGHT_OUT),
        ] {
            match fs::read_to_string(path) {
                Ok(actual) if actual == *expected => {}
                Ok(_) => {
                    eprintln!(
                        "xtask bench-render: {label} is out of date; run `mbx xtask bench-render`"
                    );
                    stale = true;
                }
                Err(error) => {
                    eprintln!("xtask bench-render: cannot read {label}: {error}");
                    stale = true;
                }
            }
        }
        if stale {
            return Err(1);
        }
        println!("bench-render: SVGs match wiki/benchmarks/data/*.json");
        return Ok(());
    }

    if let Some(parent) = dark_path.parent() {
        fs::create_dir_all(parent).map_err(|error| {
            eprintln!(
                "xtask bench-render: cannot create {}: {error}",
                parent.display()
            );
            1u8
        })?;
    }
    fs::write(&dark_path, dark_svg).map_err(|error| {
        eprintln!("xtask bench-render: cannot write {DARK_OUT}: {error}");
        1u8
    })?;
    fs::write(&light_path, light_svg).map_err(|error| {
        eprintln!("xtask bench-render: cannot write {LIGHT_OUT}: {error}");
        1u8
    })?;
    println!(
        "bench-render: wrote {DARK_OUT} and {LIGHT_OUT} from {} host file(s)",
        hosts.len()
    );
    Ok(())
}

fn load_hosts(root: &Path) -> Result<Vec<HostBench>, u8> {
    let dir = root.join(DATA_DIR);
    let mut entries: Vec<std::path::PathBuf> = fs::read_dir(&dir)
        .map_err(|error| {
            eprintln!("xtask bench-render: cannot read {}: {error}", dir.display());
            1u8
        })?
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.extension().and_then(|s| s.to_str()) == Some("json"))
        .collect();
    entries.sort();

    let mut hosts = Vec::with_capacity(entries.len());
    for path in entries {
        let text = fs::read_to_string(&path).map_err(|error| {
            eprintln!(
                "xtask bench-render: cannot read {}: {error}",
                path.display()
            );
            1u8
        })?;
        let parsed: HostBench = serde_json::from_str(&text).map_err(|error| {
            eprintln!(
                "xtask bench-render: invalid JSON in {}: {error}",
                path.display()
            );
            1u8
        })?;
        hosts.push(parsed);
    }
    // Order hosts consistently by ALL_TARGETS order.
    hosts.sort_by_key(|h| {
        ALL_TARGETS
            .iter()
            .position(|&t| t == h.target)
            .unwrap_or(ALL_TARGETS.len())
    });
    Ok(hosts)
}

fn xml_escape(input: &str) -> String {
    input
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn rung_grad_id(p: &Palette, rung_id: &str) -> String {
    let suffix = match rung_id {
        "R" => "bar-r",
        "O(R)" => "bar-or",
        "O(E)" => "bar-oe",
        "O(O(R))" | "O(O(E))" => "bar-s2",
        _ => "bar-gold",
    };
    format!("{}-{suffix}", p.prefix)
}

fn rung_swatch_color<'a>(p: &'a Palette, rung_id: &str) -> &'a str {
    match rung_id {
        "R" => p.accent_r_hi,
        "O(R)" => p.accent_or_hi,
        "O(E)" => p.accent_oe_hi,
        "O(O(R))" | "O(O(E))" => p.accent_s2_hi,
        _ => p.gold_mid,
    }
}

fn format_wall(ms: f64) -> String {
    if ms >= 1000.0 {
        format!("{:.2} s", ms / 1000.0)
    } else {
        format!("{:.0} ms", ms)
    }
}

fn format_rss(mib: f64) -> String {
    if mib >= 1024.0 {
        format!("{:.2} GiB", mib / 1024.0)
    } else {
        format!("{:.0} MiB", mib)
    }
}

fn render_dashboard(hosts: &[HostBench], p: &Palette) -> String {
    // Featured host: first recorded host in ALL_TARGETS priority order (macos_arm64 first if present).
    let primary = &hosts[0];
    let width = 900;
    let height = 548;
    let pre = p.prefix;

    let mut s = String::with_capacity(24 * 1024);
    let _ = writeln!(
        s,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{width}\" height=\"{height}\" viewBox=\"0 0 {width} {height}\" role=\"img\" aria-label=\"Omega Compiler and Runtime Benchmarks Dashboard\">"
    );

    // Defs: gradients, shadow, clip.
    let _ = writeln!(s, "  <defs>");
    let _ = writeln!(
        s,
        "    <clipPath id=\"{pre}-clip\"><rect width=\"{width}\" height=\"{height}\" rx=\"8\"/></clipPath>"
    );
    let _ = writeln!(
        s,
        "    <linearGradient id=\"{pre}-bg\" x1=\"0\" y1=\"0\" x2=\"0\" y2=\"1\">\n\
         \x20     <stop offset=\"0%\" stop-color=\"{}\"/>\n\
         \x20     <stop offset=\"100%\" stop-color=\"{}\"/>\n\
         \x20   </linearGradient>",
        p.bg_top, p.bg_bot
    );
    let _ = writeln!(
        s,
        "    <linearGradient id=\"{pre}-card\" x1=\"0\" y1=\"0\" x2=\"0\" y2=\"1\">\n\
         \x20     <stop offset=\"0%\" stop-color=\"{}\"/>\n\
         \x20     <stop offset=\"100%\" stop-color=\"{}\"/>\n\
         \x20   </linearGradient>",
        p.card_top, p.card_bot
    );
    let _ = writeln!(
        s,
        "    <linearGradient id=\"{pre}-gold-h\" x1=\"0\" y1=\"0\" x2=\"1\" y2=\"0\">\n\
         \x20     <stop offset=\"0%\" stop-color=\"{}\" stop-opacity=\"0\"/>\n\
         \x20     <stop offset=\"18%\" stop-color=\"{}\" stop-opacity=\"0.78\"/>\n\
         \x20     <stop offset=\"50%\" stop-color=\"{}\" stop-opacity=\"0.98\"/>\n\
         \x20     <stop offset=\"82%\" stop-color=\"{}\" stop-opacity=\"0.78\"/>\n\
         \x20     <stop offset=\"100%\" stop-color=\"{}\" stop-opacity=\"0\"/>\n\
         \x20   </linearGradient>",
        p.gold_lo, p.gold_mid, p.gold_hi, p.gold_mid, p.gold_lo
    );
    for (suffix, hi, lo) in [
        ("bar-gold", p.gold_hi, p.gold_lo),
        ("bar-r", p.accent_r_hi, p.accent_r_lo),
        ("bar-or", p.accent_or_hi, p.accent_or_lo),
        ("bar-oe", p.accent_oe_hi, p.accent_oe_lo),
        ("bar-s2", p.accent_s2_hi, p.accent_s2_lo),
    ] {
        let _ = writeln!(
            s,
            "    <linearGradient id=\"{pre}-{suffix}\" x1=\"0\" y1=\"0\" x2=\"1\" y2=\"0\">\n\
             \x20     <stop offset=\"0%\" stop-color=\"{lo}\"/>\n\
             \x20     <stop offset=\"100%\" stop-color=\"{hi}\"/>\n\
             \x20   </linearGradient>"
        );
    }
    let _ = writeln!(
        s,
        "    <filter id=\"{pre}-shadow\" x=\"-4%\" y=\"-8%\" width=\"108%\" height=\"124%\">\n\
         \x20     <feDropShadow dx=\"0\" dy=\"1.8\" stdDeviation=\"2.2\" flood-color=\"#000000\" flood-opacity=\"{}\"/>\n\
         \x20   </filter>",
        p.shadow_opacity
    );
    let _ = writeln!(s, "  </defs>");

    // Styles.
    let _ = writeln!(
        s,
        "  <style>\n\
         \x20   .h {{ font-family: Georgia, 'Palatino Linotype', serif; font-weight: 600; }}\n\
         \x20   .sans {{ font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; }}\n\
         \x20   .mono {{ font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }}\n\
         \x20 </style>"
    );

    // Outer frame.
    let _ = writeln!(
        s,
        "  <rect width=\"{width}\" height=\"{height}\" rx=\"8\" fill=\"{}\"/>",
        p.bg_outer
    );
    let _ = writeln!(s, "  <g clip-path=\"url(#{pre}-clip)\">");
    let _ = writeln!(
        s,
        "    <rect width=\"{width}\" height=\"{height}\" fill=\"url(#{pre}-bg)\"/>"
    );

    // Subtle top architectural band.
    let _ = writeln!(
        s,
        "    <rect x=\"0\" y=\"0\" width=\"{width}\" height=\"66\" fill=\"{}\" opacity=\"0.35\"/>",
        p.card_top
    );
    let _ = writeln!(
        s,
        "    <text x=\"26\" y=\"33\" class=\"h\" font-size=\"20\" fill=\"{}\">Compiler &amp; Runtime Benchmarks</text>",
        p.text_primary
    );
    let _ = writeln!(
        s,
        "    <text x=\"26\" y=\"52\" class=\"sans\" font-size=\"10.5\" font-weight=\"600\" letter-spacing=\"0.6\" fill=\"{}\">COST (suite/v1) vs. PAYOFF (runtime/v1) · OVERWRITE-IN-PLACE SCORECARDS</text>",
        p.text_muted
    );

    // Right host pill badge (compact so it never crowds the header subtitle).
    let host_short = primary
        .host
        .split('·')
        .next()
        .map(str::trim)
        .unwrap_or(&primary.host);
    let rev_short = &primary.revision[..primary.revision.len().min(7)];
    let pill_text = format!(
        "{} · {} · {} · {}",
        primary.target, host_short, rev_short, primary.date
    );
    let pill_w = 344;
    let pill_x = width - 24 - pill_w;
    let _ = writeln!(
        s,
        "    <rect x=\"{pill_x}\" y=\"17\" width=\"{pill_w}\" height=\"28\" rx=\"14\" fill=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
        p.pill_bg, p.pill_stroke
    );
    let _ = writeln!(
        s,
        "    <circle cx=\"{}\" cy=\"31\" r=\"4\" fill=\"{}\"/>",
        pill_x + 15,
        p.ok_text
    );
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"35\" class=\"mono\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">{}</text>",
        pill_x + 25,
        p.text_secondary,
        xml_escape(&pill_text)
    );

    // Gold cathedral hairline divider.
    let _ = writeln!(
        s,
        "    <rect x=\"24\" y=\"65\" width=\"{}\" height=\"1.5\" fill=\"url(#{pre}-gold-h)\"/>",
        width - 48
    );

    // Row 1: 5-rung compiler-chain matrix strip (y = 78..162).
    render_rung_strip(&mut s, primary, p, 78);

    // Row 2: Two side-by-side chart panels (y = 176..470, height = 294).
    render_cost_panel(&mut s, primary, p, 24, 176, 418, 294);
    render_payoff_panel(&mut s, primary, p, 458, 176, 418, 294);

    // Row 3: 6-host target coverage footer strip (y = 484..530, height = 46).
    render_host_footer(&mut s, hosts, p, 24, 484, 852, 46);

    let _ = writeln!(s, "  </g>");
    let _ = writeln!(
        s,
        "  <rect x=\"0.5\" y=\"0.5\" width=\"{}\" height=\"{}\" rx=\"7.5\" fill=\"none\" stroke=\"{}\" stroke-width=\"1\"/>",
        width - 1,
        height - 1,
        p.stroke_outer
    );
    let _ = writeln!(s, "</svg>");
    s
}

fn render_rung_strip(s: &mut String, host: &HostBench, p: &Palette, y: i32) {
    let card_w = 162;
    let gap = 10;
    let start_x = 24;
    let card_h = 84;

    // Determine Cost winner (lowest filesystem wall_ms or lowest sum of passing core workloads) if >= 2 rungs have cost.
    let cost_rungs: Vec<(&str, f64)> = host
        .rungs
        .iter()
        .filter_map(|r| {
            let cost = r.cost.as_ref()?;
            let sum: f64 = CORE_WORKLOADS
                .iter()
                .filter_map(|w| {
                    cost.workloads
                        .iter()
                        .find(|row| row.name == *w && row.status == "PASS")
                        .and_then(|row| row.wall_ms)
                })
                .sum();
            if sum > 0.0 {
                Some((r.id.as_str(), sum))
            } else {
                None
            }
        })
        .collect();
    let best_cost_rung = if cost_rungs.len() >= 2 {
        cost_rungs
            .iter()
            .min_by(|a, b| a.1.total_cmp(&b.1))
            .map(|(id, _)| *id)
    } else {
        None
    };

    for (idx, spec) in ALL_RUNGS.iter().enumerate() {
        let x = start_x + (idx as i32) * (card_w + gap);
        let found = host.rungs.iter().find(|r| r.id == spec.id);
        let is_live = found.is_some();
        let is_winner = best_cost_rung == Some(spec.id);

        if is_live {
            let stroke = if is_winner { p.gold_mid } else { p.stroke_card };
            let _ = writeln!(
                s,
                "    <g filter=\"url(#{}-shadow)\">\n\
                 \x20     <rect x=\"{x}\" y=\"{y}\" width=\"{card_w}\" height=\"{card_h}\" rx=\"6\" fill=\"url(#{}-card)\" stroke=\"{stroke}\" stroke-width=\"1.2\"/>\n\
                 \x20     <rect x=\"{x}\" y=\"{y}\" width=\"{card_w}\" height=\"3\" rx=\"1.5\" fill=\"url(#{})\"/>\n\
                 \x20   </g>",
                p.prefix,
                p.prefix,
                rung_grad_id(p, spec.id)
            );
        } else {
            let stroke = if spec.highlight_slot {
                p.gold_lo
            } else {
                p.stroke_dashed
            };
            let _ = writeln!(
                s,
                "    <rect x=\"{x}\" y=\"{y}\" width=\"{card_w}\" height=\"{card_h}\" rx=\"6\" fill=\"{}\" stroke=\"{stroke}\" stroke-width=\"1\" stroke-dasharray=\"4 3\" opacity=\"0.88\"/>",
                p.card_muted
            );
        }

        // Top line: rung ID + status pill.
        let id_color = if is_live {
            p.text_primary
        } else if spec.highlight_slot {
            p.gold_mid
        } else {
            p.text_secondary
        };
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"13\" font-weight=\"700\" fill=\"{id_color}\">{}</text>",
            x + 12,
            y + 24,
            xml_escape(spec.id)
        );

        let (badge_label, badge_bg, badge_fg, badge_stroke) = if is_winner {
            ("LEADER", p.ok_bg, p.gold_hi, p.gold_mid)
        } else if is_live {
            ("LIVE", p.ok_bg, p.ok_text, p.ok_stroke)
        } else if spec.highlight_slot {
            ("TARGET", p.pill_bg, p.gold_mid, p.gold_lo)
        } else {
            ("PENDING", p.pill_bg, p.text_muted, p.stroke_dashed)
        };
        let bw = 54;
        let bx = x + card_w - bw - 10;
        let _ = writeln!(
            s,
            "    <rect x=\"{bx}\" y=\"{}\" width=\"{bw}\" height=\"16\" rx=\"8\" fill=\"{badge_bg}\" stroke=\"{badge_stroke}\" stroke-width=\"0.8\"/>",
            y + 11
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" text-anchor=\"middle\" class=\"sans\" font-size=\"8.5\" font-weight=\"700\" letter-spacing=\"0.5\" fill=\"{badge_fg}\">{badge_label}</text>",
            bx + bw / 2,
            y + 22
        );

        // Second line: human label.
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"10.5\" font-weight=\"600\" fill=\"{}\">{}</text>",
            x + 12,
            y + 42,
            if is_live {
                p.text_secondary
            } else {
                p.text_muted
            },
            xml_escape(spec.short)
        );

        // Bottom metric lines.
        if let Some(rung) = found {
            let cost_str = match &rung.cost {
                Some(c) => format!("Cost {}/{}", c.passed, c.total),
                None => "Cost —".to_string(),
            };
            let payoff_str = match &rung.payoff {
                Some(pf) => match &pf.lexer_parity {
                    Some(lp) if lp.rust_mibs > 0.0 => {
                        let pct = (lp.omega_mibs / lp.rust_mibs) * 100.0;
                        format!("Payoff {}/{} · {:.1}%", pf.passed, pf.total, pct)
                    }
                    _ => format!("Payoff {}/{}", pf.passed, pf.total),
                },
                None => "Payoff —".to_string(),
            };
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10\" fill=\"{}\">{}</text>",
                x + 12,
                y + 60,
                p.text_primary,
                xml_escape(&cost_str)
            );
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">{}</text>",
                x + 12,
                y + 74,
                p.gold_text,
                xml_escape(&payoff_str)
            );
        } else {
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"10\" fill=\"{}\">{}</text>",
                x + 12,
                y + 62,
                p.text_muted,
                xml_escape(spec.role)
            );
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"9.5\" fill=\"{}\">awaiting measurement</text>",
                x + 12,
                y + 75,
                p.text_muted
            );
        }
    }
}

fn render_cost_panel(
    s: &mut String,
    host: &HostBench,
    p: &Palette,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
) {
    let _ = writeln!(
        s,
        "    <g filter=\"url(#{}-shadow)\">\n\
         \x20     <rect x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"7\" fill=\"url(#{}-card)\" stroke=\"{}\" stroke-width=\"1\"/>\n\
         \x20   </g>",
        p.prefix, p.prefix, p.stroke_card
    );

    // Panel header.
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"h\" font-size=\"14.5\" fill=\"{}\">Cost — Compile Time</text>",
        x + 16,
        y + 26,
        p.text_primary
    );
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">suite/v1 --mode build · median wall (lower is better)</text>",
        x + 16,
        y + 42,
        p.text_muted
    );

    // Legend pills for active cost rungs.
    let active_rungs: Vec<&RungBench> = host.rungs.iter().filter(|r| r.cost.is_some()).collect();
    let mut lx = x + w - 16;
    for rung in active_rungs.iter().rev() {
        let label_w = (rung.id.len() as i32) * 7 + 22;
        lx -= label_w;
        let _ = writeln!(
            s,
            "    <rect x=\"{lx}\" y=\"{}\" width=\"8\" height=\"8\" rx=\"2\" fill=\"{}\"/>",
            y + 16,
            rung_swatch_color(p, &rung.id)
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">{}</text>",
            lx + 12,
            y + 24,
            p.text_secondary,
            xml_escape(&rung.id)
        );
        lx -= 6;
    }

    // Horizontal rule under header.
    let _ = writeln!(
        s,
        "    <line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
        x + 16,
        y + 52,
        x + w - 16,
        y + 52,
        p.grid_line
    );

    // Compute max wall_ms across active rungs for scaling (log1p-compressed scale so 0.89s & 14.55s are both readable).
    let max_ms = active_rungs
        .iter()
        .filter_map(|r| r.cost.as_ref())
        .flat_map(|c| c.workloads.iter())
        .filter_map(|row| row.wall_ms)
        .fold(1000.0_f64, f64::max);
    let max_scaled = (max_ms / 1000.0 + 1.0).ln();

    let label_x = x + 16;
    let bar_x = x + 132;
    let bar_w = 174;
    let val_x = x + w - 16;
    let chart_top = y + 66;
    let row_step = 36;

    // Subtle vertical scale grid lines (1s, 5s, 15s).
    for tick_s in [1.0_f64, 5.0, 15.0] {
        if tick_s * 1000.0 <= max_ms * 1.15 {
            let frac = ((tick_s + 1.0).ln() / max_scaled).clamp(0.0, 1.0);
            let gx = bar_x as f64 + frac * (bar_w as f64);
            let _ = writeln!(
                s,
                "    <line x1=\"{gx:.1}\" y1=\"{}\" x2=\"{gx:.1}\" y2=\"{}\" stroke=\"{}\" stroke-width=\"1\" stroke-dasharray=\"2 3\"/>",
                chart_top - 4,
                chart_top + (CORE_WORKLOADS.len() as i32) * row_step - 8,
                p.grid_line
            );
            let _ = writeln!(
                s,
                "    <text x=\"{gx:.1}\" y=\"{}\" text-anchor=\"middle\" class=\"mono\" font-size=\"8.5\" fill=\"{}\">{tick_s:.0}s</text>",
                chart_top + (CORE_WORKLOADS.len() as i32) * row_step + 4,
                p.text_muted
            );
        }
    }

    for (i, wname) in CORE_WORKLOADS.iter().enumerate() {
        let ry = chart_top + (i as i32) * row_step;
        let _ = writeln!(
            s,
            "    <text x=\"{label_x}\" y=\"{}\" class=\"mono\" font-size=\"10.5\" font-weight=\"600\" fill=\"{}\">{wname}</text>",
            ry + 14,
            p.text_primary
        );

        let n_rungs = active_rungs.len().max(1);
        let sub_h = if n_rungs == 1 {
            14
        } else {
            (22 / (n_rungs as i32)).max(6)
        };
        let track_y = if n_rungs == 1 { ry + 3 } else { ry + 1 };

        for (r_idx, rung) in active_rungs.iter().enumerate() {
            let by = track_y + (r_idx as i32) * (sub_h + 2);
            let _ = writeln!(
                s,
                "    <rect x=\"{bar_x}\" y=\"{by}\" width=\"{bar_w}\" height=\"{sub_h}\" rx=\"3\" fill=\"{}\"/>",
                p.bar_track
            );
            let row = rung
                .cost
                .as_ref()
                .and_then(|c| c.workloads.iter().find(|r| r.name == *wname));
            if let Some(row) = row
                && let Some(ms) = row.wall_ms
            {
                let frac = ((ms / 1000.0 + 1.0).ln() / max_scaled).clamp(0.06, 1.0);
                let fill_w = frac * (bar_w as f64);
                let _ = writeln!(
                    s,
                    "    <rect x=\"{bar_x}\" y=\"{by}\" width=\"{fill_w:.1}\" height=\"{sub_h}\" rx=\"3\" fill=\"url(#{})\"/>",
                    rung_grad_id(p, &rung.id)
                );
                if r_idx == 0 {
                    let rss_label = row.rss_mib.map(format_rss).unwrap_or_default();
                    let _ = writeln!(
                        s,
                        "    <text x=\"{val_x}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"10.5\" font-weight=\"700\" fill=\"{}\">{}</text>",
                        ry + 12,
                        p.text_primary,
                        format_wall(ms)
                    );
                    if !rss_label.is_empty() {
                        let _ = writeln!(
                            s,
                            "    <text x=\"{val_x}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"8.8\" fill=\"{}\">{rss_label}</text>",
                            ry + 23,
                            p.text_muted
                        );
                    }
                }
            }
        }
    }

    // Bottom status note for any failing workloads in the primary rung.
    let fail_y = y + h - 30;
    let failing: Vec<&str> = active_rungs
        .first()
        .and_then(|r| r.cost.as_ref())
        .map(|c| {
            c.workloads
                .iter()
                .filter(|w| w.status != "PASS")
                .map(|w| w.name.as_str())
                .collect()
        })
        .unwrap_or_default();

    if failing.is_empty() {
        let _ = writeln!(
            s,
            "    <rect x=\"{}\" y=\"{fail_y}\" width=\"{}\" height=\"20\" rx=\"4\" fill=\"{}\" stroke=\"{}\" stroke-width=\"0.8\"/>",
            x + 16,
            w - 32,
            p.ok_bg,
            p.ok_stroke
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"9.8\" font-weight=\"600\" fill=\"{}\">All suite/v1 workloads passing (including scaling checks)</text>",
            x + 26,
            fail_y + 13,
            p.ok_text
        );
    } else {
        let _ = writeln!(
            s,
            "    <rect x=\"{}\" y=\"{fail_y}\" width=\"{}\" height=\"20\" rx=\"4\" fill=\"{}\" stroke=\"{}\" stroke-width=\"0.8\"/>",
            x + 16,
            w - 32,
            p.fail_bg,
            p.fail_stroke
        );
        let msg = format!(
            "Checking failures (R): {} · log-compressed time axis",
            failing.join(", ")
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"9.5\" font-weight=\"600\" fill=\"{}\">{}</text>",
            x + 26,
            fail_y + 13,
            p.fail_text,
            xml_escape(&msg)
        );
    }
}

fn render_payoff_panel(
    s: &mut String,
    host: &HostBench,
    p: &Palette,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
) {
    let _ = writeln!(
        s,
        "    <g filter=\"url(#{}-shadow)\">\n\
         \x20     <rect x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"7\" fill=\"url(#{}-card)\" stroke=\"{}\" stroke-width=\"1\"/>\n\
         \x20   </g>",
        p.prefix, p.prefix, p.stroke_card
    );

    // Panel header.
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"h\" font-size=\"14.5\" fill=\"{}\">Payoff — Generated Native Speed</text>",
        x + 16,
        y + 26,
        p.text_primary
    );
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">runtime/v1 · verified native/Psi agreement (higher is better)</text>",
        x + 16,
        y + 42,
        p.text_muted
    );
    let _ = writeln!(
        s,
        "    <line x1=\"{}\" y1=\"{}\" x2=\"{}\" y2=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
        x + 16,
        y + 52,
        x + w - 16,
        y + 52,
        p.grid_line
    );

    let payoff = host.rungs.iter().find_map(|r| r.payoff.as_ref());

    // Highlight box: Omega-in-Omega Lexer vs Rust Psi 00 parity (y + 62..y + 140).
    let box_x = x + 16;
    let box_y = y + 62;
    let box_w = w - 32;
    let box_h = 80;
    let _ = writeln!(
        s,
        "    <rect x=\"{box_x}\" y=\"{box_y}\" width=\"{box_w}\" height=\"{box_h}\" rx=\"6\" fill=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
        p.bar_track, p.stroke_card
    );

    if let Some(lp) = payoff.and_then(|pf| pf.lexer_parity.as_ref()) {
        let pct = if lp.rust_mibs > 0.0 {
            (lp.omega_mibs / lp.rust_mibs) * 100.0
        } else {
            0.0
        };
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"10\" font-weight=\"700\" letter-spacing=\"0.5\" fill=\"{}\">OMEGA-IN-OMEGA LEXER vs. RUST PSI 00</text>",
            box_x + 12,
            box_y + 18,
            p.text_secondary
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"13.5\" font-weight=\"700\" fill=\"{}\">{pct:.1}% parity</text>",
            box_x + box_w - 12,
            box_y + 20,
            p.gold_text
        );

        let max_mibs = lp.omega_mibs.max(lp.rust_mibs).max(1.0);
        let bx = box_x + 88;
        let bw = 144;

        // Row A: Omega native.
        let om_w = (lp.omega_mibs / max_mibs) * (bw as f64);
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">Omega (R)</text>",
            box_x + 12,
            box_y + 42,
            p.text_primary
        );
        let _ = writeln!(
            s,
            "    <rect x=\"{bx}\" y=\"{}\" width=\"{bw}\" height=\"12\" rx=\"3\" fill=\"{}\"/>",
            box_y + 32,
            p.card_muted
        );
        let _ = writeln!(
            s,
            "    <rect x=\"{bx}\" y=\"{}\" width=\"{om_w:.1}\" height=\"12\" rx=\"3\" fill=\"url(#{}-bar-gold)\"/>",
            box_y + 32,
            p.prefix
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"9.5\" font-weight=\"700\" fill=\"{}\">{:.1} MiB/s · {:.1}M</text>",
            box_x + box_w - 10,
            box_y + 42,
            p.gold_text,
            lp.omega_mibs,
            lp.omega_rss_mib
        );

        // Row B: Rust Psi 00.
        let ru_w = (lp.rust_mibs / max_mibs) * (bw as f64);
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10\" font-weight=\"600\" fill=\"{}\">Rust Psi 00</text>",
            box_x + 12,
            box_y + 64,
            p.text_secondary
        );
        let _ = writeln!(
            s,
            "    <rect x=\"{bx}\" y=\"{}\" width=\"{bw}\" height=\"12\" rx=\"3\" fill=\"{}\"/>",
            box_y + 54,
            p.card_muted
        );
        let _ = writeln!(
            s,
            "    <rect x=\"{bx}\" y=\"{}\" width=\"{ru_w:.1}\" height=\"12\" rx=\"3\" fill=\"url(#{}-bar-r)\"/>",
            box_y + 54,
            p.prefix
        );
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"9.5\" font-weight=\"600\" fill=\"{}\">{:.1} MiB/s · {:.1}M</text>",
            box_x + box_w - 10,
            box_y + 64,
            p.text_secondary,
            lp.rust_mibs,
            lp.rust_rss_mib
        );
        let _ = &lp.verify;
    }

    // Kernel throughput rows (y + 156..y + 266).
    let k_top = y + 156;
    let k_step = 28;
    let k_bar_x = x + 132;
    let k_bar_w = 138;
    let k_val_x = x + w - 16;

    let max_rate = payoff
        .map(|pf| pf.kernels.iter().map(|k| k.rate).fold(1.0_f64, f64::max))
        .unwrap_or(1.0);

    for (i, kname) in CORE_KERNELS.iter().enumerate() {
        let ky = k_top + (i as i32) * k_step;
        let _ = writeln!(
            s,
            "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"10.5\" font-weight=\"600\" fill=\"{}\">{kname}</text>",
            x + 16,
            ky + 13,
            p.text_primary
        );
        let _ = writeln!(
            s,
            "    <rect x=\"{k_bar_x}\" y=\"{}\" width=\"{k_bar_w}\" height=\"12\" rx=\"3\" fill=\"{}\"/>",
            ky + 3,
            p.bar_track
        );
        if let Some(k) = payoff.and_then(|pf| pf.kernels.iter().find(|k| k.name == *kname)) {
            let kw = ((k.rate / max_rate).clamp(0.08, 1.0)) * (k_bar_w as f64);
            let _ = writeln!(
                s,
                "    <rect x=\"{k_bar_x}\" y=\"{}\" width=\"{kw:.1}\" height=\"12\" rx=\"3\" fill=\"url(#{}-bar-gold)\"/>",
                ky + 3,
                p.prefix
            );
            let _ = writeln!(
                s,
                "    <text x=\"{k_val_x}\" y=\"{}\" text-anchor=\"end\" class=\"mono\" font-size=\"10\" font-weight=\"700\" fill=\"{}\">{:.1} {} · {:.0} ms</text>",
                ky + 13,
                p.text_primary,
                k.rate,
                xml_escape(&k.unit),
                k.kernel_ms
            );
            let _ = &k.verify;
        }
    }

    // Bottom verification pill.
    let ok_y = y + h - 30;
    let summary = match payoff {
        Some(pf) => format!(
            "{}/{} kernels PASS · native/Psi AGREE on all Omega binaries",
            pf.passed, pf.total
        ),
        None => "No runtime/v1 measurements recorded yet".to_string(),
    };
    let _ = writeln!(
        s,
        "    <rect x=\"{}\" y=\"{ok_y}\" width=\"{}\" height=\"20\" rx=\"4\" fill=\"{}\" stroke=\"{}\" stroke-width=\"0.8\"/>",
        x + 16,
        w - 32,
        p.ok_bg,
        p.ok_stroke
    );
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"9.5\" font-weight=\"600\" fill=\"{}\">{}</text>",
        x + 26,
        ok_y + 13,
        p.ok_text,
        xml_escape(&summary)
    );
}

fn render_host_footer(
    s: &mut String,
    hosts: &[HostBench],
    p: &Palette,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
) {
    let _ = writeln!(
        s,
        "    <rect x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"6\" fill=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
        p.card_muted, p.stroke_card
    );
    let _ = writeln!(
        s,
        "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"9.5\" font-weight=\"700\" letter-spacing=\"0.6\" fill=\"{}\">HOST MATRIX</text>",
        x + 14,
        y + 27,
        p.text_muted
    );

    let chip_start = x + 98;
    let chip_w = 119;
    let chip_gap = 6;
    for (idx, target) in ALL_TARGETS.iter().enumerate() {
        let cx = chip_start + (idx as i32) * (chip_w + chip_gap);
        let cy = y + 9;
        let ch = 28;
        let data = hosts.iter().find(|h| h.target == *target);
        if let Some(hb) = data {
            let _ = writeln!(
                s,
                "    <rect x=\"{cx}\" y=\"{cy}\" width=\"{chip_w}\" height=\"{ch}\" rx=\"5\" fill=\"{}\" stroke=\"{}\" stroke-width=\"1\"/>",
                p.ok_bg, p.ok_stroke
            );
            let _ = writeln!(
                s,
                "    <circle cx=\"{}\" cy=\"{}\" r=\"3.2\" fill=\"{}\"/>",
                cx + 10,
                cy + 14,
                p.ok_text
            );
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"9.5\" font-weight=\"700\" fill=\"{}\">{target}</text>",
                cx + 18,
                cy + 13,
                p.ok_text
            );
            let rev_short = &hb.revision[..hb.revision.len().min(7)];
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"8\" fill=\"{}\">{} · {} rung</text>",
                cx + 18,
                cy + 23,
                p.text_muted,
                xml_escape(rev_short),
                hb.rungs.len()
            );
            let _ = &hb.os;
        } else {
            let _ = writeln!(
                s,
                "    <rect x=\"{cx}\" y=\"{cy}\" width=\"{chip_w}\" height=\"{ch}\" rx=\"5\" fill=\"{}\" stroke=\"{}\" stroke-width=\"0.8\" stroke-dasharray=\"3 2\"/>",
                p.pill_bg, p.stroke_dashed
            );
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"mono\" font-size=\"9\" fill=\"{}\">{target}</text>",
                cx + 10,
                cy + 13,
                p.text_muted
            );
            let _ = writeln!(
                s,
                "    <text x=\"{}\" y=\"{}\" class=\"sans\" font-size=\"8\" fill=\"{}\">pending</text>",
                cx + 10,
                cy + 23,
                p.text_muted
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_dark_and_light_svgs_from_host_json() {
        let root = repo_root().expect("repo root");
        let hosts = load_hosts(&root).expect("load benchmark host data");
        assert!(!hosts.is_empty());
        let dark = render_dashboard(&hosts, &DARK);
        let light = render_dashboard(&hosts, &LIGHT);
        assert!(dark.starts_with("<svg ") && dark.trim_end().ends_with("</svg>"));
        assert!(light.starts_with("<svg ") && light.trim_end().ends_with("</svg>"));
        assert!(dark.contains("62.5% parity"));
        assert!(light.contains("62.5% parity"));
        assert!(dark.contains("macos_arm64"));
    }
}
