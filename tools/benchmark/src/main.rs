/*
   omega-bench compares one fixed workload under two explicit executables. We
   keep the ordering, oracle, declared inputs, and measurement boundary in a
   plan, then retain every warmup and measured observation in a new directory.
   A failed observation remains in the journal and prevents a success report.

   Compiler measurements include process startup, compilation, publication,
   and capture. Native execution is checked separately, outside that timer.
   Runtime process measurements use the same boundary. Sustained kernels may
   instead report an explicitly timed region with a checked checksum and work
   count; those values are labelled child-reported, never process timings.

   `omega-bench --help` lists the subcommands. `experiment.rs` prepares
   the workload, alternates the two executables, validates their results,
   and summarizes them. `process.rs` uses Omega's bounded child runner.
*/

mod cold_client;
mod experiment;
mod history;
mod pair_chart;
mod plan;
mod process;
mod profiling;
mod records;
mod statistics;
mod suite;

use std::path::Path;

fn html_text(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
}

fn main() {
    let mut arguments: Vec<_> = std::env::args_os().skip(1).collect();
    // A leading `--address-space-gib N` sets the Linux address-space cap for
    // every process this invocation measures; records name the value used.
    if arguments
        .first()
        .is_some_and(|argument| argument == "--address-space-gib")
    {
        let gibibytes = arguments
            .get(1)
            .and_then(|value| value.to_str())
            .and_then(|value| value.parse::<u64>().ok())
            .filter(|value| (1..=1 << 20).contains(value));
        let Some(gibibytes) = gibibytes else {
            eprintln!("omega-bench: --address-space-gib takes a whole number of GiB");
            std::process::exit(2);
        };
        process::set_address_space_limit(gibibytes << 30);
        arguments.drain(..2);
    }
    if arguments.len() == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
        println!(
            "Any command may start with --address-space-gib N (Linux address-space cap, default 64).
omega-bench compare <plan.json> <new-result-directory>\nomega-bench suite <suite.json> <new-result-directory>\nomega-bench validate <run-directory>\nomega-bench show <run-directory>\nomega-bench check <run-directory> <maximum-regression-percent>\nomega-bench history <old-run-directory> <new-run-directory>\nomega-bench profile <plan.json> <baseline|candidate> <wpr|perf-stat|perf-record|selected-bodies|stages> <new-result-directory>\nomega-bench chart <run-directory> <new-file.html>\n\nFor standardized compiler throughput and scaling benchmarks (suite/v1), use the Omega Psi runner in tools/bench/ (see tools/bench/README.md)."
        );
        return;
    }
    let command = arguments.first().and_then(|argument| argument.to_str());
    if arguments.len() == 3 && command == Some("history") {
        match history::compare(Path::new(&arguments[1]), Path::new(&arguments[2])).and_then(
            |report| serde_json::to_string_pretty(&report).map_err(|error| error.to_string()),
        ) {
            Ok(report) => {
                println!("{report}");
                return;
            }
            Err(error) => {
                eprintln!("omega-bench: {error}");
                std::process::exit(1);
            }
        }
    }
    if arguments.len() == 5 && command == Some("profile") {
        let result = arguments[2]
            .to_str()
            .zip(arguments[3].to_str())
            .ok_or("profile arguments must be UTF-8".to_owned())
            .and_then(|(role, backend)| {
                profiling::run(
                    Path::new(&arguments[1]),
                    role,
                    backend,
                    Path::new(&arguments[4]),
                )
            });
        match result {
            Ok(true) => {
                println!("profile complete");
                return;
            }
            Ok(false) => {
                eprintln!("profile unavailable or failed; inspect profile.json");
                std::process::exit(2);
            }
            Err(error) => {
                eprintln!("omega-bench: {error}");
                std::process::exit(1);
            }
        }
    }
    if arguments.len() == 3 && command == Some("chart") {
        let output = Path::new(&arguments[2]);
        let result = records::validate(Path::new(&arguments[1]))
            .and_then(|run| pair_chart::render(&run))
            .and_then(|chart| experiment::write_new(output, chart.as_bytes()));
        if let Err(error) = result {
            eprintln!("omega-bench: {error}");
            std::process::exit(1);
        }
        println!("Chart written to {}", output.display());
        return;
    }
    if arguments.len() == 2 && matches!(command, Some("validate" | "show")) {
        match records::validate(Path::new(&arguments[1])) {
            Ok(run) => {
                if command == Some("show") {
                    print!("{}", records::markdown(&run));
                } else {
                    println!("validated {}", run.plan.name);
                }
                return;
            }
            Err(error) => {
                eprintln!("omega-bench: {error}");
                std::process::exit(1);
            }
        }
    }
    if arguments.len() == 3 && command == Some("check") {
        let result = records::validate(Path::new(&arguments[1])).and_then(|run| {
            let budget = arguments[2]
                .to_str()
                .ok_or("invalid regression budget")?
                .parse::<f64>()
                .map_err(|error| error.to_string())?;
            records::regression_exit(&run.report, budget)
        });
        match result {
            Ok(code) => {
                println!(
                    "{}",
                    match code {
                        0 => "within budget",
                        3 => "regression",
                        _ => "inconclusive",
                    }
                );
                std::process::exit(i32::from(code));
            }
            Err(error) => {
                eprintln!("omega-bench: {error}");
                std::process::exit(1);
            }
        }
    }
    if arguments.len() == 3 && command == Some("suite") {
        match suite::run(Path::new(&arguments[1]), Path::new(&arguments[2])) {
            Ok(()) => return,
            Err(error) => {
                eprintln!("omega-bench: {error}");
                std::process::exit(1);
            }
        }
    }
    if arguments.len() != 3 || arguments[0] != "compare" {
        eprintln!("usage: omega-bench compare <plan.json> <new-result-directory>");
        std::process::exit(2);
    }
    match experiment::compare(Path::new(&arguments[1]), Path::new(&arguments[2])) {
        Ok(report) => {
            let (scale, unit) = if report.metric == "reported_work_ns_per_unit" {
                (1.0, "ns/unit")
            } else {
                (1_000_000.0, "ms")
            };
            println!("{}: {}", report.name, report.metric);
            println!(
                "baseline median {:.3} {unit}; candidate median {:.3} {unit}",
                report.comparison.baseline.median / scale,
                report.comparison.candidate.median / scale
            );
            println!(
                "paired change {:+.2}%; difference 95% bootstrap interval [{:.3}, {:.3}] {unit}: {}",
                report
                    .comparison
                    .paired_percent_change
                    .as_ref()
                    .map_or(0.0, |change| change.median),
                report.comparison.median_difference_bootstrap_95[0] / scale,
                report.comparison.median_difference_bootstrap_95[1] / scale,
                report.comparison.interpretation
            );
            println!("records: {}", Path::new(&arguments[2]).display());
        }
        Err(error) => {
            eprintln!("omega-bench: {error}");
            std::process::exit(1);
        }
    }
}
