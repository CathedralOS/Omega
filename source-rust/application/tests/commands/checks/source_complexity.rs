//! Compare entry reports with the interpreter's own schedule-1 charge profiles.
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/complexity/valid/traversal"
);

fn omega(project: &Path, options: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(project)
        .args(options)
        .arg("build.omg")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{options:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn inspect(machine: &str) -> String {
    omega(
        Path::new(FIXTURE),
        &["source", "complexity", "--machine", machine],
    )
}

fn ceiling(report: &str) -> u64 {
    report
        .split_once("(at maxima: ")
        .unwrap_or_else(|| panic!("{report}"))
        .1
        .split_once(')')
        .unwrap()
        .0
        .parse()
        .unwrap()
}

#[test]
fn reopened_psi_needs_no_source_or_checker_context() {
    let scratch = TemporaryDirectory::create("complexity-psi", false).unwrap();
    let file = scratch.path().join("search.psi");
    omega(
        Path::new(FIXTURE),
        &[
            "psi",
            "inspect",
            "--machine",
            "repeated",
            "--output",
            file.to_str().unwrap(),
        ],
    );
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&fs::read(file).unwrap()).unwrap();
    let module = artifact.semantic_module();
    let expected = inspect("repeated");
    assert_eq!(
        omega_source::complexity::report(module, None, None),
        expected
    );

    // Measure the opt-in consumer separately from publication and decoding.
    let started = std::time::Instant::now();
    for _ in 0..100 {
        std::hint::black_box(omega_source::complexity::report(module, None, None));
    }
    eprintln!(
        "100 reports over one published entry: {:?}",
        started.elapsed()
    );
}

#[test]
fn pair_visits_and_cross_machine_products_are_distinct() {
    let pairs = inspect("pairs");
    assert!(
        pairs.contains("120 unordered distinct index pairs"),
        "{pairs}"
    );
    assert!(ceiling(&pairs) > 120);
    assert!(!pairs.contains("repeated traversal"));
    let repeated = inspect("repeated");
    assert!(
        repeated.contains("arg1 × m1.arg2") && repeated.contains("512 visits"),
        "{repeated}"
    );
    for expected in ["repeated", "lookup", "search", "op "] {
        assert!(repeated.contains(expected), "{repeated}");
    }
    let single = inspect("single");
    assert!(
        !single.contains("repeated traversal") && single.contains("traversal"),
        "{single}"
    );
}

#[test]
fn inspection_and_analysis_share_the_publication_boundary() {
    let path = Path::new(FIXTURE).join("../../invalid/recursion/main.omg");
    let invoke = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(args)
            .args(["--machine", "recurse"])
            .arg(&path)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };
    let inspection = invoke(&["psi", "inspect"]);
    let analysis = invoke(&["source", "complexity"]);
    assert_eq!(analysis.status, inspection.status);
    if inspection.status.success() {
        assert!(String::from_utf8_lossy(&analysis.stdout).contains("recursive call"));
    } else {
        assert!(analysis.stdout.is_empty());
        assert_eq!(analysis.stderr, inspection.stderr);
    }
}

#[test]
fn unknowns_stay_unknown_and_budgets_are_opt_in() {
    let wait = inspect("waiting");
    assert!(
        wait.contains("No finite response guarantee") && wait.contains("boundary"),
        "{wait}"
    );
    let foreign = inspect("missing");
    assert!(
        foreign.contains("missing foreign summary") && !foreign.contains("Work ceiling"),
        "{foreign}"
    );
    assert!(inspect("overflow").contains("logical work overflow"));
    let missing = inspect("borrowed");
    assert!(
        missing.contains("Unknown maximum") && !missing.contains("Work ceiling"),
        "{missing}"
    );
    let project = Path::new(FIXTURE);
    let exhausted = omega(project, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(
        exhausted.contains("analysis limit exhausted") && !exhausted.contains("Work ceiling"),
        "{exhausted}"
    );
    let small = omega(project, &["source", "complexity", "--budget", "5"]);
    assert!(small.contains("overrun not established"), "{small}");
    let sufficient = omega(project, &["source", "complexity", "--budget", "100000"]);
    assert!(sufficient.contains("covered by ceiling"), "{sufficient}");
    assert!(!inspect("cleanup").contains("Budget"));
}

#[test]
fn failing_call_keeps_later_helper_without_claiming_a_total() {
    let scratch = TemporaryDirectory::create("partial-work", false).unwrap();
    let root = scratch.path();
    let fixture = Path::new(FIXTURE);
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helpers, _) = definitions.split_once("machine main()").unwrap();
    fs::write(
        root.join("main.omg"),
        format!("{helpers}machine main() {{ missing(); pairs(16); }}\n"),
    )
    .unwrap();
    let report = omega(root, &["source", "complexity", "--budget", "999999"]);
    assert!(report.contains("missing foreign summary"), "{report}");
    assert!(
        report.contains("Partial evidence") && report.contains("::pairs["),
        "{report}"
    );
    assert!(
        report.contains(&format!("≤ {} units", ceiling(&inspect("pairs")))),
        "{report}"
    );
    assert!(!report.contains("Work ceiling") && !report.contains("covered by ceiling"));
    let helper = omega(root, &["source", "complexity", "--helper", "pairs"]);
    assert_eq!(ceiling(&helper), ceiling(&inspect("pairs")));
    let limited = omega(root, &["source", "complexity", "--analysis-limit", "1"]);
    assert!(!limited.contains("::pairs["), "{limited}");
}

fn compare(body: &str, exact: bool) -> u64 {
    let scratch = TemporaryDirectory::create("complexity", false).unwrap();
    let root = scratch.path();
    let fixture = Path::new(FIXTURE);
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helpers, _) = definitions.split_once("machine main()").unwrap();
    fs::write(
        root.join("main.omg"),
        format!("{helpers}machine main() {{ {body} }}\n"),
    )
    .unwrap();
    measure(root, body, exact)
}

fn measure(root: &Path, body: &str, exact: bool) -> u64 {
    fs::create_dir(root.join("inputs")).unwrap();
    fs::write(root.join("inputs/one.stdin"), []).unwrap();
    let report = omega(root, &["source", "complexity"]);
    let ordinary = omega(root, &["run", "--inputs", "inputs", "--outputs", "results"]);
    assert!(!ordinary.contains("Advisory Psi"));
    let usage = fs::read_to_string(root.join("results/one.psi.work.tsv")).unwrap();
    assert!(
        fs::read_to_string(root.join("results/results.tsv"))
            .unwrap()
            .contains("one\treturn")
    );
    assert!(usage.contains("program_fingerprint\t"));
    if body == "outer(4);" {
        assert!(usage.contains("branch\t"), "{usage}");
    }
    assert!(usage.contains("WorkScheduleIdentity(1)") && report.contains("schedule 1"));
    let measured: u64 = usage
        .lines()
        .find_map(|row| row.strip_prefix("work_used\t"))
        .unwrap()
        .parse()
        .unwrap();
    let maximum = ceiling(&report);
    eprintln!("{body} observed {measured}, ceiling {maximum}");
    assert!(
        measured <= maximum && (!exact || measured == maximum),
        "{body} {usage} {report}"
    );
    measured
}

#[test]
fn branch_cleanup_and_backedge_charges_match_the_meter() {
    let branch = inspect("branch");
    assert!(branch.contains("cleanup call"), "{branch}");
    compare("branch(false);", true);
    compare("clean_each(3);", true);
    compare("forward(0, 8);", true);
}

#[test]
fn scale_traversals_including_early_return() {
    for size in [0, 4, 16] {
        compare(&format!("pairs({size});"), false);
        let repeated = compare(&format!("repeated({size},{size});"), false);
        let single = compare(&format!("single({size},{size});"), false);
        if size == 16 {
            assert!(repeated > single);
        }
    }
}

#[test]
fn mutually_exclusive_calls_share_analysis_but_pay_for_execution() {
    let shared = Path::new(FIXTURE).with_file_name("shared");
    let report = |machine: &str| {
        omega(
            &shared,
            &[
                "source",
                "complexity",
                "--machine",
                machine,
                "--analysis-limit",
                "2000",
            ],
        )
    };
    let shallow = report("layer_8");
    let deep = report("layer_16");
    // Each layer pays for the branch, one call and its return. Both
    // alternative sites must be explored, but only one runs on any path.
    assert_eq!(ceiling(&shallow), 33);
    assert_eq!(ceiling(&deep), 65);

    // The shared leaf can itself contain a loop. Keep distinct attribution
    // until the display limit, then reuse only the context-matched cost.
    let scratch = TemporaryDirectory::create("shared-loop", false).unwrap();
    let root = scratch.path();
    fs::copy(shared.join("build.omg"), root.join("build.omg")).unwrap();
    let source = fs::read_to_string(shared.join("main.omg")).unwrap();
    let source = source.replace("{ flag }", "{ tick(3); flag }");
    fs::write(
        root.join("main.omg"),
        format!(
            "{source}\nmachine tick(count: u64) terminates by count {{
            transition count == 0 {{ true -> {{}}, false -> tick(count - 1) }}
        }}\n"
        ),
    )
    .unwrap();
    let traced = omega(root, &["source", "complexity", "--machine", "layer_16"]);
    assert!(traced.contains("further attribution omitted"), "{traced}");
    assert_eq!(ceiling(&traced), 99);
}

#[test]
fn escape_literals_have_a_fixed_inner_count_while_borrowed_lengths_vary() {
    let fixed = inspect("escape_lines");
    assert!(
        fixed.contains("fixed inner traversal")
            && fixed.contains("inner visit bound 2 per outer iteration"),
        "{fixed}"
    );
    assert!(!fixed.contains("repeated traversal"), "{fixed}");
    let variable = inspect("variable_copy");
    assert!(
        variable.contains("repeated traversal") && variable.contains("maximum unknown"),
        "{variable}"
    );
    assert!(!variable.contains("fixed inner"), "{variable}");
    let mixed = inspect("mixed_copies");
    assert!(
        mixed.contains("inner visit bound 1") && mixed.contains("inner visit bound 4"),
        "{mixed}"
    );
    let changing = inspect("changing_copy");
    assert!(
        changing.contains("Unknown: changing byte length on loop backedge")
            && !changing.contains("Work ceiling"),
        "{changing}"
    );
    compare("mixed_copies(3);", false);
    let small = compare("escape_lines(4);", false);
    let medium = compare("escape_lines(8);", false);
    let large = compare("escape_lines(16);", false);
    assert_eq!(large - medium, 2 * (medium - small));
}

#[test]
fn compare_roots_requires_complete_matching_evidence() {
    let fixture = Path::new(FIXTURE);
    let same = omega(
        fixture,
        &[
            "source",
            "complexity",
            "--compare",
            "build.omg",
            "--machine",
            "repeated",
        ],
    );
    assert!(same.contains("Unchanged advisory evidence"), "{same}");
    let scratch = TemporaryDirectory::create("compare-roots", false).unwrap();
    let root = scratch.path();
    fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    fs::write(
        root.join("main.omg"),
        source.replace("owners <= 32", "owners <= 64"),
    )
    .unwrap();
    for (machine, reason) in [
        ("repeated", "work ceiling increased"),
        ("missing", "incomplete analysis"),
        ("computed", "incomplete analysis"),
        ("projected", "incomplete analysis"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(root)
            .args(["source", "complexity", "--machine", machine, "--compare"])
            .arg(fixture.join("build.omg"))
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(1),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            text.contains(&format!("Review required · {reason}")),
            "{text}"
        );
        assert_eq!(text.matches("Advisory Psi").count(), 2, "{text}");
    }
}

#[test]
fn incomplete_self_comparisons_never_clear_review() {
    let assert_incomplete_self_compare =
        |project: &Path, extra_args: &[&str], expected_marker: &str| {
            let output = Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(project)
                .args(["source", "complexity"])
                .args(extra_args)
                .args(["--compare", "build.omg", "build.omg"])
                .stdin(Stdio::null())
                .output()
                .unwrap();
            let text = String::from_utf8(output.stdout).unwrap();
            assert_eq!(
                output.status.code(),
                Some(1),
                "{extra_args:?}: {text} {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                text.contains("Review required · incomplete analysis"),
                "{extra_args:?}: {text}"
            );
            assert!(
                text.contains(expected_marker),
                "{extra_args:?}: expected {expected_marker:?} in {text}"
            );
            assert_eq!(text.matches("Advisory Psi").count(), 2, "{text}");
        };

    let fixture = Path::new(FIXTURE);
    for (machine, expected_marker) in [
        ("waiting", "No finite response guarantee"),
        ("overflow", "logical work overflow"),
        ("changing_copy", "changing byte length on loop backedge"),
    ] {
        assert_incomplete_self_compare(fixture, &["--machine", machine], expected_marker);
    }

    // Exhausted --analysis-limit on a valid entry must never clear review.
    assert_incomplete_self_compare(
        fixture,
        &["--analysis-limit", "1"],
        "analysis limit exhausted",
    );

    // Truncated attribution must never clear review even when both numeric ceilings match.
    let shared = Path::new(FIXTURE).with_file_name("shared");
    let truncated_scratch = TemporaryDirectory::create("compare-truncated", false).unwrap();
    let truncated_root = truncated_scratch.path();
    fs::copy(shared.join("build.omg"), truncated_root.join("build.omg")).unwrap();
    let shared_source = fs::read_to_string(shared.join("main.omg")).unwrap();
    let shared_source = shared_source.replace("{ flag }", "{ tick(3); flag }");
    fs::write(
        truncated_root.join("main.omg"),
        format!(
            "{shared_source}\nmachine tick(count: u64) terminates by count {{
            transition count == 0 {{ true -> {{}}, false -> tick(count - 1) }}
        }}\n"
        ),
    )
    .unwrap();
    assert_incomplete_self_compare(
        truncated_root,
        &["--machine", "layer_16"],
        "further attribution omitted",
    );

    // A library/package root with no executable entry and no --machine must never clear review.
    let library_scratch = TemporaryDirectory::create("compare-library-entry", false).unwrap();
    let library_root = library_scratch.path();
    fs::write(
        library_root.join("build.omg"),
        "use lib.omg as lib;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"library_only\" };\n}\n",
    )
    .unwrap();
    fs::write(
        library_root.join("lib.omg"),
        "machine helper(value: u64) -> u64 {\n    value\n}\n",
    )
    .unwrap();
    assert_incomplete_self_compare(
        library_root,
        &[],
        "Unknown: no executable entry. Select --machine.",
    );
}

#[test]
fn comparison_follows_length_inputs_across_calls() {
    let records = inspect("rotate");
    assert!(
        records.contains("Symbolic work") && !records.contains("Comparison incomplete"),
        "{records}"
    );
    let fixture = Path::new(FIXTURE);
    let definitions = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let (helpers, _) = definitions.split_once("machine main()").unwrap();
    let baseline = TemporaryDirectory::create("independent-lengths", false).unwrap();
    let current = TemporaryDirectory::create("repeated-length", false).unwrap();
    let before = baseline.path();
    let after = current.path();
    for (root, second, work) in [(before, "second", 542), (after, "first", 3902)] {
        let body = r#"runner("1234567890123456", "a");"#;
        let helpers = helpers.replace(
            "search_each(first.length, second.length)",
            &format!("search_each(first.length, {second}.length)"),
        );
        fs::copy(fixture.join("build.omg"), root.join("build.omg")).unwrap();
        fs::write(
            root.join("main.omg"),
            format!("{helpers}machine main() {{ {body} }}"),
        )
        .unwrap();
        assert_eq!(measure(root, body, false), work);
    }
    for (base, head, machine, status) in [
        (before, before, "runner", 0),
        (before, after, "runner", 1),
        (after, before, "runner", 1),
        (before, after, "forwarded", 1),
        (before, after, "main", 1),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(head)
            .args(["source", "complexity", "--machine", machine, "--compare"])
            .arg(base.join("build.omg"))
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stdout).unwrap();
        assert_eq!(
            output.status.code(),
            Some(status),
            "{text} {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let expected = match (machine, status) {
            (_, 0) => "Unchanged advisory evidence",
            ("main", _) => "work ceiling increased",
            _ => "entry, attribution or expression changed",
        };
        assert!(text.contains(expected), "{text}");
        if machine == "forwarded" {
            assert!(
                text.contains("length(view2) × length(view1)")
                    && text.contains("length(view2) × length(view2)"),
                "{text}"
            );
        }
    }
}

#[test]
fn innermost_site_counts_all_enclosing_traversals() {
    let report = inspect("nested_driver");
    assert!(
        report.contains("4 × 3 × 2") && report.contains("maximum 24 visits per site"),
        "{report}"
    );
    assert_eq!(compare("outer(4);", true), 636);
    let pairs = inspect("repeated_pairs");
    assert!(
        pairs.contains("arg1 × choose(16, 2)")
            && pairs.contains("maximum 360 visits to unordered distinct index pairs"),
        "{pairs}"
    );
    compare("repeated_pairs(3);", false);
}

#[test]
fn deep_shared_calls_keep_a_single_budget_and_a_hard_nesting_limit() {
    use std::fmt::Write;
    let scratch = TemporaryDirectory::create("bounded-nesting", false).unwrap();
    let root = scratch.path();
    fs::copy(Path::new(FIXTURE).join("build.omg"), root.join("build.omg")).unwrap();
    let mut source = String::from("machine layer_0(flag: bool) -> bool { flag }\n");
    for depth in 1..=192 {
        let previous = depth - 1;
        writeln!(source,"machine layer_{depth}(flag: bool) -> bool {{ transition flag {{ true -> layer_{previous}(!flag), _ -> layer_{previous}(flag) }} }}").unwrap();
    }
    source.push_str("machine main() { _ = layer_192(false); }\n");
    fs::write(root.join("main.omg"), source).unwrap();
    let report = |depth, limit| {
        omega(
            root,
            &[
                "source",
                "complexity",
                "--machine",
                &format!("layer_{depth}"),
                "--analysis-limit",
                limit,
            ],
        )
    };
    for depth in [32, 64, 128] {
        let result = report(depth, "6000");
        assert_eq!(ceiling(&result), 4 * depth + 1);
    }
    let low = report(128, "4600");
    assert!(
        low.contains("analysis limit exhausted") && !low.contains("Work ceiling"),
        "{low}"
    );
    let deep = report(192, "2000000");
    assert!(
        deep.contains("analysis nesting limit exhausted") && !deep.contains("Work ceiling"),
        "{deep}"
    );
}

#[test]
fn native_readback_is_opt_in_and_target_scoped() {
    let scratch = TemporaryDirectory::create("memory-stats", false).unwrap();
    let build = |target: &str, flags: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(FIXTURE)
            .args(["build", "--target", target, "--build-dir"])
            .arg(scratch.path().join(target))
            .args(flags)
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{text}");
        text
    };
    assert!(!build("macos_arm64", &[]).contains("native-memory"));
    let text = build("macos_arm64", &["--stats"]);
    for marker in [
        "native-memory artifact=",
        "entry-stack known_bytes=",
        "peak_path=m",
        "largest_slot_bytes=",
        "store_count=",
        "distinct_bytes=",
    ] {
        assert!(text.contains(marker), "{marker} absent in {text}");
    }
    let other = build("linux_x86_64", &["--stats"]);
    assert!(
        other.contains("transfer widths unavailable") && !other.contains("store_count="),
        "{other}"
    );
}

#[test]
fn branch_counts_are_local_to_the_executing_machine() {
    let scratch = TemporaryDirectory::create("branch-visits", false).unwrap();
    let root = scratch.path();
    fs::copy(Path::new(FIXTURE).join("build.omg"), root.join("build.omg")).unwrap();
    let mut source = String::new();
    for name in ["first", "second", "unused"] {
        source.push_str(&format!("machine {name}(n: u64) terminates by n {{ transition n == 0 {{ true -> {{}}, false -> {{ {name}(n - 1) }} }} }}\n"));
    }
    source.push_str("machine main() { first(2); second(3); }\n");
    fs::write(root.join("main.omg"), source).unwrap();
    fs::create_dir(root.join("inputs")).unwrap();
    fs::write(root.join("inputs/one.stdin"), []).unwrap();
    omega(root, &["run", "--inputs", "inputs", "--outputs", "results"]);
    let work = fs::read_to_string(root.join("results/one.psi.work.tsv")).unwrap();
    let mut counts = work
        .lines()
        .filter(|l| l.starts_with("branch\t"))
        .map(|l| l.rsplit_once('\t').unwrap().1.parse::<u64>().unwrap())
        .collect::<Vec<_>>();
    counts.sort_unstable();
    assert_eq!(counts, [1, 1, 2, 3], "{work}");
}
