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
