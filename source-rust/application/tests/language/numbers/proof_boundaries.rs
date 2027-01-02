// Source-to-image checks for mathematical evidence and dependent structural paths.
use super::program::{self, observations::project};
use std::fs;
use std::process::{Command, Stdio};

const PAIR: &str = include_str!("../../fixtures/proof_boundaries/run/projected_pair/main.omg");

pub(super) fn rejected(source: &str) -> String {
    let (output, report) = program::invoke(source, &["--check", "--every-validator"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    let diagnostic = report.to_ascii_lowercase();
    for unexpected in [
        "internal compiler error",
        "panicked",
        "stack overflow",
        "ice:",
    ] {
        assert!(!diagnostic.contains(unexpected), "{report}");
    }
    report
}

fn refuse_change(source: &str, original: &str, replacement: &str, expected: &str) {
    assert_eq!(source.matches(original).count(), 1);
    let report = rejected(&source.replace(original, replacement));
    assert!(report.contains(expected), "{report}");
}

const DISABLE_ALL_BUILD: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "proof_boundaries" };
    Optimizations::disable_all(@mutable builder.optimizations);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

pub(super) fn checked_image(source: &str, optimize: bool) -> Vec<u8> {
    let scratch = project::stage(
        "proof-boundaries",
        &[
            ("main.omg", source),
            ("build_disabled.omg", DISABLE_ALL_BUILD),
        ],
    );
    let directory = scratch.path();
    let psi = project::omega(directory, &["run", "main.omg"]);
    assert!(psi.status.success(), "{psi:?}");
    assert!(
        psi.stdout.is_empty() && psi.stderr.is_empty(),
        "unexpected Psi output: {psi:?}"
    );
    let manifest = if optimize {
        "main.omg"
    } else {
        "build_disabled.omg"
    };
    let arguments = [
        "build",
        "--every-validator",
        "--build-dir",
        "product",
        "--report-file",
        "report",
        manifest,
    ];
    let build = project::omega(directory, &arguments);
    assert!(build.status.success(), "{build:?}");
    let report = fs::read_to_string(directory.join("report")).unwrap();
    let path = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .expect(&report);
    let executable = directory.join(path);
    let native = Command::new(&executable)
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, psi.stdout, "native stdout");
    assert_eq!(native.stderr, psi.stderr, "native stderr");
    fs::read(executable).unwrap()
}

#[test]
fn erasing_a_parameter_and_argument_leaves_the_native_image_unchanged() {
    let plain = PAIR
        .replace(", proof [erased]: i32", "")
        .replace(", 1935827731", "");
    assert!(!plain.contains("proof") && !plain.contains("1935827731"));
    for optimize in [false, true] {
        let with_proof = checked_image(PAIR, optimize);
        let without_proof = checked_image(&plain, optimize);
        assert!(
            with_proof == without_proof,
            "erased argument changed native image, optimize={optimize}"
        );
    }
}

#[test]
fn an_erased_formal_cannot_supply_storage_return_or_control_flow() {
    for expression in [
        "proof",
        "Pair { low: proof, high: pair.high }.high",
        "transition proof == 0 { true -> 1, false -> 2 }",
    ] {
        refuse_change(
            PAIR,
            "{ pair.high }",
            &format!("{{ {expression} }}"),
            "runtime use of an erased binding",
        );
    }
}

#[test]
fn projected_requirements_keep_both_sibling_paths() {
    refuse_change(
        PAIR,
        "pick(packet.right",
        "pick(packet.left",
        "packet.left.low < packet.left.high",
    );
    refuse_change(
        PAIR,
        "right: Pair { low: 3",
        "right: Pair { low: 8",
        "cannot prove requires contract for call forward",
    );
}

pub(super) fn checked_image_with_expected_warning(
    source: &str,
    optimize: bool,
    expected_warning: Option<&str>,
) -> Vec<u8> {
    let scratch = project::stage(
        "proof-boundaries",
        &[
            ("main.omg", source),
            ("build_disabled.omg", DISABLE_ALL_BUILD),
        ],
    );
    let directory = scratch.path();
    let psi = project::omega(directory, &["run", "main.omg"]);
    assert!(psi.status.success(), "{psi:?}");
    let psi_stderr = String::from_utf8_lossy(&psi.stderr);
    match expected_warning {
        Some(expected) => {
            assert!(
                psi.stdout.is_empty() && psi_stderr.contains(expected),
                "expected Psi warning `{expected}`, got: {psi:?}"
            );
        }
        None => {
            assert!(
                psi.stdout.is_empty() && psi.stderr.is_empty(),
                "unexpected Psi output: {psi:?}"
            );
        }
    }
    let manifest = if optimize {
        "main.omg"
    } else {
        "build_disabled.omg"
    };
    let arguments = [
        "build",
        "--every-validator",
        "--build-dir",
        "product",
        "--report-file",
        "report",
        manifest,
    ];
    let build = project::omega(directory, &arguments);
    assert!(build.status.success(), "{build:?}");
    let report = fs::read_to_string(directory.join("report")).unwrap();
    let path = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .expect(&report);
    let executable = directory.join(path);
    let native = Command::new(&executable)
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, psi.stdout, "native stdout");
    assert!(native.stderr.is_empty(), "native stderr: {native:?}");
    fs::read(executable).unwrap()
}

#[test]
fn mathematical_assumptions_cannot_decide_runtime_branches_or_results() {
    let source = "boundary let decide(): bool8;
        machine main() { transition true { true -> yes(), _ -> no() }
            machine yes() {} machine no() {} }";
    checked_image_with_expected_warning(source, true, Some("boundary claim `decide`"));
    for replacement in [
        "match decide() { true -> yes(), _ -> no() };",
        "let result: bool8 = decide(); transition result { true -> yes(), _ -> no() }",
    ] {
        refuse_change(
            source,
            "transition true { true -> yes(), _ -> no() }",
            replacement,
            "has no executable realization",
        );
    }
}

#[test]
fn direct_recursion_cannot_hide_a_negative_function_field() {
    let source = "data Children = machine(index: u64) -> Tree;
        data Tree { case Leaf; case Next(prev: Tree); case Branch(children: Children); }
        machine main() {}";
    checked_image(source, true);
    checked_image(&source.replace("case Next(prev: Tree);", ""), true);
    for input in ["Tree", "[Tree; 2]"] {
        refuse_change(
            source,
            "index: u64",
            &format!("index: {input}"),
            "not strictly positive",
        );
    }
}

#[test]
fn choice_boundary_let_cannot_materialize_or_drive_constant_arm_control_flow() {
    let source = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Flag {
    case No;
    case Yes;
}

public boundary let choose<
    u: |proof|::Level,
    Carrier: |proof|::Type<u>
>(
    inhabited: |proof|::Squash<Carrier>
): Carrier;

public let choose_flag(): Flag = choose::<0, Flag>(|proof|::squash::<Flag>(Flag::Yes));

machine main() {
    transition true { true -> yes(), _ -> no() }
    machine yes() {}
    machine no() {}
}
"#;
    // Declaring a mathematical assumption (and a checked proof-side equation
    // calling it) with no executable demand compiles cleanly in both Psi and
    // native builds with zero provider lookup and emits the standing axiom warning.
    checked_image_with_expected_warning(source, true, Some("boundary claim `choose`"));

    for replacement in [
        "let picked: Flag = choose_flag(); transition picked { Flag::Yes -> yes(), Flag::No -> no() }",
        // Choice-driven control flow with identical constant arms must still reject.
        "let constant_out: i32 = match choose_flag() { Flag::Yes -> 1, Flag::No -> 1 }; transition constant_out == 1 { true -> yes(), _ -> no() }",
        "let picked: Flag = choose_flag(); transition picked { Flag::Yes -> yes(), Flag::No -> yes() }",
    ] {
        let report =
            rejected(&source.replace("transition true { true -> yes(), _ -> no() }", replacement));
        assert!(
            report.contains("has no executable realization"),
            "expected no-executable-realization rejection, got:\n{report}"
        );
        assert!(
            !report.to_ascii_lowercase().contains("provider"),
            "mathematical axiom must never trigger executable provider lookup:\n{report}"
        );
    }

    // Direct runtime call to `choose` also rejects cleanly with zero provider lookup.
    let direct_runtime = rejected(&source.replace(
        "transition true { true -> yes(), _ -> no() }",
        "let picked: Flag = choose::<0, Flag>(|proof|::squash::<Flag>(Flag::Yes)); transition picked { Flag::Yes -> yes(), Flag::No -> no() }",
    ));
    assert!(
        !direct_runtime.to_ascii_lowercase().contains("provider"),
        "direct runtime use of mathematical axiom must never trigger provider lookup:\n{direct_runtime}"
    );
}

#[test]
fn transparent_machine_equation_unfolds_and_runs_while_braced_machine_stays_opaque() {
    // Positive twin: transparent `square` unfolds in contracts, realizes on
    // demand, and agrees between Psi and native execution.
    let transparent = r#"
machine square(x: u32) -> u32
requires x <= 1000u32
= x * x;

machine check_square(n: u32) -> u32
requires n <= 1000u32
ensures result == n * n
{
    square(n)
}

machine main() crashes? Trap {
    let v: u32 = check_square(7u32);
    match v == 49u32 {
        true -> {},
        false -> { crash Trap; }
    };
}
"#;
    checked_image(transparent, true);

    // Negative twin: equally pure braced `braced_square` without `ensures`
    // stays opaque behind its contract and cannot prove `result == n * n`.
    let braced = r#"
machine braced_square(x: u32) -> u32
requires x <= 1000u32
{
    x * x
}

machine check_square(n: u32) -> u32
requires n <= 1000u32
ensures result == n * n
{
    braced_square(n)
}

machine main() {}
"#;
    let report = rejected(braced);
    assert!(
        report.contains("cannot prove ensures contract"),
        "expected braced machine opacity refusal, got:\n{report}"
    );
}

#[test]
fn guarded_machine_equation_enforces_requires_in_runtime_and_proofs_and_rejects_partial_application()
 {
    let positive = r#"
machine get(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
= bytes[index];

machine read_checked(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
requires get(bytes, index) <= 255u8
{
    get(bytes, index)
}

machine main() crashes? Trap {
    let buf: [u8; 3] = [10u8, 20u8, 30u8];
    let v: u8 = read_checked(@buf[..], 1u64);
    match v == 20u8 {
        true -> {},
        false -> { crash Trap; }
    };
}
"#;
    checked_image(positive, true);

    // Missing bound in runtime call must be rejected.
    let missing_runtime_bound = r#"
machine get(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
= bytes[index];

machine bad(bytes: @[u8], index: u64) -> u8 {
    get(bytes, index)
}
machine main() {}
"#;
    let runtime_report = rejected(missing_runtime_bound);
    assert!(
        runtime_report.contains("cannot prove requires contract"),
        "expected missing runtime bound refusal, got:\n{runtime_report}"
    );

    // Missing bound in contract proposition call must be rejected.
    let missing_contract_bound = r#"
machine get(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
= bytes[index];

machine bad(bytes: @[u8], index: u64) -> u8
requires get(bytes, index) == 0u8
{
    0u8
}
machine main() {}
"#;
    let contract_report = rejected(missing_contract_bound);
    assert!(
        contract_report.contains("unproved precondition")
            || contract_report.contains("contract index is not proved"),
        "expected missing contract bound refusal, got:\n{contract_report}"
    );

    let missing_scalar_contract_bound = r#"
machine scaled(x: u32) -> u32
requires x >= 10u32
= x;

machine bad(x: u32) -> u32
requires scaled(x) == 10u32
{
    0u32
}
machine main() {}
"#;
    let scalar_contract_report = rejected(missing_scalar_contract_bound);
    assert!(
        scalar_contract_report.contains("unproved precondition"),
        "expected unproved precondition refusal for scalar guarded equation, got:\n{scalar_contract_report}"
    );

    // Partial application `get(bytes)` and bare `get` in mathematical/contract context must reject.
    let partial_app = r#"
machine get(bytes: @[u8], index: u64) -> u8
requires index < bytes.length
= bytes[index];

machine bad(bytes: @[u8]) -> u8
requires get(bytes) == 0u8
{
    0u8
}
machine main() {}
"#;
    let _ = rejected(partial_app);
}

#[test]
fn transparent_equation_with_erased_proof_param_realizes_while_assumption_demand_rejects() {
    let erased_positive = r#"use {omega}/language/core/proof/foundation.omg as proof;

machine inc_with_proof(
    x: u32,
    witness [erased]: |proof|::Identity::<u32>(x, x)
) -> u32
requires x < 100u32
= x + 1u32;

machine main() crashes? Trap {
    let y: u32 = inc_with_proof(41u32, |proof|::reflexivity(41u32));
    match y == 42u32 {
        true -> {},
        false -> { crash Trap; }
    };
}
"#;
    checked_image(erased_positive, true);

    // Negative twin: erased Identity proof obligation fails closed when endpoints are not provably equal.
    let bad_erased_proof = r#"use {omega}/language/core/proof/foundation.omg as proof;

machine inc_with_eq(
    x: u32,
    y: u32,
    witness [erased]: |proof|::Identity::<u32>(x, y)
) -> u32
requires x < 100u32
= x + 1u32;

machine main() {
    let _y: u32 = inc_with_eq(41u32, 42u32, |proof|::reflexivity(41u32));
}
"#;
    let bad_erased_report = rejected(bad_erased_proof);
    assert!(
        bad_erased_report.contains("cannot prove requires contract"),
        "wrong erased Identity endpoints must fail closed, got:\n{bad_erased_report}"
    );

    // Standalone `boundary machine unknown() -> u32;` and `choose` assumptions.
    let standalone_assumptions = r#"use {omega}/language/core/proof/foundation.omg as proof;

public data Flag {
    case No;
    case Yes;
}

public data Nullary = machine() -> u32 reaches none;

public boundary machine unknown() -> u32;

public boundary machine choose<
    u: |proof|::Level,
    Carrier: |proof|::Type<u>
>(
    inhabited: |proof|::Squash<Carrier>
) -> Carrier;

public machine choose_flag() -> Flag = choose::<0, Flag>(|proof|::squash::<Flag>(Flag::Yes));

machine main() {
    transition true { true -> ok(), _ -> bad() }
    machine ok() {}
    machine bad() {}
}
"#;
    // Unadmitted assumptions still compile when unused at runtime, with standing warnings.
    checked_image_with_expected_warning(
        standalone_assumptions,
        true,
        Some("boundary claim `unknown`"),
    );

    // Build::accept_boundary suppresses standing warnings cleanly.
    let build_admitted = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "admitted_assumptions" };
    Build::accept_boundary::<|app|::unknown>(builder);
    Build::accept_boundary::<|app|::choose>(builder);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "admitted-assumptions",
        &[
            ("main.omg", standalone_assumptions),
            ("build.omg", build_admitted),
        ],
    );
    let check_admitted = project::omega(scratch.path(), &["--check", "build.omg"]);
    assert!(
        check_admitted.status.success(),
        "admitted assumptions check failed: {check_admitted:?}"
    );
    let admitted_stderr = String::from_utf8_lossy(&check_admitted.stderr);
    assert!(
        !admitted_stderr.contains("boundary claim `unknown`")
            && !admitted_stderr.contains("boundary claim `choose`"),
        "Build::accept_boundary must suppress standing warnings: {admitted_stderr}"
    );

    // Runtime demand on `unknown()`, `choose_flag()`, or `let p = unknown` must reject with
    // assumption refusal and NEVER mention provider lookup.
    for demand in [
        "let x: u32 = unknown(); transition x == 0u32 { true -> ok(), _ -> bad() }",
        "let f: Flag = choose_flag(); transition f { Flag::Yes -> ok(), Flag::No -> ok() }",
        "let p: Nullary = unknown; let _a: address = address_of(@p); transition true { true -> ok(), _ -> bad() }",
    ] {
        let report = rejected(
            &standalone_assumptions.replace("transition true { true -> ok(), _ -> bad() }", demand),
        );
        assert!(
            report.contains("has no executable realization"),
            "expected no-executable-realization refusal for `{demand}`, got:\n{report}"
        );
        assert!(
            !report.to_ascii_lowercase().contains("provider"),
            "assumption demand `{demand}` must never trigger provider lookup:\n{report}"
        );
    }

    // Binding `unknown` as a Build entry must reject cleanly.
    let bad_entry_build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "bad_entry" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::unknown);
}
"#;
    let bad_entry_scratch = project::stage(
        "assumption-entry",
        &[
            ("main.omg", standalone_assumptions),
            ("build.omg", bad_entry_build),
        ],
    );
    let bad_entry_out = project::omega(bad_entry_scratch.path(), &["--check", "build.omg"]);
    assert!(!bad_entry_out.status.success(), "{bad_entry_out:?}");
    let bad_entry_report = format!(
        "{}{}",
        String::from_utf8_lossy(&bad_entry_out.stdout),
        String::from_utf8_lossy(&bad_entry_out.stderr)
    );
    assert!(
        bad_entry_report.contains("has no executable realization"),
        "binding assumption as Build entry must refuse cleanly:\n{bad_entry_report}"
    );
}

#[test]
fn realizable_machine_equation_supports_callbacks_machine_values_address_of_and_build_entry() {
    let source = r#"
data Unary = machine(x: u32) -> u32
    requires x <= 100u32
    reaches none;

public machine double_val(x: u32) -> u32
requires x <= 100u32
= x + x;

machine apply_static<const Op: Unary>(x: u32) -> u32
requires x <= 100u32
{
    Op(x)
}

machine main() crashes? Trap {
    let s: u32 = apply_static::<double_val>(21u32);
    let f: Unary = double_val;
    let d: u32 = invoke f(21u32);
    let addr: address = address_of(@f);
    match s == 42u32 && d == 42u32 && addr != (0u64 as address) {
        true -> {},
        false -> { crash Trap; }
    };
}
"#;
    checked_image(source, true);

    // Build::bind selecting a realizable transparent equation as entry compiles to checked Psi.
    let entry_eq = r#"
public machine eq_entry() -> u32 = 0u32;
"#;
    let entry_build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "eq_entry" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::eq_entry);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::eq_entry);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::eq_entry);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::eq_entry);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::eq_entry);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::eq_entry);
}
"#;
    let scratch = project::stage(
        "equation-build-entry",
        &[("main.omg", entry_eq), ("build.omg", entry_build)],
    );
    let psi_out = scratch.path().join("eq_entry.psi");
    let check_entry = project::omega(
        scratch.path(),
        &["--emit-psi", psi_out.to_str().unwrap(), "build.omg"],
    );
    assert!(
        check_entry.status.success(),
        "realizable equation as Build entry failed: {check_entry:?}"
    );

    // Negative twin: equation requiring stricter premise (`x <= 10u32`) fails callable refinement (`x <= 100u32`).
    let bad_refinement = source.replace(
        "requires x <= 100u32\n= x + x;",
        "requires x <= 10u32\n= x + x;",
    );
    let _ = rejected(&bad_refinement);
}

#[test]
fn issue_31034_braced_machine_in_transparent_equation_is_rejected_even_when_private_unused() {
    let repro = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg as nat;

machine my_zero() -> |nat|::Nat {
    |nat|::Nat::Zero
}

machine bad_eq() -> |proof|::Identity::<|nat|::Nat>(my_zero(), |nat|::Nat::Zero) =
    |proof|::reflexivity(|nat|::Nat::Zero);

machine main() {}
"#;
    for flags in [&["--check"][..], &["--check", "--verify"][..]] {
        let (output, report) = program::invoke(repro, flags);
        assert_eq!(
            output.status.code(),
            Some(1),
            "issue #31034 reproducer must be rejected under {flags:?}, got:\n{report}"
        );
        assert!(
            report.contains("my_zero") && report.contains("no checked mathematical meaning"),
            "expected semantic refusal naming `my_zero` under {flags:?}, got:\n{report}"
        );
    }
}
