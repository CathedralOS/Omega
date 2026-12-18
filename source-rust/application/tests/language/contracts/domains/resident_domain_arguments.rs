// Verifies that `Extent::Resident`, `Run`, and `Run::Live` preserve their exact
// placement domain indices and custody across transfers, splits, merges, and views.

#[path = "../../../support/program.rs"]
mod program;

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
use program::project;

const DOMAINS: &str = r#"use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;
use {omega}/language/core/memory/run.omg as run;

data Word { value: u64; }
domain Word::Placed access WordAccess;
domain Word::Other access WordAccess;
data WordPlacement = Word in Word::Placed;
WordAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
"#;

const RESIDENT_RETURN: &str = r#"machine carry(input: @|extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word>)
    -> @|extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<Word in Word::Placed, Word> { input }"#;

fn inspect(declaration: &str) -> (std::process::Output, String) {
    let source = format!("{DOMAINS}\n{declaration}\nmachine main() {{}}");
    program::invoke(&source, &["psi", "inspect", "--machine", "carry"])
}

#[test]
fn an_owned_package_retains_the_resident_theory_of_its_own_hidden_type() {
    let direct = "data Receipt<some S> [linear] {
        storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<Placement, S>;
    }";
    let nested = "data Owner<T> [linear] {
        storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<Placement, T>;
    }
    data Receipt<some S> [linear] { returned: Owner<S>; }";
    for declaration in [direct, nested] {
        let (output, report) = inspect(&format!(
            "data Placement {{}}\n{declaration}\nmachine carry(value: Receipt) -> Receipt {{ move value }}"
        ));
        assert!(output.status.success(), "{declaration}\n{report}");
        assert!(report.contains("psi selected_machine=carry"), "{report}");
    }
    let (output, report) = inspect(&format!(
        "data Placement {{}}\n{direct}\n
        machine carry(value: Receipt) -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<Placement, u8> {{
            let {{ storage }} = move value;
            move storage
        }}"
    ));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("returned value exposes a hidden type outside its package opening"),
        "{report}"
    );
}

fn change_result(source: &str) -> String {
    source.replace(
        "Resident<Word in Word::Placed, Word> { input }",
        "Resident<Word in Word::Other, Word> { input }",
    )
}

#[test]
fn a_resident_forward_preserves_its_exact_domain_argument() {
    let (output, report) = inspect(RESIDENT_RETURN);
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=carry"), "{report}");

    let (output, report) = inspect(&change_result(RESIDENT_RETURN));
    assert!(!output.status.success(), "{report}");
    let (carried, expected) = report
        .lines()
        .find_map(|line| line.split_once("the borrow's referent type declares"))
        .expect(&report);
    assert!(
        carried.contains("Word::Placed") && expected.contains("Word::Other"),
        "{report}"
    );
}

#[test]
fn an_owned_resident_return_names_both_mismatched_domain_arguments() {
    let owned = RESIDENT_RETURN.replace("@|extent|::Extent", "|extent|::Extent");
    let (output, report) = inspect(&owned);
    assert!(output.status.success(), "{report}");

    let (output, report) = inspect(&change_result(&owned));
    assert!(!output.status.success(), "{report}");
    let (carried, expected) = report
        .lines()
        .find_map(|line| line.split_once("the machine's result declares"))
        .expect(&report);
    assert!(carried.contains("Word::Placed"), "{report}");
    assert!(expected.contains("Word::Other"), "{report}");
}

#[test]
fn an_owned_run_keeps_its_domain_index_when_transferred() {
    let carry = |index| {
        format!(
            "machine carry(input: |run|::Run<WordPlacement, Word>) -> |run|::Run<{index}, Word> {{ input }}"
        )
    };
    let (output, report) = inspect(&carry("Word in Word::Placed"));
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=carry"), "{report}");

    let (output, report) = inspect(&carry("Word in Word::Other"));
    assert!(!output.status.success(), "{report}");
    let (expected, carried) = report
        .lines()
        .find_map(|line| line.split_once("but this value carries"))
        .expect(&report);
    assert!(
        expected.contains("Run") && expected.contains("Word::Other"),
        "{report}"
    );
    assert!(carried.contains("Word::Placed"), "{report}");
}

#[test]
fn a_closed_run_requires_the_placement_of_its_own_elements() {
    for (placement, value, refusal) in [
        ("Word", "Word", "must name a domain-qualified type"),
        (
            "WordPlacement",
            "u32",
            "does not qualify the supplied value type `u32`",
        ),
    ] {
        let declaration = format!(
            "machine carry(input: |run|::Run<{placement}, {value}>) -> |run|::Run<{placement}, {value}> {{ input }}"
        );
        let (output, report) = inspect(&declaration);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(refusal), "{report}");
    }
}

#[test]
fn a_generic_forward_keeps_the_run_placement_selected_by_its_caller() {
    let (output, report) = inspect(
        r#"
machine forward<P,T>(input: |run|::Run<P,T>) -> |run|::Run<P,T> { input }
machine carry(input: |run|::Run<WordPlacement,Word>) -> |run|::Run<WordPlacement,Word> {
    forward::<WordPlacement,Word>(input)
}"#,
    );
    assert!(output.status.success(), "{report}");
}

#[test]
fn another_data_named_run_can_take_unrelated_type_arguments() {
    let (output, report) = inspect(
        r#"
data Run<P,T> { count: u64; }
machine carry(input: Run<u32,bool>) -> Run<u32,bool> { input }
"#,
    );
    assert!(output.status.success(), "{report}");
}

#[test]
fn a_closed_placement_in_a_nested_run_checks_the_supplied_element() {
    let source = r#"
data Envelope<P, T> [linear] { run: |run|::Run<P, T>; }
machine carry(input: Envelope<WordPlacement,Word>) -> Envelope<WordPlacement,Word> { input }
"#;
    let (output, report) = inspect(source);
    assert!(output.status.success(), "{report}");
    let (output, report) = inspect(&source.replace("WordPlacement,Word", "WordPlacement,u32"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("does not qualify the supplied value type `u32`"),
        "{report}"
    );
}

const EMPTY_RUN: &str = r#"machine carry(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>
requires storage.length == 0
ensures result.count == 0, result.storage.base == storage.base, result.storage.length == storage.length {
    |run|::empty::<WordPlacement, Word>(storage)
}"#;

#[test]
fn an_empty_run_returns_its_original_vacant_backing() {
    let release = r#"
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
data Vacant = |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant;
machine carry(input: Cells) -> Vacant
requires input.count == 0, input.storage.length == 0
ensures result.base == input.storage.base, result.length == input.storage.length {
    |run|::release_empty::<WordPlacement, Word>(input)
}"#;
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "saved-empty-run-release",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("release.psi");
    let source = format!("{DOMAINS}\n{release}\nmachine main() {{}}");
    let (output, report) = program::invoke(
        &source,
        &[
            "psi",
            "inspect",
            "--machine",
            "carry",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=carry"), "{report}");
    let bytes = std::fs::read(artifact).unwrap();
    let reopened = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert!(
        reopened
            .semantic_module()
            .interfaces
            .boundary_machines
            .iter()
            .any(|boundary| {
                boundary.declaration.as_ref().is_some_and(|decl| {
                    decl.execution == terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
                })
            }),
        "the saved program must carry the checked empty-run operation"
    );
    for (premise, nonzero) in [
        ("input.count == 0", "input.count == 1"),
        ("input.storage.length == 0", "input.storage.length == 1"),
    ] {
        let (output, report) = inspect(&release.replace(premise, nonzero));
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("cannot prove requires contract"),
            "{report}"
        );
        assert!(report.contains(premise), "{report}");
    }
}

#[test]
fn an_empty_run_consumes_the_same_authorized_empty_partition() {
    let (output, report) = inspect(EMPTY_RUN);
    assert!(output.status.success(), "{report}");
    for (removed, missing) in [
        ("|extent|::Extent::Granted & ", "Extent::Granted"),
        (" & |extent|::Extent::Vacant", "Extent::Vacant"),
    ] {
        let (output, report) = inspect(&EMPTY_RUN.replace(removed, ""));
        assert!(!output.status.success(), "{report}");
        let (carried, expected) = report
            .split_once("and the parameter it is passed for declares")
            .unwrap_or_else(|| panic!("{report}"));
        assert!(!carried.contains(missing), "{report}");
        assert!(expected.contains(missing), "{report}");
    }
    let (output, report) = inspect(&EMPTY_RUN.replace(
        "requires storage.length == 0",
        "requires storage.length == 1",
    ));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove requires contract") && report.contains("storage.length == 0"),
        "{report}"
    );
}

#[test]
fn run_parts_must_return_both_owned_subsequences() {
    let source = r#"machine carry(parts: |run|::RunParts<WordPlacement, Word>) -> |run|::RunParts<WordPlacement, Word> {
    |run|::RunParts { left: parts.left, right: parts.right }
}"#;
    let (output, report) = inspect(source);
    assert!(output.status.success(), "{report}");
    let (output, report) = inspect(&source.replace("right: parts.right", "right: parts.left"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("a linear value is still held")
            || report.contains("already moved")
            || report.contains("owned storage is used after its value was transferred or consumed"),
        "{report}"
    );
}

#[test]
fn partition_calls_require_live_custody_on_each_consumed_run() {
    let run = "|run|::Run<WordPlacement, Word>";
    let live = format!("{run} in |run|::Run::Live<WordPlacement, Word>");
    let split = format!(
        "machine carry(input: {run}) -> |run|::RunParts<WordPlacement, Word> {{ |run|::split::<WordPlacement, Word>(input, 0) }}"
    );
    let merge = |left: &str, right: &str| {
        format!(
            "machine carry(left: {left}, right: {right}) -> {live} {{ |run|::merge::<WordPlacement, Word>(left, right) }}"
        )
    };
    for declaration in [split, merge(run, &live), merge(&live, run)] {
        let (output, report) = inspect(&declaration);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("the parameter it is passed for declares")
                && report.contains("Run::Live"),
            "{report}"
        );
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
#[test]
fn merge_evaluates_its_first_nonreturning_operand_in_psi_and_native_code() {
    let source = format!(
        r#"{DOMAINS}
use {{omega}}/language/core/process/process_exit.omg as process;
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
machine stop(status: i32) -> Cells reaches |process|::ProcessExit ensures false {{
    |process|::ProcessExit::exit_process(status);
}}
machine main() reaches |process|::ProcessExit crashes? Trap {{
    let cells: Cells = |run|::merge::<WordPlacement, Word>(stop(37), stop(38));
    crash Trap;
}}"#
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
    let (target, exit_binding) = (
        "linux_x86_64",
        r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned {
            object: "libc.so.6", symbol: "exit", version: "GLIBC_2.2.5"
        } }"#,
    );
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    let (target, exit_binding) = (
        "macos_arm64",
        r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol {
            install_name: "libSystem.B.dylib", symbol: "_exit"
        } }"#,
    );
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as binding;
use {{omega}}/language/core/process/process_exit.omg as process;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "partition_order" }};
    Build::bind(plan, {target}::ProgramEntry, |app|::main);
    Build::bind_native::<|process|::ProcessExit::exit_process>(plan, {target},
        {exit_binding});
}}"#
    );
    let directory = project::stage(
        "run-partition-order",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let inputs = [
        "--target",
        target,
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let interpreted = project::omega(directory.path(), &[&["run"][..], &inputs].concat());
    assert_eq!(interpreted.status.code(), Some(37), "{interpreted:?}");
    let native = project::build_and_run(directory.path(), &inputs);
    assert_eq!(native.status.code(), Some(37), "{native:?}");
}

#[test]
fn split_and_merge_roundtrip_preserves_geometry_and_rejects_broken_contracts() {
    let roundtrip = r#"
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
machine carry(input: Cells, cut: u64) -> Cells
requires cut <= input.count
ensures
    result.count == input.count,
    result.storage.base == input.storage.base,
    result.storage.length == input.storage.length
{
    let parts: |run|::RunParts<WordPlacement, Word> = |run|::split::<WordPlacement, Word>(input, cut);
    |run|::merge::<WordPlacement, Word>(parts.left, parts.right)
}"#;
    let (output, report) = inspect(roundtrip);
    assert!(
        output.status.success() && report.contains("psi selected_machine=carry"),
        "{report}"
    );

    let (output, report) = inspect(&roundtrip.replace("requires cut <= input.count\n", ""));
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");

    let bad_merge = r#"
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
machine carry(left: Cells, right: Cells) -> Cells {
    |run|::merge::<WordPlacement, Word>(left, right)
}"#;
    let (output, report) = inspect(bad_merge);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");
}

#[test]
fn merge_moves_the_left_owner_before_evaluating_the_right_operand() {
    let source = r#"
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
machine consume(value: Cells) -> Cells ensures false crashes Trap { crash Trap; }
machine carry(parts: |run|::RunParts<WordPlacement, Word>) -> Cells crashes? Trap {
    |run|::merge::<WordPlacement, Word>(parts.left, consume(parts.right))
}"#;
    let (output, report) = inspect(source);
    assert!(
        output.status.success() && report.contains("psi selected_machine=carry"),
        "{report}"
    );
    let (output, report) = inspect(&source.replace("consume(parts.right)", "consume(parts.left)"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("owned storage is used after its value was transferred or consumed"),
        "{report}"
    );
}

#[test]
fn split_requires_an_owned_run_before_evaluating_the_cut() {
    let source = r#"
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
machine cut() -> u64 ensures false crashes Trap { crash Trap; }
machine carry(input: Cells) -> |run|::RunParts<WordPlacement, Word> crashes? Trap {
    |run|::split::<WordPlacement, Word>(input, cut())
}"#;
    let (output, report) = inspect(source);
    assert!(
        output.status.success() && report.contains("psi selected_machine=carry"),
        "{report}"
    );
    let (output, report) = inspect(&source.replace("input: Cells", "input: @Cells"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot move a non-copyable value out of non-mutable borrowed storage"),
        "{report}"
    );
}

#[test]
fn a_bodyless_lookalike_cannot_partition_a_run() {
    let live = "|run|::Run<P,T> in |run|::Run::Live<P,T>";
    for (name, parameters, result) in [
        (
            "split",
            format!("r: {live}, cut: u64"),
            "|run|::RunParts<P,T>",
        ),
        ("merge", format!("left: {live}, right: {live}"), live),
    ] {
        let source = format!(
            "{DOMAINS}\nmachine {name}<P,T>({parameters}) -> {result};\nmachine main() {{}}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(&format!("`{name}` has no body and is neither a boundary signature nor a compiler-catalog primitive")), "{report}");
    }
}

#[test]
fn an_empty_live_prefix_preserves_the_original_vacant_capacity() {
    let (output, report) = inspect(
        r#"
data Vacant = |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant;
data Cells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;
data Buffer [linear] { live: Cells; spare: Vacant; }
machine carry(storage: Vacant) -> Buffer
ensures result.live.count == 0, result.live.storage.length == 0,
    result.live.storage.base == storage.base, result.spare.base == storage.base,
    result.spare.length == storage.length {
    let parts: |extent|::VacantExtentParts = |extent|::split_vacant_extent(storage, 0);
    Buffer { live: |run|::empty::<WordPlacement, Word>(parts.taken), spare: parts.rest }
}
"#,
    );
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=carry"), "{report}");
}

#[test]
fn an_empty_run_cannot_use_another_elements_placement() {
    let (output, report) = inspect(&EMPTY_RUN.replace("WordPlacement, Word", "WordPlacement, u32"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("does not qualify the supplied value type `u32`"),
        "{report}"
    );
}

#[test]
fn a_same_named_constructor_cannot_issue_live_for_matching_fields() {
    let source = r#"
machine empty(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>
requires storage.length == 0 {
    let r: |run|::Run<WordPlacement, Word> = |run|::Run {
        storage: storage as = |extent|::Extent::Granted - |extent|::Extent::Vacant, count: 0
    };
    r as +Live<WordPlacement, Word>
}
"#;
    let source = format!("{DOMAINS}\n{source}\nmachine main() {{}}");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("not one of the domain's establishment routes")
            && report.contains("in machine `empty`"),
        "{report}"
    );
}

#[test]
fn an_unqualified_placement_is_invalid_even_when_the_element_is_still_open() {
    let source = format!(
        "{DOMAINS}\nmachine carry<T>(r: |run|::Run<Word,T>) -> |run|::Run<Word,T> {{ r }}\nmachine main() {{}}"
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("placement index `Word` must name a domain-qualified type"),
        "{report}"
    );
}

#[test]
fn a_count_write_cannot_populate_an_empty_live_run() {
    let source = r#"
machine carry(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>
requires storage.length == 0
{
    mutable r: |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word> =
        |run|::empty::<WordPlacement, Word>(storage);
    r.count = 1;
    r
}
"#;
    let (output, report) = inspect(source);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("this function is not allowed to write this value"),
        "{report}"
    );

    let via_loan = r#"
machine bump(count: @mutable u64) { $count = 1; }
machine carry(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>
requires storage.length == 0
{
    mutable r: |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word> =
        |run|::empty::<WordPlacement, Word>(storage);
    bump(@mutable r.count);
    r
}
"#;
    let (output, report) = inspect(via_loan);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("this function is not allowed to write this value"),
        "{report}"
    );
}

#[test]
fn a_resident_view_checks_its_lent_extent_before_asking_for_custody() {
    let declaration = |placement, schema| {
        format!(
            "machine carry(input: @mutable |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<{placement}, {schema}>) -> @mutable Word in Word::Placed {{\n    |access|::view_resident_mut::<WordPlacement, Word, Word in Word::Placed>(input)\n}}"
        )
    };
    let (output, report) = inspect(&declaration("Word in Word::Placed", "Word"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("resident view needs evaluated layout, content, profile and policy custody"),
        "{report}"
    );

    for (placement, schema, carried_type) in [
        ("Word in Word::Other", "Word", "Word::Other"),
        ("Word in Word::Placed", "u64", "u64"),
    ] {
        let (output, report) = inspect(&declaration(placement, schema));
        assert!(!output.status.success(), "{report}");
        let (carried, expected) = report
            .lines()
            .find_map(|line| line.split_once("the parameter it is passed for declares"))
            .expect(&report);
        assert!(
            carried.contains("Resident") && carried.contains(carried_type),
            "{report}"
        );
        assert!(
            expected.contains("Resident")
                && (expected.contains("Word::Placed") || expected.contains("WordPlacement"))
                && expected.contains(", Word)"),
            "{report}"
        );
        assert!(report.contains("main.omg:18:"), "{report}");
    }
}

#[test]
fn a_resident_view_preserves_the_placement_even_with_a_shared_policy() {
    let (output, report) = inspect(
        r#"machine carry(input: @mutable |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word>) -> @mutable Word in Word::Other {
    |access|::view_resident_mut::<WordPlacement, Word, Word in Word::Other>(input)
}"#,
    );
    assert!(!output.status.success(), "{report}");
    let (placement, view) = report
        .lines()
        .find_map(|line| line.split_once("but the requested view carries"))
        .expect(&report);
    assert!(placement.contains("Word::Placed"), "{report}");
    assert!(view.contains("Word::Other"), "{report}");
}

#[test]
fn a_resident_view_requires_a_qualified_index_of_its_value_type() {
    for (index, schema, expected) in [
        ("Word", "Word", "must name a domain-qualified type"),
        (
            "WordPlacement",
            "u16",
            "does not qualify the supplied value type `u16`",
        ),
    ] {
        let body = format!(
            "machine carry(input: @mutable |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<{index}, {schema}>) -> @mutable Word in Word::Placed {{\n    |access|::view_resident_mut::<{index}, {schema}, Word in Word::Placed>(input)\n}}"
        );
        let (output, report) = inspect(&body);
        assert!(!output.status.success(), "{report}");
        assert!(report.contains(expected), "{report}");
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
fn host_alloc_and_exit_bindings() -> (&'static str, &'static str, &'static str) {
    #[cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]
    {
        (
            "linux_x86_64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned {
                object: "libc.so.6", symbol: "calloc", version: "GLIBC_2.2.5"
            } }"#,
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned {
                object: "libc.so.6", symbol: "exit", version: "GLIBC_2.2.5"
            } }"#,
        )
    }
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        (
            "macos_arm64",
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol {
                install_name: "libSystem.B.dylib", symbol: "_calloc"
            } }"#,
            r#"|binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol {
                install_name: "libSystem.B.dylib", symbol: "_exit"
            } }"#,
        )
    }
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
const SHARED_POLICY_LIFECYCLE_PREAMBLE: &str = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/content.omg as content;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/process/process_exit.omg as process;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;
use {omega}/language/core/memory/run.omg as run;

data TestMemory {}
public data Word { prefix: u64; value: u64; suffix: u64; }
public data WordStorage = |layout|::LayoutStorage<Word, WordLayout>;
public domain Word::Placed access WordAccess;
public domain Word::Other access WordAccess;
public data WordPlacement = Word in Word::Placed;

public WordLayout satisfies |layout|::FixedLayout<Word> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 16 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 3, size_fixed: 24, size_is_dynamic: false, align: 8 }
    }
}

public WordAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Word::prefix),
            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Word::value),
            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Word::suffix),
            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported });
        plan
    }
}

MemorySupply satisfies |layout|::ResourceProfileSupply<TestMemory> {
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile {
        let services: [u64; 32];
        mutable regions: [|layout|::ResourceRegion; 32];
        regions[0] = |layout|::ResourceRegion {
            range: |layout|::RelativeRange { offset: 0, length: storage.length },
            peer: |layout|::PeerWritability::Exclusive,
            stable: |layout|::StableCapability::ReadWrite,
            external: |layout|::ExternalCapability::None,
            atomic: |layout|::AtomicCapability::None,
            reach: |layout|::BoundaryReach { services: services, service_count: 0 },
        };
        |layout|::ResourceProfile { regions: regions, region_count: 1 }
    }
}

boundary trait NativeAllocation {
    machine allocate(count: u64, width: u64) -> address reaches none;
}
TestRoots satisfies |extent|::ExtentRootProvider {
    machine grant(root: |extent|::Extent) -> |extent|::Extent
    reaches none
    ensures |extent|::no_wrap(result.base, result.length)
    crashes? Trap
    {
        transition root.length <= 1048576 && root.base <= 18446744073708503039 {
            true -> ok(root),
            false -> reject_wrap(root)
        }
        machine ok(root: |extent|::Extent) -> |extent|::Extent
        requires root.length <= 1048576, root.base <= 18446744073708503039
        ensures |extent|::no_wrap(result.base, result.length)
        { root }
        machine reject_wrap(root: |extent|::Extent) -> |extent|::Extent crashes Trap { crash Trap; }
    }
}
TestVacant satisfies |extent|::VacantContentTransfer {
    machine transfer(storage: |extent|::Extent in |extent|::Extent::Granted) -> |extent|::Extent
        ensures result in |extent|::Extent::Granted,
            |proof|::Identity::<|content|::IntervalSet<|nat|::Nat>>(
                |extent|::Granted::content(old(@storage)),
                |extent|::Granted::content(@result)
            )
    { storage as - |extent|::Extent::Granted }
}
"#;

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
#[test]
fn shared_policy_resident_views_agree_natively_and_in_psi_and_refuse_wrong_domain_or_missing_custody()
 {
    let (target, alloc_binding, exit_binding) = host_alloc_and_exit_bindings();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as binding;
use {{omega}}/language/core/memory/extent.omg as extent;
use {{omega}}/language/core/process/process_exit.omg as process;
use {{omega}}/language/core/memory/layout.omg as layout;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "resident_view_domains" }};
    Build::accept_boundary::<|app|::MemorySupply>(builder);
    Build::accept_boundary::<|layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder);
    Build::accept_boundary::<|app|::TestRoots>(builder);
    Build::accept_boundary::<|app|::TestVacant>(builder);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, {target});
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, {target});
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, {target});
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, {target}, {alloc_binding});
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, {target}, {exit_binding});
}}"#
    );
    let main_body = r#"
const CAPACITY: u64 = 64;
machine main() crashes? Trap crashes? Abort {
    let address: address = NativeAllocation::allocate(1, CAPACITY);
    transition address != 0 { true -> allocated(address), false -> bad() }
    machine allocated(address: address) requires address != 0 crashes? Trap crashes? Abort {
        let granted: |extent|::Extent in |extent|::Extent::Granted =
            |extent|::ExtentRootProvider::grant(|extent|::Extent { base: address, length: CAPACITY })
                as + |extent|::Extent::Granted;
        let vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
            |extent|::VacantContentTransfer::transfer(granted)
                as + |extent|::Extent::Granted + |extent|::Extent::Vacant;
        transition vacant.length == CAPACITY { true -> exercise(vacant), false -> bad() }
    }
    machine exercise(vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) requires vacant.length == CAPACITY crashes? Trap {
        transition |access|::initialize_owned::<WordPlacement, Word>(vacant, Word { prefix: 101, value: 17, suffix: 103 }) {
            |layout|::AccessOutcome::Ready { view } -> mutate_and_extract(view),
            |layout|::AccessOutcome::Rejected { returned, reason } -> bad()
        }
    }
    machine mutate_and_extract(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word>) crashes? Trap {
        mutable retained: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word> = storage;
        let view: @mutable WordStorage in Word::Placed =
            |access|::view_resident_mut::<WordPlacement, Word, WordStorage in Word::Placed>(@mutable retained);
        let before: u64 = view.value;
        view.value = 29u64;
        let released: |layout|::AccessReturn<|extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant, Word> =
            |access|::move_out_owned::<WordPlacement, Word>(retained);
        transition before == 17 && released.custody.value == 29 && released.custody.prefix == 101 && released.custody.suffix == 103 {
            true -> done(released.source),
            false -> bad()
        }
    }
    machine done(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) { |process|::ProcessExit::exit_process(0); }
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let source = format!("{SHARED_POLICY_LIFECYCLE_PREAMBLE}\n{main_body}");
    let directory = project::stage(
        "resident-view-shared-policy",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let inputs = [
        "--target",
        target,
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let interpreted = project::omega(directory.path(), &[&["run"][..], &inputs].concat());
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = project::build_and_run(directory.path(), &inputs);
    assert_eq!(native.status.code(), Some(0), "{native:?}");

    // Negative twins: wrong domain sharing the same WordAccess policy, and missing custody.
    let wrong_domain_view = source
        .replace(
            "let view: @mutable WordStorage in Word::Placed =",
            "let view: @mutable WordStorage in Word::Other =",
        )
        .replace(
            "view_resident_mut::<WordPlacement, Word, WordStorage in Word::Placed>",
            "view_resident_mut::<WordPlacement, Word, WordStorage in Word::Other>",
        );
    let wrong_domain_extract = source.replace(
        "move_out_owned::<WordPlacement, Word>(retained)",
        "move_out_owned::<Word in Word::Other, Word>(retained)",
    );
    let missing_resident_custody = source.replace(
        "mutable retained: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word> = storage;\n        let view: @mutable WordStorage in Word::Placed =\n            |access|::view_resident_mut::<WordPlacement, Word, WordStorage in Word::Placed>(@mutable retained);",
        "mutable retained: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word> = storage;\n        mutable bare_grant: |extent|::Extent in |extent|::Extent::Granted = retained as = |extent|::Extent::Granted - |extent|::Extent::Resident<WordPlacement, Word>;\n        let view: @mutable WordStorage in Word::Placed =\n            |access|::view_resident_mut::<WordPlacement, Word, WordStorage in Word::Placed>(@mutable bare_grant);",
    );
    let missing_granted_custody = format!(
        "{DOMAINS}\nmachine carry(input: @mutable |extent|::Extent in |extent|::Extent::Resident<WordPlacement, Word>) -> @mutable Word in Word::Placed {{\n    |access|::view_resident_mut::<WordPlacement, Word, Word in Word::Placed>(input)\n}}\nmachine main() {{}}"
    );
    for (name, bad_source, expected) in [
        (
            "wrong domain on resident view",
            wrong_domain_view,
            "Word::Other",
        ),
        (
            "wrong domain on resident extraction",
            wrong_domain_extract,
            "Word::Other",
        ),
        (
            "missing resident custody on view",
            missing_resident_custody,
            "Resident",
        ),
    ] {
        let bad_dir = project::stage(
            "resident-view-shared-policy-neg",
            &[("build.omg", &build), ("main.omg", &bad_source)],
        );
        let output = project::omega(bad_dir.path(), &[&["run"][..], &inputs].concat());
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!output.status.success(), "{name} should fail:\n{report}");
        assert!(
            report.contains(expected),
            "{name} expected `{expected}`:\n{report}"
        );
    }
    let (output, report) = program::invoke(
        &missing_granted_custody,
        &["psi", "inspect", "--machine", "carry"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("Extent::Granted"), "{report}");
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"),
    all(target_os = "macos", target_arch = "aarch64")
))]
#[test]
fn shared_policy_run_transfers_agree_natively_and_in_psi_and_refuse_wrong_domain_or_missing_custody()
 {
    let (target, alloc_binding, exit_binding) = host_alloc_and_exit_bindings();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as binding;
use {{omega}}/language/core/memory/extent.omg as extent;
use {{omega}}/language/core/process/process_exit.omg as process;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "run_transfer_domains" }};
    Build::accept_boundary::<|app|::TestRoots>(builder);
    Build::accept_boundary::<|app|::TestVacant>(builder);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, {target});
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, {target}, {alloc_binding});
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, {target}, {exit_binding});
}}"#
    );
    let main_body = r#"
const CAPACITY: u64 = 64;
data PlacedCells = |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>;

machine forward_placed(cells: PlacedCells) -> PlacedCells
ensures result.count == cells.count, result.storage.base == cells.storage.base, result.storage.length == cells.storage.length {
    cells
}

machine main() crashes? Trap crashes? Abort {
    let address: address = NativeAllocation::allocate(1, CAPACITY);
    transition address != 0 { true -> allocated(address), false -> bad() }
    machine allocated(address: address) requires address != 0 crashes? Trap crashes? Abort {
        let granted: |extent|::Extent in |extent|::Extent::Granted =
            |extent|::ExtentRootProvider::grant(|extent|::Extent { base: address, length: CAPACITY })
                as + |extent|::Extent::Granted;
        let vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
            |extent|::VacantContentTransfer::transfer(granted)
                as + |extent|::Extent::Granted + |extent|::Extent::Vacant;
        transition vacant.length == CAPACITY { true -> run_transfer(vacant), false -> bad() }
    }
    machine run_transfer(vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) requires vacant.length == CAPACITY crashes? Trap {
        let parts: |extent|::VacantExtentParts = |extent|::split_vacant_extent(vacant, 0);
        let empty: PlacedCells = |run|::empty::<WordPlacement, Word>(parts.taken);
        let moved: PlacedCells = forward_placed(empty);
        transition moved.count == 0 && moved.storage.length == 0 && moved.storage.base == parts.rest.base {
            true -> done(moved, parts.rest),
            false -> bad()
        }
    }
    machine done(cells: PlacedCells, rest: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) {
        |process|::ProcessExit::exit_process(0);
    }
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let source = format!("{SHARED_POLICY_LIFECYCLE_PREAMBLE}\n{main_body}");
    let directory = project::stage(
        "run-transfer-shared-policy",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let inputs = [
        "--target",
        target,
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let interpreted = project::omega(directory.path(), &[&["run"][..], &inputs].concat());
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = project::build_and_run(directory.path(), &inputs);
    assert_eq!(native.status.code(), Some(0), "{native:?}");

    // Negative twins: wrong domain sharing WordAccess on live run transfer / release, and missing Run::Live custody.
    let cases = [
        (
            "live run transfer to other domain sharing WordAccess",
            r#"
machine carry(input: |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>)
    -> |run|::Run<Word in Word::Other, Word> in |run|::Run::Live<Word in Word::Other, Word> {
    input
}"#,
            "Word::Other",
        ),
        (
            "release_empty with other domain sharing WordAccess",
            r#"
machine carry(input: |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word>)
    -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
requires input.count == 0, input.storage.length == 0 {
    |run|::release_empty::<Word in Word::Other, Word>(input)
}"#,
            "Word::Other",
        ),
        (
            "run transfer missing Run::Live custody",
            r#"
machine carry(input: |run|::Run<WordPlacement, Word>)
    -> |run|::Run<WordPlacement, Word> in |run|::Run::Live<WordPlacement, Word> {
    input
}"#,
            "Run::Live",
        ),
        (
            "release_empty missing Run::Live custody",
            r#"
machine carry(input: |run|::Run<WordPlacement, Word>)
    -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
requires input.count == 0, input.storage.length == 0 {
    |run|::release_empty::<WordPlacement, Word>(input)
}"#,
            "Run::Live",
        ),
    ];
    for (name, declaration, expected) in cases {
        let (output, report) = inspect(declaration);
        assert!(!output.status.success(), "{name} should fail:\n{report}");
        assert!(
            report.contains(expected),
            "{name} expected `{expected}`:\n{report}"
        );
    }
}
