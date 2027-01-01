// We verify that `size_of`, `align_of`, `code_layout`, `address_of`, tagged sum layouts, and
// untagged overlay storage observe the selected target layout policy across Psi, saved artifacts,
// and native execution (`wiki/spec/layouts/plans.md`).

#[path = "../../support/declared_exit.rs"]
mod declared_exit;
#[path = "../../support/mod.rs"]
mod support;

use declared_exit::project;
use std::path::{Path, PathBuf};

fn fixture(relative_path: &str) -> PathBuf {
    support::repository_root().join(relative_path)
}

fn assert_staged_main_exits_zero(prefix: &str, source: &str) {
    let scratch = project::stage(
        prefix,
        &[("main.omg", source), ("expected_native_exit.txt", "0")],
    );
    declared_exit::assert_declared_exit(scratch.path(), "main.omg");
}

fn assert_staged_tagged_exits_zero(prefix: &str, source: &str) {
    let scratch = project::stage(
        prefix,
        &[
            ("main.omg", source),
            ("build.omg", TAGGED_BUILD),
            ("expected_native_exit.txt", "0\n"),
        ],
    );
    declared_exit::assert_declared_exit(scratch.path(), "build.omg");
}

fn assert_staged_main_refused(prefix: &str, source: &str, expected_fragments: &[&str]) {
    project::stage_and_assert_omega_refused(
        prefix,
        &[("main.omg", source)],
        &["--check", "main.omg"],
        expected_fragments,
    );
}

fn check_reading(source: &str) -> (std::process::Output, String) {
    let scratch = project::stage(
        "tagged-reading",
        &[("main.omg", source), ("build.omg", TAGGED_BUILD)],
    );
    project::run_combined(scratch.path(), &["--check", "build.omg"])
}

#[test]
fn private_gate_checks_the_whole_pointer_and_preserves_public_fields() {
    let path = fixture(
        "source-rust/subsystems/compiler/tests/fixtures/layouts/pass/private_callback_gate",
    );
    let source = std::fs::read_to_string(path.join("main.omg")).unwrap();
    let build = std::fs::read_to_string(path.join("build.omg")).unwrap();
    let (output, message) = project::run_combined(&path, &["run", "build.omg"]);
    assert!(output.status.success(), "{message}");
    for (before, after, reason) in [
        (
            "source_lsb: 32",
            "source_lsb: 31",
            "missing or overlapping source bits",
        ),
        (
            "container: 6",
            "container: 0",
            "overlap in destination storage",
        ),
        (
            "container: 6",
            "container: 2",
            "overlaps a public layout field",
        ),
    ] {
        let malformed = source.replace(before, after);
        assert_ne!(source, malformed);
        project::stage_and_assert_omega_refused(
            "malformed-private-gate",
            &[("main.omg", &malformed), ("build.omg", &build)],
            &["run", "build.omg"],
            &[reason],
        );
    }
}

fn assert_reading_refused(source: &str, expected_fragment: &str) {
    let (output, _) = check_reading(source);
    project::assert_output_refused(&output, &[expected_fragment], "tagged-reading --check");
}

fn emit_and_decode_psi(
    project_directory: &Path,
    output_path: &Path,
    target_name: &str,
) -> terminal_codec::CanonicalTerminalArtifact {
    project::assert_omega_succeeds(
        project_directory,
        &[
            "--emit-psi",
            output_path.to_str().unwrap(),
            "--target",
            target_name,
            "build.omg",
        ],
    );
    terminal_codec::CanonicalTerminalArtifact::from_bytes(&std::fs::read(output_path).unwrap())
        .unwrap()
}

fn compile_and_execute_retained_code_layout(
    sample_relative_path: &str,
    scratch_prefix: &str,
    run_published_native: bool,
) -> PathBuf {
    let sample_directory = fixture(sample_relative_path);
    let target_profile = target::TargetProfile::from_omega_target_name(None).unwrap();
    let scratch_directory = project::stage(scratch_prefix, &[]);
    let planned_product = package_manager::project::open_product(
        &sample_directory.join("build.omg"),
        target_profile,
        false,
        scratch_directory.path(),
        None,
    )
    .unwrap_or_else(|error| panic!("open {sample_relative_path} product: {error:?}"));
    let stage = planned_product.product_stage(&[target_profile]).unwrap();
    let program = stage.program(target_profile, Vec::new()).unwrap();
    let compiler::Artifact::Native(native_report) = compiler::compile(
        compiler::CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .unwrap_or_else(|error| panic!("native compilation of {sample_relative_path}: {error:?}"))
    .artifact
    else {
        panic!("expected native artifact");
    };
    let retained_native = native_report
        .retained_native_artifact()
        .expect("retained native artifact");
    let root_layouts = retained_native
        .inspect_root_code_layouts()
        .expect("validated root code layouts");
    assert!(
        !root_layouts.is_empty(),
        "{sample_relative_path} must retain attributed native regions"
    );
    let psi_outcome = terminal_runtime::retained_image::execute(
        terminal_runtime::TerminalRuntimeRequest {
            entry: None,
            filesystem: Default::default(),
            native_services: terminal_runtime::TerminalNativeServiceDelegation::Unprovided,
            native_provider: None,
            artifact: retained_native.psi_artifact(),
            target: Some(target_profile.target_name()),
            provisions: native_report
                .runtime_provisions()
                .map(|runtime| runtime.execution()),
            provider_proposal: None,
            x86_flags: terminal_runtime::capture_host_x86_flags(target_profile.target_name())
                .unwrap(),
            cpu_features: None,
            memory_ordering:
                terminal_runtime::TerminalMemoryOrderingEnvironment::private_sequential(
                    target_profile.target_name(),
                ),
            work_budget: 100_000,
            domain_exit: terminal_runtime::TerminalDomainExitDelegation::IsolatedContainingDomain,
            output_limits: None,
            standard_input: None,
            clock: None,
            program_launch: Default::default(),
            compiler_invocation: Default::default(),
            provider_loader: Default::default(),
            guest_arguments: Vec::new(),
            containment: None,
        },
        Some(retained_native),
    )
    .unwrap_or_else(|error| {
        panic!("retained-image Psi execution of {sample_relative_path}: {error:?}")
    });
    assert!(
        matches!(
            psi_outcome.status,
            terminal_runtime::TerminalExecutionStatus::Complete(_)
        ),
        "retained-image Psi execution must return normally: {:?}",
        psi_outcome.status
    );
    if run_published_native {
        let published = native_report
            .publish(
                &sample_directory.join("build.omg"),
                scratch_directory.path(),
            )
            .expect("publish native executable");
        let executable_path = published
            .checked_native_executable_path()
            .expect("native executable path");
        project::assert_executable_exit(executable_path, 0, "code_layout native execution");
    }
    sample_directory
}

#[test]
fn layout_queries_observe_the_selected_c_layout_in_native_and_psi() {
    let project_directory =
        fixture("source-rust/application/tests/fixtures/layouts/run/c_layout_size_alignment_query");
    declared_exit::assert_declared_exit(&project_directory, "main.omg");

    let scratch_directory = project::stage("saved-c-layout-query", &[]);
    let _reconstructed = emit_and_decode_psi(
        &project_directory,
        &scratch_directory.path().join("query.psi"),
        "linux_x86_64",
    );
}

const TAGGED_READING: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/layouts/run/tagged_reading/main.omg"
));
const TAGGED_BUILD: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/layouts/run/tagged_reading/build.omg"
));
const UNTAGGED_READING: &str = include_str!("../../fixtures/layouts/run/untagged_reading/main.omg");

fn untagged_reading_policy() -> &'static str {
    UNTAGGED_READING
        .split_once("public machine main()")
        .unwrap()
        .0
}

#[test]
fn tagged_generic_policies_write_distinct_physical_tags_for_the_same_case() {
    let (policy, _) = TAGGED_READING
        .split_once("machine observed_degrees")
        .unwrap();
    let policy = policy
        .replace(
            "ReadingLayout satisfies",
            "ReadingLayout<const Tag: u64> satisfies",
        )
        .replace("width: 8, value: 7 }", "width: 8, value: Tag }");
    let source = format!(
        r#"{policy}
public machine main() crashes? Trap {{
    let first: |layout|::LayoutStorage<Reading, ReadingLayout<7u64>> = Reading::Temperature {{ degrees: -1i8 }};
    let second: |layout|::LayoutStorage<Reading, ReadingLayout<11u64>> = Reading::Temperature {{ degrees: -1i8 }};
    let first_bytes: @[u8; 2] = @first as @[u8; 2];
    let second_bytes: @[u8; 2] = @second as @[u8; 2];
    transition first_bytes[0] == 7u8 && second_bytes[0] == 11u8 {{
        true -> done(),
        false -> bad(),
    }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
    );
    assert_staged_tagged_exits_zero("tagged-generic-policies", &source);
}

#[test]
fn tagged_storage_preserves_cases_and_overlapping_payloads_in_saved_psi() {
    let program_directory =
        fixture("source-rust/application/tests/fixtures/layouts/run/tagged_reading");
    declared_exit::assert_declared_exit(&program_directory, "build.omg");

    let consumer_directory = project::stage("saved-tagged-reading", &[]);
    let target_name = target::TargetProfile::host().target_name();
    let saved_artifact = std::sync::Arc::new(emit_and_decode_psi(
        &program_directory,
        &consumer_directory.path().join("reading.psi"),
        target_name,
    ));
    let module = saved_artifact.semantic_module();
    let mut layouts = module
        .layouts
        .target_layout_applications
        .iter()
        .flat_map(|application| {
            application.realizations.iter().filter_map(move |layout| {
                let tags = layout.tagged.as_ref()?;
                (layout.target.as_ref() == target_name).then_some((application, layout, tags))
            })
        });
    let (application, layout, tags) = layouts.next().expect("Reading has a saved layout");
    assert!(layouts.next().is_none());
    assert_eq!(
        (layout.storage.byte_size, layout.storage.byte_alignment),
        (2, 1)
    );
    assert_eq!((tags.tag_byte_offset, tags.tag_byte_size), (0, 1));
    let [temperature, error] = &tags.cases[..] else {
        panic!("both case declarations must survive")
    };
    assert_eq!(
        (temperature.identity, temperature.ordinal, temperature.tag),
        (Some(3), 1, 7)
    );
    assert_eq!((error.identity, error.ordinal, error.tag), (Some(9), 0, 42));
    let [degrees] = &temperature.fields[..] else {
        panic!("temperature has one payload field")
    };
    let [code] = &error.fields[..] else {
        panic!("device error has one payload field")
    };
    assert_eq!((degrees.identity, code.identity), (Some(1), Some(1)));
    assert_ne!(degrees.key, code.key);
    let (fields, cases) = module
        .structural_type(application.record)
        .unwrap()
        .shape
        .sum_members()
        .unwrap();
    let geometry = layout.sum_geometry(fields, cases).unwrap();
    assert_eq!(geometry.case_field_offsets, [vec![1], vec![1]]);
    assert_eq!(geometry.case_for_tag(7), Some(1));
    assert_eq!(geometry.case_for_tag(42), Some(0));
    assert_eq!(geometry.case_for_tag(0), None);

    assert_returned_error(saved_artifact.clone(), error, temperature);
    let run_output = project::omega(
        consumer_directory.path(),
        &["run", "--target", target_name, "reading.psi"],
    );
    assert!(
        run_output.status.success() && run_output.stderr.is_empty(),
        "{run_output:?}"
    );
}

fn assert_returned_error(
    saved: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    error: &terminal_psi::TargetSumCase,
    temperature: &terminal_psi::TargetSumCase,
) {
    use semantic_vocabulary::{CanonicalStructuralPathSegment as Segment, IntegerValue};
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalObservationRoot::Result,
        TerminalScalarValue, TerminalStorageContents as Contents,
        TerminalStorageObservationValue::Storage,
    };

    let module = saved.semantic_module();
    let entry = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .declaration
                .as_ref()
                .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                .is_some_and(|name| name.contains("returned_error"))
        })
        .expect("emitted returned_error machine")
        .id;
    let host_trust = psi_authorization::HostProducerTrust::accept("tagged result test");
    let authorized =
        psi_authorization::authorize_terminal_artifact(saved, Some(&host_trust)).unwrap();
    let terminal_program = terminal_interpreter::TerminalProgram::admit(&authorized);
    let target_profile = target::TargetProfile::host();
    let artifact_view = authorized.artifact().view();
    let target_machines =
        psi_target_layouts::terminal_target_context(artifact_view, target_profile.target_name());
    let target_layouts = psi_target_layouts::admit_target_layouts(
        artifact_view,
        &target_machines,
        &target_profile.layout_target_facts().unwrap(),
    )
    .unwrap();
    let installation = terminal_program
        .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
            entry: Some(terminal_psi::TargetMachineCallable::Machine(entry)),
            target_machines: Some(&target_machines),
            target_layouts: Some(&target_layouts),
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
        })
        .unwrap();
    let mut instance = terminal_program
        .instantiate(terminal_interpreter::TerminalInstantiation {
            installation: Some(&installation),
            ..Default::default()
        })
        .unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(100_000))
        .unwrap();
    assert!(
        matches!(
            status,
            TerminalExecutionStatus::Complete(TerminalExecutionResult::ScalarCase(_))
        ),
        "{status:?}"
    );
    assert_eq!(
        instance.observe_storage(Result, &[]).unwrap(),
        Storage(Contents::Case(error.record_case))
    );
    let payload_path = |case: &terminal_psi::TargetSumCase| {
        [
            Segment::Case(case.record_case),
            Segment::Field(case.fields[0].record_field),
        ]
    };
    assert!(matches!(
        instance
            .observe_storage(Result, &payload_path(error))
            .unwrap(),
        Storage(Contents::Scalar {
            value: TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(255),
                ..
            },
            ..
        })
    ));
    assert_eq!(
        instance
            .observe_storage(Result, &payload_path(temperature))
            .unwrap_err(),
        terminal_interpreter::TerminalStorageObservationError::UnknownPath
    );
}

#[test]
fn tagged_layouts_refuse_invalid_placements_and_unproved_payload_access() {
    for (before, after, expected) in [
        ("value: 42", "value: 7", "layout cases share a tag value"),
        (
            "value: 42",
            "value: 256",
            "layout case value exceeds the tag width",
        ),
        (
            "At { offset: 1 }",
            "At { offset: 0 }",
            "simultaneously live layout placements overlap",
        ),
        ("entry_count: 4", "entry_count: 3", "layout omits field key"),
        (
            "degrees == -1i8",
            "reading.code == 255u8",
            "cannot prove selected case for payload access",
        ),
        (
            "let temperature_bytes: @[u8; 2] = @temperature as @[u8; 2];",
            "let raw: [u8; 2] = [8u8, 255u8];
             let decoded: @|layout|::LayoutStorage<Reading, ReadingLayout> =
                 @raw as @|layout|::LayoutStorage<Reading, ReadingLayout>;
             let temperature_bytes: @[u8; 2] = decoded as @[u8; 2];",
            "reference view requires target validity not established by its source bits",
        ),
    ] {
        let twin = TAGGED_READING.replacen(before, after, 1);
        assert_ne!(twin, TAGGED_READING);
        assert_reading_refused(&twin, expected);
    }

    let write_during_byte_loan = TAGGED_READING
        .replace("let temperature:", "mutable temperature:")
        .replace(
            "let error_bytes:",
            "temperature = Reading::DeviceError { code: 255u8 };\n    let error_bytes:",
        );
    assert_reading_refused(&write_during_byte_loan, "conflicting loans");
}

#[test]
fn tagged_raw_views_require_every_case_to_initialize_the_observed_bytes() {
    let (policy, _) = TAGGED_READING
        .split_once("machine observed_degrees")
        .unwrap();
    let policy = policy
        .replace(
            "#9 case DeviceError(#1 code: u8);",
            "#9 case DeviceError(#1 code: u8, #2 detail: u8);",
        )
        .replace(
            "|layout|::LayoutPlan { entries: entries, entry_count: 4, size_fixed: 2",
            "entries[4] = |layout|::FieldEntry { key: schema.cases[1].payload_fields[1].key, representation: |layout|::FieldPlan::At { offset: 2 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 5, size_fixed: 3",
        );
    let program = format!(
        "{policy}
public machine main() crashes? Trap {{
            let value: |layout|::LayoutStorage<Reading, ReadingLayout> = Reading::Temperature {{ degrees: -1i8 }};
            match size_of::<|layout|::LayoutStorage<Reading, ReadingLayout>>() == 3u64 {{
                true -> done(), false -> bad()
            }};
            machine done() {{}}
            machine bad() crashes Trap {{ crash Trap; }}
        }}"
    );
    let (checked, report) = check_reading(&program);
    assert!(checked.status.success(), "{report}");
    // DeviceError writes detail to byte two. Temperature has no field there.
    let with_view = program.replace(
        "match size_of",
        "let bytes: @[u8; 3] = @value as @[u8; 3];\n            match bytes[2] == 0u8 && size_of",
    );
    assert_ne!(with_view, program);
    assert_reading_refused(
        &with_view,
        "shared storage view contains bytes not initialized in every case",
    );
}

#[test]
fn tagged_storage_requires_the_constructor_of_its_exact_semantic_application() {
    let wrong_declaration = TAGGED_READING
        .replace(
            "public data Reading",
            "data OtherReading [copy] { #9 case DeviceError(#1 code: u8); #3 case Temperature(#1 degrees: i8); }\npublic data Reading",
        )
        .replace("= Reading::Temperature {", "= OtherReading::Temperature {");
    assert_reading_refused(
        &wrong_declaration,
        "incompatible data types because their declarations differ",
    );

    let applied = TAGGED_READING
        .replace(
            "data Reading [copy]",
            "data Reading<const Revision: u64> [copy]",
        )
        .replace("Layout<Reading>", "Layout<Reading<1u64>>")
        .replace("LayoutStorage<Reading,", "LayoutStorage<Reading<1u64>,")
        .replace("= Reading::", "= Reading::<1u64>::");
    let (output, report) = check_reading(&applied);
    assert!(output.status.success(), "{report}");
    let wrong_argument = applied.replace(
        "= Reading::<1u64>::Temperature",
        "= Reading::<2u64>::Temperature",
    );
    assert_ne!(wrong_argument, applied);
    assert_reading_refused(&wrong_argument, "Revision = 1");
}

#[test]
fn a_layout_query_of_a_record_the_policy_cannot_lay_out_is_refused() {
    let project_directory = fixture(
        "source-rust/application/tests/fixtures/layouts/fail/c_layout_unsupported_size_query",
    );
    project::assert_omega_refused(
        &project_directory,
        &["--check", "main.omg"],
        &[
            "layout policy for `Nested`",
            "entry_count 65 is outside 0..=64",
        ],
    );
}

#[test]
fn a_call_returns_the_borrowed_locations_alignment_in_native_and_psi() {
    let project_directory =
        fixture("source-rust/application/tests/fixtures/layouts/run/borrowed_alignment_contract");
    declared_exit::assert_declared_exit(&project_directory, "build.omg");
}

#[test]
fn a_literal_cannot_stand_in_for_a_borrowed_locations_alignment() {
    let project_directory =
        fixture("source-rust/application/tests/fixtures/layouts/fail/borrowed_alignment_contract");
    project::assert_omega_refused(
        &project_directory,
        &["--check", "build.omg"],
        &["cannot prove ensures contract for exit from alignment"],
    );
}

#[test]
fn a_layout_query_preserves_the_last_value_stored_in_a_field() {
    let source = r#"data Cell { field: u16; }
machine main() crashes? Trap {
    mutable cell: Cell = Cell { field: 0u16 };
    cell.field = 3u16;
    match size_of::<Cell>() == 2u64 && cell.field == 3u16 {
        true -> done(), false -> bad()
    };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    let scratch = project::stage(
        "stored-field-layout-guard",
        &[("main.omg", source), ("expected_native_exit.txt", "0")],
    );
    declared_exit::assert_declared_exit(scratch.path(), "main.omg");

    let overwritten = source.replace(
        "cell.field = 3u16;",
        "cell.field = 3u16;\n    cell.field = 4u16;",
    );
    project::write(scratch.path(), &[("main.omg", &overwritten)]);
    project::assert_omega_refused(scratch.path(), &["run", "main.omg"], &["Psi crash: Trap"]);
}

#[test]
fn indexed_and_shorthand_integer_operands_query_the_same_storage() {
    let source = r"const u13: u64 = 7u64;
machine value<const N: u64>() -> u64 { N }
machine select<T>() -> u64 { 11u64 }
machine main() crashes? Trap {
    let bytes: u64 = size_of::<u13>();
    let alignment: u64 = align_of::<i<65>>();
    match bytes >= 2u64 && bytes == size_of::<u<13>>()
        && size_of::<i65>() >= 9u64 && alignment == align_of::<i65>()
        && alignment > 0u64 && value::<u13>() == 7u64
        && select::<u<13>>() == 11u64 {
        true -> {}, false -> { crash Trap; },
    };
}";
    assert_staged_main_exits_zero("indexed-integer-layout-queries", source);
}

#[test]
fn layout_queries_measure_the_width_supplied_to_each_application() {
    let source = r"machine extent<const Bits: u64>() -> u64
requires Bits > 0u64
{ size_of::<u<Bits>>() }
machine alignment<const Bits: u64>() -> u64
requires Bits > 0u64
{ align_of::<i<Bits>>() }
machine main() crashes? Trap {
    match extent::<13u64>() == size_of::<u13>()
        && extent::<65u64>() == size_of::<u65>()
        && extent::<13u64>() < extent::<65u64>()
        && alignment::<65u64>() == align_of::<i65>() {
        true -> {}, false -> { crash Trap; },
    };
}";
    assert_staged_main_exits_zero("layout-queries-at-supplied-widths", source);
}

#[test]
fn a_named_integer_width_has_the_same_carrier_as_a_literal_width() {
    let source = r"const Bits: u64 = 13u64;
machine select<T>() -> u64 { size_of::<T>() }
machine main() crashes? Trap {
    match size_of::<u<Bits>>() == size_of::<u13>()
        && select::<i<Bits>>() == select::<i13>() {
        true -> {}, false -> { crash Trap; },
    };
}";
    assert_staged_main_exits_zero("named-integer-width-in-type-selections", source);
    for declaration in ["u32 = 13u32", "bool8 = true"] {
        assert_staged_main_refused(
            "invalid-width",
            &source.replace("u64 = 13u64", declaration),
            &["an integer width requires a value of type u64"],
        );
    }
}

#[test]
fn uncalled_layout_queries_still_require_positive_widths() {
    for body in [
        "{ size_of::<u<Bits>>() }",
        "requires size_of::<i<Bits>>() > 0u64 { 1u64 }",
    ] {
        assert_staged_main_refused(
            "layout-query-width-formation",
            &format!("machine extent<const Bits: u64>() -> u64 {body}\nmachine main() {{}}"),
            &["positive", "Bits"],
        );
    }
}

#[test]
fn evaluated_integer_widths_form_the_same_field_and_query_types_as_literals() {
    let source = r"machine width() -> u64 { 13u64 }
const Bits: u64 = width();
const Wide: u64 = 60u64 + 5u64;
data Computed { low: u<Bits>; high: i<Wide>; }
data Written { low: u<13u64>; high: i65; }
machine main() crashes? Trap {
    match size_of::<Computed>() == size_of::<Written>()
        && align_of::<Computed>() == align_of::<Written>()
        && size_of::<i<Wide>>() == size_of::<i65>()
        && align_of::<u<Bits>>() == align_of::<u13>() {
        true -> {}, false -> { crash Trap; },
    };
}";
    assert_staged_main_exits_zero("computed-width-layout", source);
}

#[test]
fn explicit_integer_widths_must_have_the_receiving_carrier() {
    for width in ["13u32", "13i64"] {
        assert_staged_main_refused(
            "numeric-input",
            &format!(
                "data Cell {{ value: u<{width}>; }}\nmachine read(cell: Cell) -> u13 {{ cell.value }}\nmachine main() {{}}"
            ),
            &["const argument for `width` of `u` must be a `u64`"],
        );
    }
}

#[test]
fn scalar_and_generic_layout_bounds_carry_through_arithmetic_in_native_and_psi() {
    let source = r#"data Row { tag: u8; count: u64; }
machine extent<T>() -> u64 requires size_of::<T>() <= 1024u64, align_of::<T>() <= 64u64 {
    size_of::<T>() + align_of::<T>()
}
machine slots<T>(x: u64) -> u64 { x / align_of::<T>() }
machine ratio<T>() -> u64 { size_of::<T>() / align_of::<T>() }
machine bytes<T>(count: u64) -> u64 requires count <= 100u64, size_of::<T>() <= 1024u64 {
    count * size_of::<T>()
}
machine align_up<T>(x: u64) -> u64 requires x <= 1000u64, align_of::<T>() <= 64u64 {
    let a: u64 = align_of::<T>();
    ((x + (a - 1u64)) / a) * a
}
machine padding<T>(x: u64) -> u64 {
    let a: u64 = align_of::<T>();
    a - (x % a)
}
machine small_size<T>() -> u32 requires size_of::<T>() <= 65536u64 {
    size_of::<T>() as u32
}
machine guarded_bytes(count: u64) -> u64 {
    let outcome: u64 = match count <= 100u64 {
        true -> count * size_of::<Row>(),
        false -> 0u64,
    };
    outcome
}
machine concrete_round(x: u64) -> u64 requires x <= 1000u64 {
    let a: u64 = align_of::<Row>();
    ((x + (a - 1u64)) / a) * a
}
machine concrete_narrow() -> u32 { size_of::<Row>() as u32 }
machine main() crashes? Trap {
    let scalar_sum: u64 = size_of::<u8>() + align_of::<u8>() + size_of::<u32>() + align_of::<u64>();
    let row_extent: u64 = extent::<Row>();
    let u64_extent: u64 = extent::<u64>();
    let row_slots: u64 = slots::<Row>(32u64);
    let u32_slots: u64 = slots::<u32>(12u64);
    let row_ratio: u64 = ratio::<Row>();
    let row_bytes: u64 = bytes::<Row>(4u64);
    let u32_bytes: u64 = bytes::<u32>(5u64);
    let rounded: u64 = align_up::<Row>(17u64);
    let concrete_rounded: u64 = concrete_round(17u64);
    let pad: u64 = padding::<Row>(11u64);
    let narrow: u32 = small_size::<Row>();
    let row_narrow: u32 = concrete_narrow();
    let guarded: u64 = guarded_bytes(3u64);
    transition scalar_sum == 14u64 && row_extent == 24u64 && u64_extent == 16u64
        && row_slots == 4u64 && u32_slots == 3u64 && row_ratio == 2u64
        && row_bytes == 64u64 && u32_bytes == 20u64 && rounded == 24u64
        && concrete_rounded == 24u64 && pad == 5u64 && narrow == 16u32
        && row_narrow == 16u32 && guarded == 48u64 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    assert_staged_main_exits_zero("layout-bounds-arithmetic-scalar-generic", source);

    for (case_name, bad_source, expected_fragment) in [
        (
            "scalar-underflow",
            "machine main() { let x: u64 = size_of::<u8>() - 2u64; }",
            "bounds [-1, -1] lie outside",
        ),
        (
            "concrete-overflow",
            "data Row { tag: u8; count: u64; }\nmachine bad() -> u64 { size_of::<Row>() + 18446744073709551615u64 }\nmachine main() { let x: u64 = bad(); }",
            "lie outside",
        ),
        (
            "unbounded-runtime-mul",
            "data Row { tag: u8; count: u64; }\npublic machine bad(n: u64) -> u64 { n * size_of::<Row>() }\nmachine main() { let x: u64 = bad(1u64); }",
            "lie outside",
        ),
        (
            "zst-division",
            "data Empty {}\nmachine bad(x: u64) -> u64 { x / size_of::<Empty>() }\nmachine main() { let y: u64 = bad(8u64); }",
            "bounds [0, 0] lie outside [1,",
        ),
        (
            "open-generic-overflow",
            "data Row { tag: u8; count: u64; }\nmachine bad<T>() -> u64 { size_of::<T>() + 18446744073709551615u64 }\nmachine main() { let x: u64 = bad::<Row>(); }",
            "may overflow",
        ),
        (
            "generic-call-violating-layout-contract",
            "data Big { bytes: [u8; 2048]; }\nmachine small<T>() -> u64 requires size_of::<T>() <= 1024u64 { size_of::<T>() + 1u64 }\nmachine main() { let x: u64 = small::<Big>(); }",
            "scalar predicate is false",
        ),
    ] {
        assert_staged_main_refused(case_name, bad_source, &[expected_fragment]);
    }
}

#[test]
fn align_of_view_carries_checked_bounds_through_arithmetic_in_native_and_psi() {
    let source = r#"data Row { tag: u8; count: u64; }
machine view_arith(view: @[u64]) -> u64 requires view.length > 0u64 {
    let a: u64 = align_of(view);
    (a + 1u64) + (a - 1u64) + (16u64 / a) + (size_of::<Row>() - a)
}
machine main() crashes? Trap {
    let words: [u64; 2] = [10u64, 20u64];
    let view: @[u64] = @words[..];
    let fresh_slack: u64 = align_of(view) - 8u64;
    let combined: u64 = view_arith(view);
    // a == 8 -> (9) + (7) + (2) + (16 - 8 = 8) = 26
    transition fresh_slack == 0u64 && combined == 26u64 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    assert_staged_main_exits_zero("align-of-view-bounds-arithmetic", source);

    for (case_name, bad_source) in [
        (
            "view-align-unguarded-public-slice",
            "public machine bad(view: @[u64]) -> u64 { align_of(view) }",
        ),
        (
            "view-align-empty-slice",
            "machine bad(view: @[u64]) -> u64 { align_of(view) }\nmachine main() { let a: [u64; 1] = [1u64]; let x: u64 = bad(@a[0..0]); }",
        ),
        (
            "view-align-unproved-sub-2",
            "public machine bad(view: @[u64]) -> u64 requires view.length > 0u64 { align_of(view) - 2u64 }",
        ),
        (
            "view-align-invalid-literal",
            "machine main() { let x: u64 = align_of(7u64); }",
        ),
    ] {
        assert_staged_main_refused(case_name, bad_source, &[]);
    }
}

#[test]
fn code_layout_selected_machine_agrees_native_and_retained_psi() {
    let positive_directory = compile_and_execute_retained_code_layout(
        "samples/spec/layouts/selected_native_code_layout/local",
        "code-layout-native-psi",
        true,
    );

    project::assert_omega_refused(
        &positive_directory,
        &["run", "build.omg"],
        &["NativeCodeLayout"],
    );
    project::assert_omega_refused(
        &fixture("samples/spec/layouts/selected_native_code_layout/invalid_local"),
        &["--check", "build.omg"],
        &[
            "late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation",
        ],
    );
}

#[test]
fn code_layout_target_body_agrees_native_and_retained_psi() {
    let _ = compile_and_execute_retained_code_layout(
        "samples/spec/layouts/selected_native_code_layout/target_body",
        "code-layout-target-body-psi",
        false,
    );
}

#[test]
fn address_of_selected_machine_agrees_in_native_and_psi_and_refuses_invalid_uses() {
    let source = r#"machine selected<T, const Salt: u64>(value: T) -> T { value }
machine main() crashes? Trap {
    let local_value: u64 = 42u64;
    let first: address = address_of::<selected<u64, 7>>();
    let second: address = address_of::<selected<u64, 7>>();
    let storage: address = address_of(@local_value);
    transition first != 0 && first == second && first != storage && storage != 0 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    assert_staged_main_exits_zero("address-of-selected-machine", source);

    for (case_name, bad_source, expected_fragment) in [
        (
            "address-of-data-type",
            "data Boxed { value: u64; }\nmachine main() { _ = address_of::<Boxed>(); }",
            "requires one exact executable machine application",
        ),
        (
            "address-of-machine-in-const",
            "machine selected(value: u64) -> u64 { value }\nconst ENTRY: address = address_of::<selected>();\nmachine main() { let observed: address = ENTRY; transition observed != 0 { true -> done(), _ -> done() } machine done() {} }",
            "address exposure cannot determine a portable compile-time constant",
        ),
    ] {
        assert_staged_main_refused(case_name, bad_source, &[expected_fragment]);
    }
}

#[test]
fn untagged_integer_views_observe_each_others_writes() {
    let program_directory = project::stage(
        "untagged-reading",
        &[
            ("main.omg", UNTAGGED_READING),
            ("build.omg", TAGGED_BUILD),
            ("expected_native_exit.txt", "0"),
        ],
    );
    declared_exit::assert_declared_exit(program_directory.path(), "build.omg");
    let target_name = target::TargetProfile::host().target_name();
    let artifact = emit_and_decode_psi(
        program_directory.path(),
        &program_directory.path().join("reading.psi"),
        target_name,
    );
    let run_output = project::omega(
        program_directory.path(),
        &["run", "--target", target_name, "reading.psi"],
    );
    let (succeeded, stderr) = project::status(&run_output);
    assert!(succeeded && stderr.is_empty(), "{run_output:?}");

    let mut module = artifact.semantic_module().clone();
    let layout = module
        .layouts
        .target_layout_applications
        .iter_mut()
        .flat_map(|application| &mut application.realizations)
        .find(|layout| layout.target.as_ref() == target_name && !layout.overlay_members.is_empty())
        .unwrap();
    let [first, second] = layout.overlay_members.as_mut_slice() else {
        panic!("two overlay members")
    };
    assert_eq!(first.group, second.group);
    second.group = first.group.wrapping_add(1);
    let encoded = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let error = terminal_codec::ClosedTerminalModule::from_semantic_bytes(encoded.semantic_bytes())
        .unwrap_err();
    assert!(error.to_string().contains("overlap"), "{error}");
}

#[test]
fn zeroed_array_elements_share_bits_within_each_element() {
    let program = UNTAGGED_READING
        .replace(
            "mutable reading: |layout|::LayoutStorage<Reading, ReadingLayout>;",
            "mutable readings: [|layout|::LayoutStorage<Reading, ReadingLayout>; 2];",
        )
        .replace("reading.", "readings[1].")
        .replace(
            "transition cold &&",
            "transition readings[0].code == 0u8 && cold &&",
        );
    assert_staged_tagged_exits_zero("zeroed-array-overlay", &program);
}

fn separate_reading_fields(source: &str) -> String {
    source
        .replace(
            "schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 }",
            "schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 1 }",
        )
        .replace("size_fixed: 1", "size_fixed: 2")
}

#[test]
fn overlay_writes_invalidate_facts_only_on_intersecting_fields() {
    let program = format!(
        "{policy}public machine main() crashes? Trap {{
    mutable reading: |layout|::LayoutStorage<Reading, ReadingLayout>;
    reading.code = 1u8;
    reading.temperature = -1i8;
    let diff: u8 = 7u8 - reading.code;
    transition diff == 6u8 {{ true -> done(), false -> bad(), }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
",
        policy = untagged_reading_policy()
    );
    assert_reading_refused(&program, "the operands are not provably in range");
    let (accepted, report) = check_reading(&separate_reading_fields(&program));
    assert!(accepted.status.success(), "{report}");
}

#[test]
fn exclusive_overlay_borrows_depend_on_the_occupied_bits() {
    let siblings = format!(
        "{policy}
machine set_both(code: @mutable u8, temperature: @mutable i8) {{
    $code = 8u8;
    $temperature = 3i8;
}}
public machine main() crashes? Trap {{
    mutable reading: |layout|::LayoutStorage<Reading, ReadingLayout>;
    set_both(@mutable reading.code, @mutable reading.temperature);
    transition reading.code == 8u8 && reading.temperature == 3i8 {{ true -> done(), false -> bad(), }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
",
        policy = untagged_reading_policy()
    );
    assert_reading_refused(&siblings, "conflicting loans");
    assert_staged_tagged_exits_zero(
        "disjoint-overlay-borrows",
        &separate_reading_fields(&siblings),
    );
}

#[test]
fn overlay_construction_requires_values_that_share_one_representation() {
    let compatible = format!(
        "{policy}
public machine main() crashes? Trap {{
    let reading: |layout|::LayoutStorage<Reading, ReadingLayout> = Reading {{ code: 3u8, temperature: 3i8 }};
    transition reading.code == 3u8 && reading.temperature == 3i8 {{ true -> done(), false -> bad(), }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
",
        policy = untagged_reading_policy()
    );
    assert_reading_refused(
        &compatible.replace("temperature: 3i8", "temperature: 4i8"),
        "overlay field values disagree on shared bits",
    );
    assert_staged_tagged_exits_zero("compatible-overlay-construction", &compatible);
}
