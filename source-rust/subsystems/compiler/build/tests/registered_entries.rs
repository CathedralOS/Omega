// Integration tests verifying registered test-entry adapters, mutable-view and
// array-window reborrowing, core float/word/streaming-store admission, and
// refusal of untrusted user overloads claiming core names.
use platform_custody::temporary_directory::TemporaryDirectory;
use project_build::{PlannedProduct, TestExecution};
use target::TargetProfile;

const BUILD: &str = include_str!("fixtures/registered_entries/run/observations/build.omg");
const PRODUCT: &str = include_str!("fixtures/registered_entries/run/observations/main.omg");
const WORD_BUILD: &str = include_str!("fixtures/registered_entries/run/byte_words/build.omg");
const WORD_PRODUCT: &str = include_str!("fixtures/registered_entries/run/byte_words/main.omg");
const STORE_BUILD: &str = include_str!("fixtures/registered_entries/run/streaming_store/build.omg");
const STORE_PRODUCT: &str =
    include_str!("fixtures/registered_entries/run/streaming_store/main.omg");
const VIEW_BUILD: &str =
    include_str!("fixtures/registered_entries/run/mutable_view_field/build.omg");
const VIEW_PRODUCT: &str =
    include_str!("fixtures/registered_entries/run/mutable_view_field/main.omg");

#[test]
fn test_planning_records_one_judgment_for_single_and_shared_programs() {
    use artifacts::compile_timings::{CompileTimings, source};

    let pair = format!(
        "{VIEW_PRODUCT}\npublic machine second() satisfies Checks::run crashes? Trap {{ check_mutable_view_field(); }}"
    );
    let target = TargetProfile::host();
    let profiles = [target];
    let judgment = source::JUDGE_SOURCE.label();
    for (product, count) in [(VIEW_PRODUCT, 1), (pair.as_str(), 2)] {
        let (_directory, planned) = fixture(VIEW_BUILD, product, target);
        let stage = planned.product_stage(&profiles).unwrap();
        let mut timings = CompileTimings::enabled();
        let plan = stage
            .plan_registered_tests(
                target,
                &[],
                TestExecution::Interpret,
                &Default::default(),
                &mut timings,
            )
            .unwrap();
        assert_eq!(plan.rows().count(), count);
        let checks: u64 = timings
            .phases()
            .iter()
            .filter(|phase| phase.phase.ends_with(&judgment))
            .map(|phase| phase.measurements)
            .sum();
        assert_eq!(checks, 1, "{timings:?}");
    }
}

#[test]
fn storing_a_mutable_byte_parameter_reborrows_its_exact_window() {
    let rows = interpret(VIEW_BUILD, VIEW_PRODUCT).unwrap();
    assert!(
        rows.iter()
            .any(|row| row.contains("check_mutable_view_field")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn a_stored_mutable_view_requires_matching_access_and_element_type() {
    for source in [
        VIEW_PRODUCT.replace("output: output", "output: source"),
        VIEW_PRODUCT.replacen("mutable [u8]", "mutable [u16]", 1),
    ] {
        let error = interpret(VIEW_BUILD, &source).unwrap_err();
        assert!(error.contains("TypeMismatch"), "{error}");
    }
}

const WINDOW_BUILD: &str =
    include_str!("fixtures/registered_entries/run/array_window_store/build.omg");
const WINDOW_PRODUCT: &str =
    include_str!("fixtures/registered_entries/run/array_window_store/main.omg");

#[test]
fn replacing_an_array_parameter_writes_only_the_lent_elements() {
    let rows = interpret(WINDOW_BUILD, WINDOW_PRODUCT).unwrap();
    assert!(
        rows.iter()
            .any(|row| row.contains("check_array_window_store")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn replacing_an_array_parameter_requires_matching_extent() {
    let source = WINDOW_PRODUCT.replace("[513i16, -27i16]", "[513i16]");
    let error = interpret(WINDOW_BUILD, &source).unwrap_err();
    assert!(
        error.contains("expects an array with 2 elements but the supplied array has 1")
            && error.contains("write_pair"),
        "{error}"
    );
}

const FLOAT_BUILD: &str =
    include_str!("fixtures/registered_entries/run/float_conversions/build.omg");
const FLOAT_PRODUCT: &str =
    include_str!("fixtures/registered_entries/run/float_conversions/main.omg");

#[test]
fn core_float_conversions_dispatch_on_the_expected_result_policy() {
    let rows = interpret(FLOAT_BUILD, FLOAT_PRODUCT).unwrap();
    assert!(
        rows.iter()
            .any(|row| row.contains("check_conversions")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn later_cohort_group_retains_host_provider_bindings() {
    let build = FLOAT_BUILD.replace(
        "_ = builder.tests.group::<|app|::Checks::run>();",
        "_ = builder.tests.group::<|app|::PlainChecks::run>();\n    _ = builder.tests.group::<|app|::Checks::run>();",
    );
    let source = format!(
        "{FLOAT_PRODUCT}\npublic trait PlainChecks {{\n    machine run()\n        crashes? Trap;\n}}\n\npublic machine check_plain()\n    satisfies PlainChecks::run\n    crashes? Trap\n{{\n}}\n"
    );
    let rows = interpret(&build, &source).unwrap();
    assert!(
        rows.iter()
            .any(|row| row.contains("check_plain") && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
    assert!(
        rows.iter()
            .any(|row| row.contains("check_conversions")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn trapping_float_conversions_keep_their_range_guard() {
    // Remove the assertion's crash so only the conversion can signal Trap.
    let unchecked = FLOAT_PRODUCT.replace("crash Trap;", "");
    for (valid, invalid) in [("23.5f32", "32768.0f32"), ("-23.5", "-32769.0")] {
        let source = unchecked.replace(valid, invalid);
        let error = interpret(FLOAT_BUILD, &source).unwrap_err();
        assert!(error.contains("crashed with Trap"), "{error}");
    }
}

#[test]
fn rounded_lower_bounds_preserve_the_trapping_conversion_contract() {
    let wide = FLOAT_PRODUCT
        .replace("i16", "i32")
        .replace("I16", "I32")
        .replace("40000.0", "5000000000.0")
        .replace("32767i32", "2147483647i32")
        .replace("-32768i32", "-2147483648i32");
    interpret(FLOAT_BUILD, &wide).unwrap();
}

#[test]
fn user_conversions_cannot_claim_a_core_overload_by_name() {
    let source = format!(
        "{}\npublic boundary machine I16::from_f32(value: f32) -> i16 in |policy|::Saturating;\n",
        FLOAT_PRODUCT.replacen("|fp|::I16::from_f32", "I16::from_f32", 1)
    );
    let error = interpret(FLOAT_BUILD, &source).unwrap_err();
    assert!(
        error.contains("boundary requirement `I16::from_f32 in Saturating` has no provider"),
        "{error}"
    );
}

#[test]
fn byte_words_use_the_lent_storage_in_little_endian_order() {
    let rows = interpret(WORD_BUILD, WORD_PRODUCT).unwrap();
    assert!(
        rows.iter().any(
            |row| row.contains("check_byte_words") && row.contains("passed on Psi interpreter")
        ),
        "{rows:?}"
    );
}

#[test]
fn byte_words_must_fit_the_view_even_when_the_backing_array_is_larger() {
    for access in [
        "store_u64_le(view, 4u64",
        "load_u64_le(@buffer[1u64..13u64], 4u64",
    ] {
        let source = WORD_PRODUCT.replace(access, &access.replace("4u64", "5u64"));
        let error = interpret(WORD_BUILD, &source).unwrap_err();
        assert!(
            error.contains("cannot prove index is within length"),
            "{access}: {error}"
        );
    }
}

#[test]
fn word_stores_require_a_mutable_view_and_the_declared_width() {
    for (source, expected) in [
        (
            WORD_PRODUCT
                .replace("view: @mutable [u8]", "view: @[u8]")
                .replace("write_words(@mutable buffer", "write_words(@buffer"),
            "TypeMismatch",
        ),
        (
            WORD_PRODUCT.replace("0x12345678u32);", "0x12345678u64);"),
            "literal has scalar carrier `u64` but its context requires `u32`",
        ),
    ] {
        let error = interpret(WORD_BUILD, &source).unwrap_err();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn an_untrusted_word_load_still_requires_provider_admission() {
    let source = format!(
        "{}\npublic boundary machine load_u32_le(view: @[u8], offset: u64) -> u32 reaches none;\n",
        WORD_PRODUCT.replace("|bytes|::load_u32_le", "load_u32_le")
    );
    let error = interpret(WORD_BUILD, &source).unwrap_err();
    assert!(
        error.contains("boundary requirement `load_u32_le` has no provider"),
        "{error}"
    );
}

#[test]
fn streaming_stores_replace_whole_arrays_and_borrowed_windows() {
    let rows = interpret(STORE_BUILD, STORE_PRODUCT).unwrap();
    assert!(
        rows.iter().any(|row| row.contains("check_streaming_stores")
            && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn both_streaming_stores_publish_checked_replacements() {
    let target = TargetProfile::host();
    let (_directory, product) = fixture(STORE_BUILD, STORE_PRODUCT, target);
    let profiles = [target];
    let stage = product.product_stage(&profiles).unwrap();
    let mut timings = source_compiler::CompileTimings::default();
    let compiled =
        compiler::compile_product_via_side_tables(&stage.source(), None, &mut timings).unwrap();
    let stores = compiled
        .psi
        .view()
        .module()
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::StoreStructuralField {
                    streaming: true,
                    ..
                }
            )
        })
        .count();
    assert_eq!(stores, 2);
}

#[test]
fn streaming_stores_accept_forwarded_array_loans() {
    let source = format!(
        "{}\nmachine forward(destination: @mutable [u8; 16], value: @[u8; 16]) {{\n    |hints|::store_stream_u8x16(destination, value);\n}}\n",
        STORE_PRODUCT.replace("|hints|::store_stream_u8x16", "forward")
    );
    interpret(STORE_BUILD, &source).unwrap();
}

#[test]
fn streaming_stores_require_the_declared_loans_and_shape() {
    for source in [
        STORE_PRODUCT.replace("@mutable output,", "@output,"),
        STORE_PRODUCT.replace("output: [u8; 16]", "output: [u8; 17]"),
        STORE_PRODUCT.replace("store_stream_u8x16", "store_stream_f32x8"),
    ] {
        let error = interpret(STORE_BUILD, &source).unwrap_err();
        assert!(error.contains("TypeMismatch"), "{error}");
    }
}

#[test]
fn a_same_named_streaming_store_still_requires_a_provider() {
    let source = format!(
        "{}\npublic boundary machine store_stream_u8x16(destination: @mutable [u8; 16], value: @[u8; 16]) reaches none;\n",
        STORE_PRODUCT.replace("|hints|::store_stream_u8x16", "store_stream_u8x16")
    );
    let error = interpret(STORE_BUILD, &source).unwrap_err();
    assert!(
        error.contains("boundary requirement `store_stream_u8x16` has no provider"),
        "{error}"
    );
}

fn fixture(
    build: &str,
    source: &str,
    target: TargetProfile,
) -> (TemporaryDirectory, std::rc::Rc<PlannedProduct>) {
    let directory = TemporaryDirectory::create("registered_entries", false).unwrap();
    let path = directory.path().join("build.omg");
    std::fs::write(&path, build).unwrap();
    std::fs::write(directory.path().join("main.omg"), source).unwrap();
    let product = package_manager::project::open_product(
        &path,
        target,
        true,
        &directory.path().join(".omega-build"),
        None,
    )
    .unwrap();
    (directory, product)
}

fn interpret(build: &str, source: &str) -> Result<Vec<String>, String> {
    let target = TargetProfile::host();
    let (_directory, product) = fixture(build, source, target);
    let profiles = [target];
    let stage = product.product_stage(&profiles).unwrap();
    stage
        .plan_registered_tests(
            target,
            &[],
            TestExecution::Interpret,
            &Default::default(),
            &mut Default::default(),
        )
        .and_then(|plan| plan.execute())
        .map_err(|diagnostics| {
            diagnostics
                .into_iter()
                .map(|diagnostic| diagnostic.message)
                .collect::<Vec<_>>()
                .join("\n")
        })
}

#[test]
fn registered_adapter_lends_local_storage_and_executes_core_observations() {
    let rows = interpret(BUILD, PRODUCT).expect("run the selected adapter");
    assert!(
        rows.iter()
            .any(|row| row.contains("check_observations")
                && row.contains("passed on Psi interpreter")),
        "{rows:?}"
    );
}

#[test]
fn a_mutable_parameter_alone_does_not_install_storage() {
    let error = interpret(&BUILD.replace(", |app|::with_fixture", ""), PRODUCT).unwrap_err();
    assert!(
        error.contains("hosted `ProgramEntry` exposes no arrival parameters")
            && error.contains("`check_observations` declares 1 visible parameters"),
        "{error}"
    );
}

#[test]
fn a_user_declaration_cannot_claim_a_core_operation_by_name() {
    for (qualified, name, signature) in [
        (
            "|integer|::trailing_zeros_u64",
            "trailing_zeros_u64",
            "(value: u64) -> u64",
        ),
        ("|bytes|::no_nul", "no_nul", "(bytes: @[u8]) -> bool8"),
    ] {
        let source = format!(
            "{}\npublic boundary machine {name}{signature} reaches none;\n",
            PRODUCT.replace(qualified, name)
        );
        let error = interpret(BUILD, &source).unwrap_err();
        assert!(
            error.contains(&format!("boundary requirement `{name}` has no provider")),
            "{name}: {error}"
        );
    }
}
