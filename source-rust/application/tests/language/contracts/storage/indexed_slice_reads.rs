// We check that guarded indexed slice and array reads satisfy callee requirements until a write invalidates the slice, and refuse out-of-bounds or non-NUL calls.

use super::program;

#[test]
fn two_byte_views_report_the_missing_comparison_not_an_unresolved_parameter() {
    let source = r#"machine first(left: @[u8], right: @[u8]) -> u8
    requires left == right
{
    0
}
machine main() {
    _ = first("abc", "abd");
}
"#;
    program::assert_check_refused(source, &["byte-view content comparison", "main.omg:2:14"]);
}

#[test]
fn byte_view_contract_observes_contents() {
    let source = include_str!("../../../fixtures/contracts/run/byte_view_equality/main.omg");
    program::assert_silent_return(source);
    let different = source.replace("first(\"&\")", "first(\"|\")");
    program::assert_check_refused(
        &different,
        &["cannot prove requires contract for call first"],
    );
    let post = source.replace("requires op", "ensures op");
    program::assert_check_refused(
        &post,
        &["cannot prove ensures contract for exit from first"],
    );
    let inequality = source.replace("== \"&\"", "!= \"x\"");
    program::assert_silent_return(&inequality);
    let longer = source.replace("\"&\"", "\"abc\"");
    program::assert_silent_return(&longer);
    let mismatch = longer.replace("first(\"abc\")", "first(\"abd\")");
    program::assert_check_refused(
        &mismatch,
        &["cannot prove requires contract for call first"],
    );
}

#[test]
fn a_single_store_extends_the_proved_prefix_by_one_cell() {
    let source = include_str!("../../../fixtures/contracts/run/guarded_copy_next/main.omg");
    program::assert_silent_return(source);
    let one_too_many = source.replace("slot + 1", "slot + 2");
    program::assert_check_refused(
        &one_too_many,
        &["cannot prove ensures contract for exit from copy_next"],
    );
}

const SOURCE: &str = r#"machine take(view: @[u8], i: u64) -> u8
requires i < view.length
requires view[i] == 47u8
{ view[i] }
public machine replace(view: @mutable [u8], i: u64)
requires i < view.length
{ view[i] = 0u8; }
machine guarded(view: @mutable [u8], i: u64) -> u8
requires i < view.length {
    let result: u8 = match view[i] == 47u8 {
        true -> take(view, i),
        false -> 0u8,
    };
    result
}
machine main() crashes? Trap {
    mutable data: [u8; 3] = [23u8, 47u8, 0u8];
    match guarded(@mutable data[..], 1u64) == 47u8 {
        true -> {},
        false -> { crash Trap; },
    };
}
"#;

#[test]
fn a_guarded_slice_element_meets_the_callee_requirement() {
    for carrier in ["u8", "u32"] {
        program::assert_silent_return(&SOURCE.replace("u8", carrier));
    }
}

#[test]
fn a_call_that_overwrites_the_byte_retires_the_guard() {
    let changed = SOURCE.replace(
        "true -> take(view, i)",
        "true -> { replace(view, i); take(view, i) }",
    );
    let (output, report) = program::invoke(&changed, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("call take from guarded") && report.contains("view[i] == 47"),
        "{report}"
    );
}

#[test]
fn a_guard_on_a_shared_subslice_reads_that_subslices_first_element() {
    let source = r"machine take(view: @[u32], i: u64) -> u32
requires i < view.length
requires view[i] == 47u32
{ view[i] }
machine guarded(left: @[u32]) -> u32
requires 1u64 < left.length {
    let tail: @[u32] = @left[1u64..];
    transition 0u64 < tail.length && tail[0u64] == 47u32 {
        true -> take(tail, 0u64), false -> 0u32,
    }
}
machine main() crashes? Trap {
    let a: [u32; 2] = [0u32, 47u32];
    let b: [u32; 2] = [47u32, 0u32];
    match guarded(@a[..]) == 47u32 && guarded(@b[..]) == 0u32 {
        true -> {}, false -> { crash Trap; },
    };
}";
    program::assert_silent_return(source);

    let shifted = source.replace("tail[0u64] == 47u32", "left[0u64] == 47u32");
    let (output, report) = program::invoke(&shifted, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("call take from guarded"), "{report}");
}

#[test]
fn runtime_computed_index_contracts_execute_and_refuse_out_of_bounds_calls() {
    let source = r#"machine send_prefix(text: @[u8; 4], len: u64) -> u8
requires len > 0u64 && len <= 4u64
requires text[len - 1u64] == 0u8
ensures result == 0u8
{ text[len - 1u64] }
machine send_slice(text: @[u8]) -> u8
requires text.length > 0u64
requires text[text.length - 1u64] == 0u8
ensures result == 0u8
{ text[text.length - 1u64] }
machine guarded_prefix(buf: @mutable [u8; 4], len: u64) -> u8
requires len > 0u64 && len <= 4u64 {
    transition buf[len - 1u64] == 0u8 {
        true -> send_prefix(buf, len),
        false -> 1u8,
    }
}
machine main() crashes? Trap {
    mutable buf: [u8; 4] = [65u8, 66u8, 67u8, 0u8];
    let fixed: u8 = send_prefix(@buf, 4u64);
    let runtime: u8 = guarded_prefix(@mutable buf, 4u64);
    let slice: u8 = match buf[3u64] == 0u8 {
        true -> send_slice(@buf[..]),
        false -> 1u8,
    };
    transition fixed == 0u8 && runtime == 0u8 && slice == 0u8 {
        true -> {},
        false -> { crash Trap; },
    }
}"#;
    program::assert_silent_return(source);

    for (label, changed) in [
        (
            "zero length",
            source.replace("send_prefix(@buf, 4u64)", "send_prefix(@buf, 0u64)"),
        ),
        (
            "past fixed extent",
            source.replace("send_prefix(@buf, 4u64)", "send_prefix(@buf, 5u64)"),
        ),
        (
            "non-zero trailing byte",
            source.replace("[65u8, 66u8, 67u8, 0u8]", "[65u8, 66u8, 67u8, 68u8]"),
        ),
        (
            "missing slice lower bound",
            source.replace("requires text.length > 0u64", ""),
        ),
    ] {
        let (output, report) = program::invoke(&changed, &["--check"]);
        assert!(
            !output.status.success(),
            "{label} must be refused: {report}"
        );
    }
}

#[test]
fn std_send_string_checks_trailing_nul_and_refuses_zero_length() {
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as fs;
use {omega}/language/core/authority/presentation_authority.omg as presentation;
use {omega}/language/core/authority/process_authority.omg as streams;
use {omega}/language/core/process/process_exit.omg as process;
use {omega}/language/core/authority/time_authority.omg as time;
use {omega}/language/core/memory/unsafe.omg as trust;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "send_string_check" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);
    let allowed: [BoundaryServiceReference; 17] = [
        Build::service::<|trust|::ForeignCodeExecution>(builder),
        Build::service::<|presentation|::WindowManagement>(builder),
        Build::service::<|presentation|::SurfacePresentation>(builder),
        Build::service::<|presentation|::WindowEventObservation>(builder),
        Build::service::<|presentation|::WindowEventDispatch>(builder),
        Build::service::<|presentation|::GlobalInputObservation>(builder),
        Build::service::<|time|::ClockObservation>(builder),
        Build::service::<|time|::ExecutionDelay>(builder),
        Build::service::<|fs|::FilesystemContentRead>(builder),
        Build::service::<|fs|::FilesystemContentWrite>(builder),
        Build::service::<|fs|::FilesystemMetadataQuery>(builder),
        Build::service::<|fs|::FilesystemMetadataMutation>(builder),
        Build::service::<|fs|::DirectoryEnumeration>(builder),
        Build::service::<|fs|::FilesystemNamespaceMutation>(builder),
        Build::service::<|streams|::StandardInput>(builder),
        Build::service::<|streams|::StandardOutput>(builder),
        Build::service::<|process|::ProcessExit>(builder)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
}
"#;
    let template = |body: &str| {
        format!(
            r#"use {{system}}/window/platforms/darwin/gui.omg as gui;
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;
use {{omega}}/language/core/authority/presentation_authority.omg as presentation;
use {{omega}}/language/core/authority/process_authority.omg as process;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/authority/time_authority.omg as time;
use {{omega}}/language/core/memory/unsafe.omg as trust;
public machine main()
reaches
    |trust|::ForeignCodeExecution + |presentation|::WindowManagement + |presentation|::SurfacePresentation +
    |presentation|::WindowEventObservation + |presentation|::WindowEventDispatch + |presentation|::GlobalInputObservation +
    |time|::ClockObservation + |time|::ExecutionDelay + |authority|::FilesystemContentRead +
    |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataQuery + |authority|::FilesystemMetadataMutation +
    |authority|::DirectoryEnumeration + |authority|::FilesystemNamespaceMutation + |process|::StandardInput +
    |process|::StandardOutput + |process_exit|::ProcessExit
invokes |gui|::ObjectiveC
{{
    {body}
}}
"#
        )
    };
    let check_macos = |main_source: &str| {
        let scratch = program::project::stage(
            "omega-send-string",
            &[("build.omg", build), ("main.omg", main_source)],
        );
        program::observations::run(
            &scratch,
            &[
                "--check",
                "--target",
                "macos_arm64",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
            ],
            &["build.omg"],
        )
    };

    let valid = template(
        "let text: [u8; 4] = [65u8, 66u8, 67u8, 0u8];\n    let _: u64 = |gui|::ObjectiveC::send_string::<4>(0u64, 0u64, @text);",
    );
    let (output, report) = check_macos(&valid);
    assert!(
        output.status.success(),
        "valid std send_string::<4> must pass --check: {report}"
    );

    let zero_length = template(
        "let empty: [u8; 0] = [];\n    let _: u64 = |gui|::ObjectiveC::send_string::<0>(0u64, 0u64, @empty);",
    );
    let (output, report) = check_macos(&zero_length);
    assert!(
        !output.status.success(),
        "zero-length std send_string::<0> must be refused: {report}"
    );
    assert!(
        !report.contains("no readable scalar at its indexed path"),
        "zero-length std send_string::<0> must fail its bounds obligation, not term formation: {report}"
    );

    let non_nul = template(
        "let text: [u8; 4] = [65u8, 66u8, 67u8, 68u8];\n    let _: u64 = |gui|::ObjectiveC::send_string::<4>(0u64, 0u64, @text);",
    );
    let (output, report) = check_macos(&non_nul);
    assert!(
        !output.status.success(),
        "non-NUL std send_string::<4> must be refused: {report}"
    );
}

#[test]
fn record_field_bounds_prove_a_range_within_a_derived_slice() {
    let guarded =
        include_str!("../../../fixtures/contracts/run/derived_subslice_field_bounds/main.omg");
    program::assert_silent_return(guarded);

    let unchecked = guarded.replace(" && s.len <= data.length - s.start", "");
    let (output, report) = program::invoke(&unchecked, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove subslice range"), "{report}");
}

#[test]
fn dynamic_byte_slice_writes_preserve_indexed_readback_and_reject_stale_or_wide_claims() {
    let valid = r#"
machine write_first_slice(destination: @mutable [u8], value: u8)
    requires destination.length > 0u64
    ensures destination[0u64] == value
    reaches none
{
    destination[0u64] = value;
}

machine write_first_fixed(destination: @mutable [u8; 4], value: u8)
    ensures destination[0u64] == value
    reaches none
{
    destination[0u64] = value;
}

machine write_runtime_slice(destination: @mutable [u8], slot: u64, value: u8)
    requires slot < destination.length
    ensures destination[slot] == value
    reaches none
{
    destination[slot] = value;
}

machine write_runtime_fixed(destination: @mutable [u8; 4], slot: u64, value: u8)
    requires slot < 4u64
    ensures destination[slot] == value
    reaches none
{
    destination[slot] = value;
}

machine preserve_disjoint_slice(
    destination: @mutable [u8],
    first_slot: u64,
    second_slot: u64,
    value: u8
)
    requires first_slot < destination.length
    requires second_slot < destination.length
    requires first_slot != second_slot
    ensures destination[first_slot] == value
    ensures destination[second_slot] == old(destination[second_slot])
    reaches none
{
    destination[first_slot] = value;
}

machine write_runtime_read_constant(destination: @mutable [u8], slot: u64, value: u8)
    requires destination.length >= 2u64
    requires slot == 0u64
    ensures destination[0u64] == value
    ensures destination[1u64] == old(destination[1u64])
    reaches none
{
    destination[slot] = value;
}

machine write_constant_read_runtime(destination: @mutable [u8], slot: u64, value: u8)
    requires destination.length >= 2u64
    requires slot == 0u64
    ensures destination[slot] == value
    reaches none
{
    destination[0u64] = value;
}

machine main() crashes? Trap {
    mutable bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    write_first_slice(@mutable bytes[..], 11u8);
    write_first_fixed(@mutable bytes, 12u8);
    write_runtime_slice(@mutable bytes[..], 1u64, 22u8);
    write_runtime_fixed(@mutable bytes, 2u64, 33u8);
    preserve_disjoint_slice(@mutable bytes[..], 3u64, 1u64, 44u8);
    write_runtime_read_constant(@mutable bytes[..], 0u64, 55u8);
    write_constant_read_runtime(@mutable bytes[..], 0u64, 66u8);
    transition bytes[0u64] == 66u8 && bytes[1u64] == 22u8 && bytes[2u64] == 33u8 && bytes[3u64] == 44u8 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(valid);

    let missing_bound = r#"
machine write_unbounded(destination: @mutable [u8], value: u8)
    ensures destination[0u64] == value
    reaches none
{
    destination[0u64] = value;
}
machine main() reaches none {}
"#;
    program::assert_check_refused(
        missing_bound,
        &["contract index is not proved within its collection extent"],
    );

    let overlapping_write = r#"
machine overwrite_may_alias(
    destination: @mutable [u8],
    first_slot: u64,
    second_slot: u64,
    first_value: u8,
    second_value: u8
)
    requires first_slot < destination.length
    requires second_slot < destination.length
    ensures destination[first_slot] == first_value
    reaches none
{
    destination[first_slot] = first_value;
    destination[second_slot] = second_value;
}
machine main() reaches none {}
"#;
    program::assert_check_refused(
        overlapping_write,
        &["cannot prove ensures contract for exit from overwrite_may_alias"],
    );

    let subslice_overwrite = r#"
machine overwrite_via_subslice(
    destination: @mutable [u8],
    slot: u64,
    first_value: u8,
    second_value: u8
)
    requires destination.length >= 4u64
    requires slot < 4u64
    ensures destination[slot] == first_value
    reaches none
{
    destination[slot] = first_value;
    let window: @mutable [u8] = @mutable destination[1u64..3u64];
    window[0u64] = second_value;
}
machine main() reaches none {}
"#;
    program::assert_check_refused(
        subslice_overwrite,
        &["cannot prove ensures contract for exit from overwrite_via_subslice"],
    );

    let changed_selector = r#"
data Selector {
    slot: u64;
}
machine changed_selector_refused(destination: @mutable [u8], selector: @mutable Selector, value: u8)
    requires destination.length >= 2u64
    requires selector.slot < 2u64
    ensures selector.slot < destination.length
    ensures destination[selector.slot] == value
    reaches none
{
    destination[selector.slot] = value;
    selector.slot = 1u64;
}
machine main() reaches none {}
"#;
    program::assert_check_refused(
        changed_selector,
        &["cannot prove ensures contract for exit from changed_selector_refused"],
    );

    let wide_store_not_single_byte = r#"
use {omega}/language/core/collections/byte_observation.omg as byte_obs;
machine wide_store(destination: @mutable [u8], word: u32)
    requires destination.length >= 4u64
    requires word <= 255u32
    ensures destination[0u64] == (word as u8)
    reaches none
{
    |byte_obs|::store_u32_le(destination, 0u64, word);
}
machine main() reaches none {}
"#;
    program::assert_check_refused(
        wide_store_not_single_byte,
        &["cannot prove ensures contract for exit from wide_store"],
    );
}
