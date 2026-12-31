// We check that guarded indexed slice and array reads satisfy callee requirements until a write invalidates the slice, and refuse out-of-bounds or non-NUL calls.

use super::program;

#[test]
fn two_byte_views_content_equality_contracts_work_and_reject_invalid_cases() {
    // Positive executable suite: literals, guarded calls, forwarding, symmetry,
    // transitivity, inequality, result postconditions, and `old(...)` across mutation.
    let positive = r#"public machine require_eq(left: @[u8], right: @[u8]) -> u8
    requires left == right
{
    transition left == right {
        true -> 1u8,
        false -> 0u8,
    }
}

public machine require_eq_bool(left: @[u8], right: @[u8]) -> bool8
    requires left == right
    ensures result == true
{
    left == right
}

public machine require_ne(left: @[u8], right: @[u8]) -> u8
    requires left != right
{
    2u8
}

public machine forward_symmetric(a: @[u8], b: @[u8]) -> u8
    requires a == b
{
    require_eq(b, a)
}

public machine forward_transitive(a: @[u8], b: @[u8], c: @[u8]) -> u8
    requires a == b
    requires b == c
{
    require_eq(a, c)
}

public machine forward_ne_symmetric(a: @[u8], b: @[u8]) -> u8
    requires a != b
{
    require_ne(b, a)
}

public machine forward_distinct_literals(a: @[u8], b: @[u8]) -> u8 {
    let out: u8 = match a == "abc" {
        true -> match b == "abd" {
            true -> require_ne(a, b),
            false -> 0u8,
        },
        false -> 0u8,
    };
    out
}

public machine guarded_dispatch(a: @[u8], b: @[u8]) -> u8 {
    transition a == b {
        true -> require_eq(a, b),
        false -> require_ne(a, b),
    }
}

public machine keep_old_after_mutation(buf: @mutable [u8], expected: @[u8])
    requires buf.length > 0u64
    requires buf == expected
    ensures old(buf) == expected
{
    buf[0u64] = 122u8;
}

machine main() crashes? Trap {
    let a: u8 = require_eq("abc", "abc");
    let b: bool8 = require_eq_bool("abc", "abc");
    let c: u8 = require_ne("abc", "abd");
    let d: u8 = forward_symmetric("xyz", "xyz");
    let e: u8 = forward_transitive("hi", "hi", "hi");
    let f: u8 = forward_ne_symmetric("ab", "abc");
    let f2: u8 = forward_distinct_literals("abc", "abd");
    let g: u8 = guarded_dispatch("same", "same");
    let h: u8 = guarded_dispatch("one", "two");
    mutable buf: [u8; 3] = [97u8, 98u8, 99u8];
    let ok_mut: u8 = match @buf[..] == "abc" {
        true -> {
            keep_old_after_mutation(@mutable buf[..], "abc");
            1u8
        },
        false -> 0u8,
    };
    match a == 1u8 && b && c == 2u8 && d == 1u8 && e == 1u8 && f == 2u8 && f2 == 2u8 && g == 1u8 && h == 2u8 && ok_mut == 1u8 {
        true -> {},
        false -> { crash Trap; },
    };
}
"#;
    program::assert_silent_return(positive);

    // Emitted Psi artifact round-trip and independent inspection.
    let project = program::project::stage("omega-byte-contents-psi", &[("main.omg", positive)]);
    let psi_path = project.path().join("out.psi");
    let psi_path_str = psi_path.to_str().unwrap();
    let (emit_out, emit_report) = program::observations::run(
        &project,
        &["build", "--emit-psi", psi_path_str],
        &["main.omg"],
    );
    assert!(emit_out.status.success(), "emit-psi failed:\n{emit_report}");
    let (inspect_out, inspect_report) = program::observations::run(
        &project,
        &["psi", "inspect", "--artifact", psi_path_str],
        &[],
    );
    assert!(
        inspect_out.status.success(),
        "psi inspect failed:\n{inspect_report}"
    );
    assert!(
        inspect_report.contains("psi program_fingerprint="),
        "expected valid inspected Psi report:\n{inspect_report}"
    );

    // Negative 1: same-length mismatch rejected.
    let same_len_mismatch = r#"machine first(left: @[u8], right: @[u8]) -> u8
    requires left == right
{ 0u8 }
machine main() {
    _ = first("abc", "abd");
}
"#;
    program::assert_check_refused(
        same_len_mismatch,
        &["cannot prove requires contract for call first"],
    );

    // Negative 2: different-length mismatch rejected.
    let diff_len_mismatch = same_len_mismatch.replace("\"abd\"", "\"ab\"");
    program::assert_check_refused(
        &diff_len_mismatch,
        &["cannot prove requires contract for call first"],
    );

    // Negative 3: inequality violated by equal literals rejected.
    let eq_violates_ne = r#"machine diff(left: @[u8], right: @[u8]) -> u8
    requires left != right
{ 0u8 }
machine main() {
    _ = diff("abc", "abc");
}
"#;
    program::assert_check_refused(
        eq_violates_ne,
        &["cannot prove requires contract for call diff"],
    );

    // Negative 4: unproved postcondition rejected.
    let unproved_post = r#"machine bad_post(left: @[u8], right: @[u8]) -> u8
    ensures left == right
{ 0u8 }
machine main() {
    _ = bad_post("abc", "abc");
}
"#;
    program::assert_check_refused(
        unproved_post,
        &["cannot prove ensures contract for exit from bad_post"],
    );

    // Negative 5: equal lengths alone never prove equal byte contents.
    let len_only = r#"machine first(left: @[u8], right: @[u8]) -> u8
    requires left == right
{ 0u8 }
machine caller(left: @[u8], right: @[u8]) -> u8
    requires left.length == right.length
{
    first(left, right)
}
machine main() {
    _ = caller("abc", "abd");
}
"#;
    program::assert_check_refused(len_only, &["cannot prove requires contract for call first"]);

    // Negative 6: mutating a mutable byte view retires an earlier equality guard.
    let stale_after_mutation = r#"machine first(left: @[u8], right: @[u8]) -> u8
    requires left == right
{ 0u8 }
machine bad_mut(buf: @mutable [u8], expected: @[u8]) -> u8
    requires buf.length > 0u64
{
    let out: u8 = match buf == expected {
        true -> {
            buf[0u64] = 0u8;
            first(buf, expected)
        },
        false -> 0u8,
    };
    out
}
machine main() {
    mutable buf: [u8; 3] = [97u8, 98u8, 99u8];
    _ = bad_mut(@mutable buf[..], "abc");
}
"#;
    program::assert_check_refused(
        stale_after_mutation,
        &["cannot prove requires contract for call first"],
    );

    // Negative 7: mutating a mutable byte view retires a current-version postcondition.
    let stale_post = r#"machine bad_mut_post(buf: @mutable [u8], expected: @[u8])
    requires buf.length > 0u64
    requires buf == expected
    ensures buf == expected
{
    buf[0u64] = 0u8;
}
machine main() {
    mutable buf: [u8; 3] = [97u8, 98u8, 99u8];
    match @buf[..] == "abc" {
        true -> { bad_mut_post(@mutable buf[..], "abc"); },
        false -> {},
    };
}
"#;
    program::assert_check_refused(
        stale_post,
        &["cannot prove ensures contract for exit from bad_mut_post"],
    );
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

#[test]
fn dynamic_byte_slice_call_postconditions_propagate_and_reject_unproved_or_subsliced_claims() {
    let valid = r#"
machine write_slot(buffer: @mutable [u8], slot: u64, value: u8)
    requires slot < buffer.length
    ensures buffer[slot] == value
    reaches none
{
    buffer[slot] = value;
}

machine forward_write_slot(buffer: @mutable [u8], slot: u64, value: u8)
    requires slot < buffer.length
    ensures buffer[slot] == value
    reaches none
{
    write_slot(buffer, slot, value);
}

machine write_then_forward(buffer: @mutable [u8], first: u64, second: u64, value: u8)
    requires first < buffer.length && second < buffer.length
    ensures buffer[second] == value
    reaches none
{
    buffer[first] = 0u8;
    write_slot(buffer, second, value);
}

machine main()
    crashes? Trap
    reaches none
{
    mutable bytes: [u8; 4] = [9u8, 8u8, 7u8, 6u8];
    forward_write_slot(@mutable bytes[..], 2u64, 42u8);
    let ok1: bool8 = bytes[2u64] == 42u8;
    write_then_forward(@mutable bytes[..], 0u64, 3u64, 77u8);
    let ok2: bool8 = bytes[0u64] == 0u8 && bytes[2u64] == 42u8 && bytes[3u64] == 77u8;
    transition ok1 && ok2 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(valid);

    let omitted_callee_contract = r#"
machine write_uncontracted(buffer: @mutable [u8], slot: u64, value: u8)
    requires slot < buffer.length
    reaches none
{
    buffer[slot] = value;
}

machine caller(buffer: @mutable [u8], slot: u64, value: u8)
    requires slot < buffer.length
    ensures buffer[slot] == value
    reaches none
{
    write_uncontracted(buffer, slot, value);
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        omitted_callee_contract,
        &["cannot prove ensures contract for exit from caller"],
    );

    let subslice_mismatch = r#"
machine write_first(buffer: @mutable [u8], value: u8)
    requires buffer.length > 0u64
    ensures buffer[0u64] == value
    reaches none
{
    buffer[0u64] = value;
}

machine bad_subslice_caller(buffer: @mutable [u8], value: u8)
    requires buffer.length >= 4u64
    ensures buffer[0u64] == value
    reaches none
{
    let sub: @mutable [u8] = @mutable buffer[1u64..3u64];
    write_first(sub, value);
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        subslice_mismatch,
        &["cannot prove ensures contract for exit from bad_subslice_caller"],
    );

    let wrong_slot = r#"
machine write_slot(buffer: @mutable [u8], slot: u64, value: u8)
    requires slot < buffer.length
    ensures buffer[slot] == value
    reaches none
{
    buffer[slot] = value;
}

machine bad_slot_caller(buffer: @mutable [u8], first: u64, second: u64, value: u8)
    requires first < buffer.length && second < buffer.length
    ensures buffer[second] == value
    reaches none
{
    write_slot(buffer, first, value);
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        wrong_slot,
        &["cannot prove ensures contract for exit from bad_slot_caller"],
    );
}

#[test]
fn dynamic_byte_slice_tail_recursive_loops_prove_indexed_postconditions_and_reject_invalid_cases() {
    let valid = r#"
machine clear_slice(
    destination: @mutable [u8],
    index: u64,
    target [erased]: u64
)
    requires index <= destination.length && target < destination.length
    requires index <= target || destination[target] == 0u8
    ensures destination[target] == 0u8
    terminates by destination.length - index
    reaches none
{
    transition {
        index < destination.length -> step(destination, index, target),
        _ -> {}
    }

    machine step(
        destination: @mutable [u8],
        index: u64,
        target [erased]: u64
    )
        requires index < destination.length && target < destination.length
        requires index <= target || destination[target] == 0u8
        ensures destination[target] == 0u8
        terminates by destination.length - index
    {
        destination[index] = 0u8;
        clear_slice(destination, index + 1u64, target)
    }
}

machine fill_slice(
    value: u8,
    destination: @mutable [u8],
    index: u64,
    target [erased]: u64
)
    requires index <= destination.length && target < destination.length
    requires index <= target || destination[target] == value
    ensures destination[target] == value
    terminates by destination.length - index
    reaches none
{
    transition {
        index < destination.length -> step(value, destination, index, target),
        _ -> {}
    }

    machine step(
        value: u8,
        destination: @mutable [u8],
        index: u64,
        target [erased]: u64
    )
        requires index < destination.length && target < destination.length
        requires index <= target || destination[target] == value
        ensures destination[target] == value
        terminates by destination.length - index
    {
        destination[index] = value;
        fill_slice(value, destination, index + 1u64, target)
    }
}

machine reject_and_clear(
    plaintext: @mutable [u8],
    target [erased]: u64
) -> bool8
    requires target < plaintext.length
    ensures result == false && plaintext[target] == 0u8
    reaches none
{
    clear_slice(plaintext, 0u64, target);
    false
}

machine main()
    crashes? Trap
    reaches none
{
    mutable bytes: [u8; 4] = [9u8, 8u8, 7u8, 6u8];
    fill_slice(42u8, @mutable bytes[..], 0u64, 2u64);
    let filled: bool8 = bytes[0u64] == 42u8 && bytes[3u64] == 42u8;
    let rejected: bool8 = reject_and_clear(@mutable bytes[..], 1u64);
    let cleared: bool8 = !rejected && bytes[0u64] == 0u8 && bytes[1u64] == 0u8 && bytes[3u64] == 0u8;
    transition filled && cleared {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(valid);

    let wrong_written_value = r#"
machine clear_bad_value(
    destination: @mutable [u8],
    index: u64,
    target [erased]: u64
)
    requires index <= destination.length && target < destination.length
    requires index <= target || destination[target] == 0u8
    ensures destination[target] == 0u8
    terminates by destination.length - index
    reaches none
{
    transition {
        index < destination.length -> step(destination, index, target),
        _ -> {}
    }

    machine step(
        destination: @mutable [u8],
        index: u64,
        target [erased]: u64
    )
        requires index < destination.length && target < destination.length
        requires index <= target || destination[target] == 0u8
        ensures destination[target] == 0u8
        terminates by destination.length - index
    {
        destination[index] = 1u8;
        clear_bad_value(destination, index + 1u64, target)
    }
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        wrong_written_value,
        &["cannot prove requires contract for call clear_bad_value from step"],
    );

    let stop_one_early = r#"
machine clear_short(
    destination: @mutable [u8],
    index: u64,
    target [erased]: u64
)
    requires destination.length > 0u64 && index <= destination.length && target < destination.length
    requires index <= target || destination[target] == 0u8
    ensures destination[target] == 0u8
    terminates by destination.length - index
    reaches none
{
    transition {
        index < destination.length - 1u64 -> step(destination, index, target),
        _ -> {}
    }

    machine step(
        destination: @mutable [u8],
        index: u64,
        target [erased]: u64
    )
        requires destination.length > 0u64 && index < destination.length - 1u64 && target < destination.length
        requires index <= target || destination[target] == 0u8
        ensures destination[target] == 0u8
        terminates by destination.length - index
    {
        destination[index] = 0u8;
        clear_short(destination, index + 1u64, target)
    }
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        stop_one_early,
        &["cannot prove ensures contract for exit from clear_short"],
    );

    let subslice_clobber = r#"
machine clear_subslice_clobber(
    destination: @mutable [u8],
    index: u64,
    target [erased]: u64
)
    requires destination.length >= 2u64 && index <= destination.length && target < destination.length
    requires index <= target || destination[target] == 0u8
    ensures destination[target] == 0u8
    terminates by destination.length - index
    reaches none
{
    transition {
        index < destination.length -> step(destination, index, target),
        _ -> {}
    }

    machine step(
        destination: @mutable [u8],
        index: u64,
        target [erased]: u64
    )
        requires destination.length >= 2u64 && index < destination.length && target < destination.length
        requires index <= target || destination[target] == 0u8
        ensures destination[target] == 0u8
        terminates by destination.length - index
    {
        destination[index] = 0u8;
        let sub: @mutable [u8] = @mutable destination[1u64..];
        sub[0u64] = 9u8;
        clear_subslice_clobber(destination, index + 1u64, target)
    }
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        subslice_clobber,
        &["cannot prove requires contract for call clear_subslice_clobber from step"],
    );

    let shrinking_slice_loop = r#"
machine shrink_bad(
    destination: @mutable [u8],
    target [erased]: u64
)
    requires destination.length > 0u64 && target < destination.length
    ensures destination[target] == 0u8
    terminates by destination.length
    reaches none
{
    destination[0u64] = 0u8;
    transition {
        destination.length > 1u64 -> shrink_bad(@mutable destination[1u64..], 0u64),
        _ -> {}
    }
}

machine main() reaches none {}
"#;
    program::assert_check_refused(
        shrinking_slice_loop,
        &["cannot prove ensures contract for exit from shrink_bad"],
    );
}

#[test]
fn forwarded_view_loop_structural_case_payload_binding_and_negative_twins() {
    // Mirrors `scalar_arrival_intervals.omg:396-399`: a tail-recursive loop forwards
    // an incoming shared slice parameter (`rows: @[Row]`) onto a `BlockParameter`,
    // guards `rows[previous].exit in Exit::StructuralCase`, and binds its payload
    // inside `match rows[previous].exit { Exit::StructuralCase { dispatch } -> ... }`.
    let positive = r#"
data Dispatch [copy] {
    first: u64;
    count: u64;
}

data Exit [copy] {
    case None;
    case StructuralCase(dispatch: Dispatch);
}

data Row [copy] {
    exit: Exit;
}

machine walk_rows(
    rows: @[Row],
    index: u64,
    remaining: u64,
    total: u64
) -> u64
    requires index < rows.length
    terminates by remaining
    reaches none
{
    transition remaining == 0u64 {
        true -> total,
        false -> step(rows, index, remaining, total)
    }

    machine step(
        rows: @[Row],
        index: u64,
        remaining: u64,
        total: u64
    ) -> u64
        requires index < rows.length && remaining > 0u64
        terminates by remaining
    {
        let previous: u64 = index;
        let next_total: u64 = match {
            rows[previous].exit in Exit::StructuralCase ->
                match rows[previous].exit {
                    Exit::StructuralCase { dispatch } -> {
                        let selected: Dispatch = dispatch;
                        total +| selected.first
                    },
                    _ -> total
                },
            _ -> total
        };
        walk_rows(rows, index, remaining - 1u64, next_total)
    }
}

public machine main()
    crashes? Trap
    reaches none
{
    let rows: [Row; 2] = [
        Row { exit: Exit::None },
        Row { exit: Exit::StructuralCase { dispatch: Dispatch { first: 7u64, count: 2u64 } } }
    ];
    let total: u64 = walk_rows(@rows[..], 1u64, 2u64, 0u64);
    transition total == 14u64 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: unguarded payload projection without a dominating StructuralCase match.
    let unguarded = r#"
data Dispatch [copy] {
    first: u64;
}

data Exit [copy] {
    case None;
    case StructuralCase(dispatch: Dispatch);
}

data Row [copy] {
    exit: Exit;
}

machine walk_unguarded(
    rows: @[Row],
    index: u64,
    remaining: u64,
    total: u64
) -> u64
    requires index < rows.length
    terminates by remaining
    reaches none
{
    transition remaining == 0u64 {
        true -> total,
        false -> step(rows, index, remaining, total)
    }

    machine step(
        rows: @[Row],
        index: u64,
        remaining: u64,
        total: u64
    ) -> u64
        requires index < rows.length && remaining > 0u64
        terminates by remaining
    {
        let Exit::StructuralCase { dispatch } = rows[index].exit;
        walk_unguarded(rows, index, remaining - 1u64, total +| dispatch.first)
    }
}

public machine main() reaches none {}
"#;
    program::assert_check_refused(
        unguarded,
        &["the active case is different or unknown at this binding"],
    );

    // Negative twin 2: matching `rows[index].exit` does not justify projecting `rows[other].exit`.
    let changed_selector = r#"
data Dispatch [copy] {
    first: u64;
}

data Exit [copy] {
    case None;
    case StructuralCase(dispatch: Dispatch);
}

data Row [copy] {
    exit: Exit;
}

machine walk_changed_selector(
    rows: @[Row],
    index: u64,
    other: u64,
    remaining: u64,
    total: u64
) -> u64
    requires index < rows.length && other < rows.length
    terminates by remaining
    reaches none
{
    transition remaining == 0u64 {
        true -> total,
        false -> step(rows, index, other, remaining, total)
    }

    machine step(
        rows: @[Row],
        index: u64,
        other: u64,
        remaining: u64,
        total: u64
    ) -> u64
        requires index < rows.length && other < rows.length && remaining > 0u64
        terminates by remaining
    {
        let next_total: u64 = match rows[index].exit {
            Exit::StructuralCase { dispatch as _ } -> {
                let Exit::StructuralCase { dispatch } = rows[other].exit;
                total +| dispatch.first
            },
            _ -> total
        };
        walk_changed_selector(rows, index, other, remaining - 1u64, next_total)
    }
}

public machine main() reaches none {}
"#;
    program::assert_check_refused(
        changed_selector,
        &["the active case is different or unknown at this binding"],
    );

    // Negative twin 3: a StructuralCase match in one iteration cannot justify an unguarded
    // payload projection after a back-edge rebinds the loop selector.
    let changed_across_loop = r#"
data Dispatch [copy] {
    first: u64;
}

data Exit [copy] {
    case None;
    case StructuralCase(dispatch: Dispatch);
}

data Row [copy] {
    exit: Exit;
}

machine walk_loop_rebound(
    rows: @[Row],
    index: u64,
    step: u64
) -> u64
    requires rows.length >= 2u64 && index < rows.length
    terminates by step
    reaches none
{
    transition {
        step == 0u64 -> 0u64,
        step == 1u64 -> use_without_match(rows, index),
        _ -> check_then_rebind(rows, index, step)
    }

    machine check_then_rebind(
        rows: @[Row],
        index: u64,
        step: u64
    ) -> u64
        requires rows.length >= 2u64 && index < rows.length && step >= 2u64
        terminates by step
    {
        transition rows[index].exit {
            Exit::StructuralCase { dispatch as _ } -> walk_loop_rebound(rows, 0u64, step - 1u64),
            Exit::None -> 0u64
        }
    }

    machine use_without_match(
        rows: @[Row],
        index: u64
    ) -> u64
        requires rows.length >= 2u64 && index < rows.length
    {
        let Exit::StructuralCase { dispatch } = rows[index].exit;
        dispatch.first
    }
}

public machine main() reaches none {}
"#;
    program::assert_check_refused(
        changed_across_loop,
        &[
            "cannot prove selected case for payload access: a path to this access does not establish the case",
        ],
    );
}
