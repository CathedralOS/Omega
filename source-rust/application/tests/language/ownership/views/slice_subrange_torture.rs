// Deterministic slice, subrange, chained re-slicing, and zero-length boundary
// torture suite. Every positive case verifies Native == Psi agreement and
// passes `--every-validator`; every negative twin must fail closed with zero
// exit-0 escapes and zero ICEs.

#[path = "../../../support/project.rs"]
mod project;

use std::process::{Command, Stdio};

const BUILD: &str = r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "slice_subrange_torture" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

fn assert_no_ice(case: &str, status: std::process::ExitStatus, output: &str) {
    assert!(
        status.code().is_some(),
        "{case}: compiler terminated by signal ({status:?}):\n{output}"
    );
    for marker in [
        "panicked at",
        "internal compiler error",
        "RUST_BACKTRACE",
        "SIGSEGV",
        "SIGABRT",
    ] {
        assert!(
            !output.contains(marker),
            "{case}: compiler hit ICE marker `{marker}`:\n{output}"
        );
    }
}

fn assert_positive_native_equals_psi_with_validators(case: &str, main_source: &str) {
    let host = target::TargetProfile::host_if_supported()
        .expect("torture suite runs on a supported host target");
    let scratch = project::stage(case, &[("build.omg", BUILD), ("main.omg", main_source)]);

    // 1. Interpret on Psi and capture observations.
    let psi = project::omega(
        scratch.path(),
        &[
            "run",
            "--target",
            host.target_name(),
            "--outputs",
            "observed",
            "build.omg",
        ],
    );
    let psi_log = format!(
        "{}{}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr)
    );
    assert_no_ice(case, psi.status, &psi_log);
    assert!(psi.status.success(), "{case}: Psi run failed:\n{psi_log}");
    let observed = scratch.path().join("observed");
    let psi_stdout = std::fs::read(observed.join("stdout")).unwrap();
    let psi_stderr = std::fs::read(observed.join("stderr")).unwrap();
    let termination = std::fs::read_to_string(observed.join("termination.tsv")).unwrap();
    assert_eq!(
        termination, "psi\treturn\n",
        "{case}: unexpected Psi termination:\n{psi_log}"
    );

    // 2. Build native with `--every-validator` enabled.
    let mut build_cmd = Command::new(env!("CARGO_BIN_EXE_omega"));
    build_cmd
        .args([
            "build",
            "--every-validator",
            "--target",
            host.target_name(),
            "build.omg",
        ])
        .current_dir(scratch.path())
        .stdin(Stdio::null());
    let built = project::build_and_run_command(&mut build_cmd);
    let build_log = format!(
        "{}{}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    assert_no_ice(case, built.compiler.status, &build_log);
    assert!(
        built.compiler.status.success(),
        "{case}: native build with --every-validator failed:\n{build_log}\nreport:\n{}",
        built.report
    );
    assert!(
        built.report.contains("stage validator ") && !built.report.contains(": failed"),
        "{case}: expected passing stage validators in report:\n{}",
        built.report
    );

    // 3. Assert Native == Psi execution agreement.
    let native = built.execution.expect("built executable ran");
    assert!(
        native.status.success(),
        "{case}: native execution failed ({:?}):\nstdout: {}\nstderr: {}",
        native.status,
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(
        native.status.code(),
        psi.status.code(),
        "{case}: native/Psi exit code mismatch"
    );
    assert_eq!(
        native.stdout, psi_stdout,
        "{case}: native/Psi stdout mismatch"
    );
    assert_eq!(
        native.stderr, psi_stderr,
        "{case}: native/Psi stderr mismatch"
    );
}

fn assert_negative_fails_closed_no_ice(case: &str, main_source: &str) {
    let host = target::TargetProfile::host_if_supported()
        .expect("torture suite runs on a supported host target");
    let scratch = project::stage(case, &[("build.omg", BUILD), ("main.omg", main_source)]);

    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--every-validator",
            "--target",
            host.target_name(),
            "build.omg",
        ],
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_no_ice(case, output.status, &combined);
    assert!(
        !output.status.success(),
        "{case}: negative twin MUST fail closed (escaped with exit 0!):\n{combined}"
    );
}

#[test]
fn positive_empty_slices_and_zero_length_boundaries() {
    let source = r#"
machine empty_len(view: @[u64]) -> u64 {
    view.length
}

machine empty_mut_reslice(view: @mutable [u64]) -> u64 {
    let inner: @mutable [u64] = @mutable view[0..0];
    inner.length
}

machine dynamic_empty_window(items: @[u64], idx: u64) -> u64
requires idx <= items.length
{
    let empty: @[u64] = items[idx..idx];
    let again: @[u64] = empty[0..0];
    empty.length + again.length
}

machine dynamic_empty_byte_window(bytes: @[u8], idx: u64) -> u64
requires idx <= bytes.length
{
    let empty: @[u8] = bytes[idx..idx];
    let again: @[u8] = empty[0..0];
    empty.length + again.length
}

machine dynamic_empty_mut_window(items: @mutable [u64], idx: u64) -> u64
requires idx <= items.length
{
    let empty: @mutable [u64] = @mutable items[idx..idx];
    empty_mut_reslice(empty)
}

public machine main() crashes? Trap {
    mutable data: [u64; 6] = [10, 20, 30, 40, 50, 60];
    let shared: @[u64] = @data[..];
    let e0: @[u64] = shared[0..0];
    let e_end: @[u64] = shared[6..6];
    let e_mid: @[u64] = shared[3..3];
    let one: @[u64] = shared[2..3];
    let one_e0: @[u64] = one[0..0];
    let one_e1: @[u64] = one[1..1];

    let shared_ok: bool8 = empty_len(e0) == 0
        && empty_len(e_end) == 0
        && empty_len(e_mid) == 0
        && empty_len(one_e0) == 0
        && empty_len(one_e1) == 0
        && dynamic_empty_window(shared, 0) == 0
        && dynamic_empty_window(shared, 3) == 0
        && dynamic_empty_window(shared, 6) == 0;

    let m0: u64 = empty_mut_reslice(@mutable data[0..0]);
    let m_end: u64 = empty_mut_reslice(@mutable data[6..6]);
    let md0: u64 = dynamic_empty_mut_window(@mutable data[..], 0);
    let md3: u64 = dynamic_empty_mut_window(@mutable data[..], 3);
    let md6: u64 = dynamic_empty_mut_window(@mutable data[..], 6);

    let raw_bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let bytes_ok: bool8 = dynamic_empty_byte_window(@raw_bytes[..], 0) == 0
        && dynamic_empty_byte_window(@raw_bytes[..], 2) == 0
        && dynamic_empty_byte_window(@raw_bytes[..], 4) == 0;

    let untouched: bool8 = bytes_ok && data[0] == 10 && data[1] == 20 && data[2] == 30
        && data[3] == 40 && data[4] == 50 && data[5] == 60;

    transition shared_ok && m0 == 0 && m_end == 0 && md0 == 0 && md3 == 0 && md6 == 0 && untouched {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_equals_psi_with_validators("slice-torture-empty", source);
}

#[test]
fn positive_single_element_slices_and_mutations() {
    let source = r#"
machine read_singleton(s: @[u64]) -> u64
requires s.length == 1
{
    let again: @[u64] = s[0..1];
    let empty_head: @[u64] = again[0..0];
    let empty_tail: @[u64] = again[1..1];
    again[0] +% empty_head.length +% empty_tail.length
}

machine mutate_singleton(s: @mutable [u64], idx: u64, value: u64)
requires idx < s.length
{
    let one: @mutable [u64] = @mutable s[idx..idx + 1];
    let again: @mutable [u64] = @mutable one[0..1];
    again[0] = value;
}

public machine main() crashes? Trap {
    mutable single_arr: [u64; 1] = [77];
    let s1: @[u64] = @single_arr[..];
    let v1: u64 = read_singleton(s1);
    mutate_singleton(@mutable single_arr[..], 0, 88);

    mutable arr: [u64; 5] = [11, 22, 33, 44, 55];
    let first: u64 = read_singleton(@arr[0..1]);
    let middle: u64 = read_singleton(@arr[2..3]);
    let last: u64 = read_singleton(@arr[4..5]);

    mutate_singleton(@mutable arr[..], 0, 111);
    mutate_singleton(@mutable arr[..], 2, 333);
    mutate_singleton(@mutable arr[..], 4, 555);

    let ok: bool8 = v1 == 77
        && single_arr[0] == 88
        && first == 11
        && middle == 33
        && last == 55
        && arr[0] == 111
        && arr[1] == 22
        && arr[2] == 333
        && arr[3] == 44
        && arr[4] == 555;

    transition ok {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_equals_psi_with_validators("slice-torture-singleton", source);
}

#[test]
fn positive_five_deep_chained_subslices_shared_and_mutable() {
    let source = r#"
machine dynamic_five_deep(
    s: @[u64],
    a: u64, b: u64,
    c: u64, d: u64,
    e: u64, f: u64
) -> u64
requires s.length == 20,
         a <= b, b <= s.length,
         c <= d, d <= b - a,
         e <= f, f <= d - c,
         f - e >= 4
{
    let s1: @[u64] = s[a..b];
    let s2: @[u64] = s1[c..d];
    let s3: @[u64] = s2[e..f];
    let s4: @[u64] = s3[1..4];
    let s5: @[u64] = s4[1..3];
    s5[0] +% s5[1]
}

machine mutate_five_deep(s: @mutable [u64])
requires s.length == 20
{
    let m1: @mutable [u64] = @mutable s[1..19];
    let m2: @mutable [u64] = @mutable m1[2..16];
    let m3: @mutable [u64] = @mutable m2[1..12];
    let m4: @mutable [u64] = @mutable m3[3..9];
    let m5: @mutable [u64] = @mutable m4[1..5];
    m5[0] = 900;
    m5[3] = 903;
}

public machine main() crashes? Trap {
    mutable arr: [u64; 20] = [
        100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
        110, 111, 112, 113, 114, 115, 116, 117, 118, 119
    ];
    let s: @[u64] = @arr[..];

    // Inline 5-deep chained subslice: offsets 1 + 2 + 1 + 3 + 1 = 8, len = 4 -> [108, 109, 110, 111]
    let chained: @[u64] = s[1..19][2..16][1..12][3..9][1..5];
    let inline_ok: bool8 = chained.length == 4
        && chained[0] == 108
        && chained[1] == 109
        && chained[2] == 110
        && chained[3] == 111;

    // 5-deep chain collapsing to zero length
    let collapsed: @[u64] = s[1..10][1..8][1..6][1..4][2..2];
    let collapsed_ok: bool8 = collapsed.length == 0;

    // Dynamic 5-deep chain: offsets 2 + 1 + 1 + 1 + 1 = 6 -> [106, 107], sum = 213
    let dyn_sum: u64 = dynamic_five_deep(s, 2, 18, 1, 14, 1, 10);

    // Mutable 5-deep chain: writes indices 8 and 11
    mutate_five_deep(@mutable arr[..]);
    let mut_ok: bool8 = arr[7] == 107
        && arr[8] == 900
        && arr[9] == 109
        && arr[10] == 110
        && arr[11] == 903
        && arr[12] == 112;

    transition inline_ok && collapsed_ok && dyn_sum == 213 && mut_ok {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_equals_psi_with_validators("slice-torture-five-deep", source);
}

#[test]
fn positive_disjoint_mutable_split_subranges() {
    let source = r#"
machine bump_both(left: @mutable [u64], right: @mutable [u64]) {
    transition left.length > 0 {
        true -> bump_left(left, right),
        false -> check_right(right)
    }
    machine bump_left(left: @mutable [u64], right: @mutable [u64])
    requires left.length > 0
    {
        left[0] = left[0] +% 1;
        check_right(right);
    }
    machine check_right(right: @mutable [u64]) {
        transition right.length > 0 {
            true -> bump_right(right),
            false -> done()
        }
        machine bump_right(right: @mutable [u64])
        requires right.length > 0
        {
            right[0] = right[0] +% 10;
        }
        machine done() {}
    }
}

machine dynamic_split(items: @mutable [u64], mid: u64)
requires items.length == 8, mid <= items.length
{
    let len: u64 = items.length;
    let left: @mutable [u64] = @mutable items[0..mid];
    let right: @mutable [u64] = @mutable items[mid..len];
    bump_both(left, right);
}

machine dynamic_split_open_end(items: @mutable [u64], mid: u64)
requires items.length == 8, mid <= items.length
{
    let left: @mutable [u64] = @mutable items[0..mid];
    let right: @mutable [u64] = @mutable items[mid..];
    bump_both(left, right);
}

machine three_way_split(items: @mutable [u64])
requires items.length == 8
{
    let a: @mutable [u64] = @mutable items[0..2];
    let b: @mutable [u64] = @mutable items[2..5];
    let c: @mutable [u64] = @mutable items[5..8];
    a[1] = a[1] +% 100;
    b[0] = b[0] +% 200;
    c[2] = c[2] +% 300;
    a[0] = a[0] +% 100;
    b[2] = b[2] +% 200;
    c[0] = c[0] +% 300;
}

machine nested_split(items: @mutable [u64])
requires items.length == 8
{
    let inner: @mutable [u64] = @mutable items[1..7];
    let left: @mutable [u64] = @mutable inner[0..3];
    let right: @mutable [u64] = @mutable inner[3..6];
    left[2] = left[2] +% 5;
    right[0] = right[0] +% 7;
}

public machine main() crashes? Trap {
    mutable arr: [u64; 8] = [0, 0, 0, 0, 0, 0, 0, 0];

    // mid = 0: left empty, right[0] = arr[0] += 10
    dynamic_split(@mutable arr[..], 0);
    // mid = 3: left[0] = arr[0] += 1, right[0] = arr[3] += 10
    dynamic_split(@mutable arr[..], 3);
    // mid = 8: left[0] = arr[0] += 1, right empty
    dynamic_split(@mutable arr[..], 8);
    // Open-ended mid = 4: left[0] = arr[0] += 1, right[0] = arr[4] += 10
    dynamic_split_open_end(@mutable arr[..], 4);
    // After dynamic_split + open_end: arr = [13, 0, 0, 10, 10, 0, 0, 0]

    // 3-way split: a=[0..2] (+100 to 0,1), b=[2..5] (+200 to 2,4), c=[5..8] (+300 to 5,7)
    three_way_split(@mutable arr[..]);
    // After 3-way: arr = [112, 100, 200, 10, 200, 300, 0, 300]

    // Nested split on [1..7]: left=[1..4] left[2]=arr[3]+=5, right=[4..7] right[0]=arr[4]+=7
    nested_split(@mutable arr[..]);
    // After nested: arr = [112, 100, 200, 15, 207, 300, 0, 300]

    let ok: bool8 = arr[0] == 113
        && arr[1] == 100
        && arr[2] == 200
        && arr[3] == 15
        && arr[4] == 217
        && arr[5] == 300
        && arr[6] == 0
        && arr[7] == 300;

    transition ok {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_equals_psi_with_validators("slice-torture-disjoint-split", source);
}

#[test]
fn positive_fixed_array_slicing_all_element_types() {
    let source = r#"
data Record {
    tag: u8;
    code: u32;
    weight: f64;
}

machine test_u8() -> bool8 {
    mutable a: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    let s: @mutable [u8] = @mutable a[..];
    let left: @mutable [u8] = @mutable s[0..3];
    let right: @mutable [u8] = @mutable s[3..6];
    left[1] = 22u8;
    right[2] = 66u8;
    let chained: @[u8] = (@a[..])[1..6][1..4];
    let empty: @[u8] = (@a[..])[6..6];
    empty.length == 0 && chained.length == 3 && chained[0] == 3u8 && a[1] == 22u8 && a[5] == 66u8
}

machine test_u16() -> bool8 {
    mutable a: [u16; 6] = [10u16, 20u16, 30u16, 40u16, 50u16, 60u16];
    let s: @mutable [u16] = @mutable a[..];
    let left: @mutable [u16] = @mutable s[0..2];
    let right: @mutable [u16] = @mutable s[2..6];
    left[0] = 101u16;
    right[3] = 606u16;
    let chained: @[u16] = (@a[..])[1..5][1..3];
    let empty: @[u16] = (@a[..])[0..0];
    empty.length == 0 && chained.length == 2 && chained[1] == 40u16 && a[0] == 101u16 && a[5] == 606u16
}

machine test_u32() -> bool8 {
    mutable a: [u32; 6] = [100u32, 200u32, 300u32, 400u32, 500u32, 600u32];
    let s: @mutable [u32] = @mutable a[..];
    let left: @mutable [u32] = @mutable s[0..4];
    let right: @mutable [u32] = @mutable s[4..6];
    left[3] = 444u32;
    right[0] = 555u32;
    let chained: @[u32] = (@a[..])[1..6][2..4];
    chained.length == 2 && chained[0] == 444u32 && chained[1] == 555u32
}

machine test_u64() -> bool8 {
    mutable a: [u64; 6] = [1000u64, 2000u64, 3000u64, 4000u64, 5000u64, 6000u64];
    let s: @mutable [u64] = @mutable a[..];
    let left: @mutable [u64] = @mutable s[0..3];
    let right: @mutable [u64] = @mutable s[3..6];
    left[2] = 3333u64;
    right[1] = 5555u64;
    let chained: @[u64] = (@a[..])[1..6][1..4];
    chained.length == 3 && chained[0] == 3333u64 && chained[2] == 5555u64
}

machine test_f32() -> bool8 {
    mutable a: [f32; 6] = [1.25f32, 2.5f32, 3.75f32, 4.0f32, 5.25f32, 6.5f32];
    let s: @mutable [f32] = @mutable a[..];
    let left: @mutable [f32] = @mutable s[0..3];
    let right: @mutable [f32] = @mutable s[3..6];
    left[1] = 9.5f32;
    right[2] = 12.25f32;
    let chained: @[f32] = (@a[..])[1..6][0..5][0..5];
    chained.length == 5 && chained[0] == 9.5f32 && chained[4] == 12.25f32
}

machine test_f64() -> bool8 {
    mutable a: [f64; 6] = [1.5f64, 2.25f64, 3.125f64, 4.5f64, 5.75f64, 6.0f64];
    let s: @mutable [f64] = @mutable a[..];
    let left: @mutable [f64] = @mutable s[0..2];
    let right: @mutable [f64] = @mutable s[2..6];
    left[1] = 22.5f64;
    right[3] = 66.25f64;
    let chained: @[f64] = (@a[..])[1..6][0..5];
    chained.length == 5 && chained[0] == 22.5f64 && chained[4] == 66.25f64
}

machine test_struct() -> bool8 {
    mutable a: [Record; 6] = [
        Record { tag: 1u8, code: 10u32, weight: 1.5f64 },
        Record { tag: 2u8, code: 20u32, weight: 2.5f64 },
        Record { tag: 3u8, code: 30u32, weight: 3.5f64 },
        Record { tag: 4u8, code: 40u32, weight: 4.5f64 },
        Record { tag: 5u8, code: 50u32, weight: 5.5f64 },
        Record { tag: 6u8, code: 60u32, weight: 6.5f64 }
    ];
    let s: @mutable [Record] = @mutable a[..];
    let left: @mutable [Record] = @mutable s[0..3];
    let right: @mutable [Record] = @mutable s[3..6];
    left[2] = Record { tag: 33u8, code: 330u32, weight: 33.5f64 };
    right[1] = Record { tag: 55u8, code: 550u32, weight: 55.5f64 };
    let chained: @[Record] = (@a[..])[1..6][1..4];
    let empty: @[Record] = (@a[..])[3..3];
    empty.length == 0
        && chained.length == 3
        && chained[0].tag == 33u8
        && chained[0].code == 330u32
        && chained[0].weight == 33.5f64
        && chained[2].tag == 55u8
        && chained[2].code == 550u32
        && chained[2].weight == 55.5f64
}

public machine main() crashes? Trap {
    let ok: bool8 = test_u8()
        && test_u16()
        && test_u32()
        && test_u64()
        && test_f32()
        && test_f64()
        && test_struct();
    transition ok {
        true -> pass(),
        false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    assert_positive_native_equals_psi_with_validators("slice-torture-all-types", source);
}

#[test]
fn negative_index_at_len_fails_closed() {
    let const_source = r#"
public machine main() -> u64 {
    let arr: [u64; 4] = [1, 2, 3, 4];
    let s: @[u64] = @arr[..];
    s[4]
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-const-index-at-len", const_source);

    let dynamic_source = r#"
machine read_at_len(s: @[u64]) -> u64 {
    s[s.length]
}

public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    _ = read_at_len(@arr[..]);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-dyn-index-at-len", dynamic_source);
}

#[test]
fn negative_subslice_start_gt_end_fails_closed() {
    let const_source = r#"
public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    let s: @[u64] = @arr[..];
    let bad: @[u64] = s[3..2];
    _ = bad.length;
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-const-start-gt-end", const_source);

    let dynamic_source = r#"
machine bad_window(s: @[u64], start: u64, end: u64) -> u64
requires start <= s.length, end <= s.length
{
    let sub: @[u64] = s[start..end];
    sub.length
}

public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    _ = bad_window(@arr[..], 3, 1);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-dyn-start-gt-end", dynamic_source);
}

#[test]
fn negative_subslice_end_gt_len_fails_closed() {
    let const_source = r#"
public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    let s: @[u64] = @arr[..];
    let bad: @[u64] = s[0..5];
    _ = bad.length;
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-const-end-gt-len", const_source);

    let dynamic_source = r#"
machine bad_end(s: @[u64], end: u64) -> u64
requires s.length == 4
{
    let sub: @[u64] = s[0..end];
    sub.length
}

public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    _ = bad_end(@arr[..], 5);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-dyn-end-gt-len", dynamic_source);
}

#[test]
fn negative_chained_subslice_oob_and_empty_index_fail_closed() {
    let chained_oob = r#"
public machine main() {
    let arr: [u64; 6] = [1, 2, 3, 4, 5, 6];
    let s: @[u64] = @arr[..];
    let bad: @[u64] = s[1..5][2..5];
    _ = bad.length;
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-chained-oob", chained_oob);

    let empty_index = r#"
public machine main() {
    let arr: [u64; 4] = [1, 2, 3, 4];
    let s: @[u64] = @arr[..];
    let empty: @[u64] = s[2..2];
    _ = empty[0];
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-empty-index", empty_index);
}

#[test]
fn negative_overlapping_mutable_subranges_fail_closed() {
    let const_overlap = r#"
machine touch(a: @mutable [u64], b: @mutable [u64])
requires a.length > 0, b.length > 0
{
    a[0] = 1;
    b[0] = 2;
}

public machine main() {
    mutable arr: [u64; 6] = [1, 2, 3, 4, 5, 6];
    let s: @mutable [u64] = @mutable arr[..];
    let left: @mutable [u64] = @mutable s[0..4];
    let right: @mutable [u64] = @mutable s[3..6];
    touch(left, right);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-const-overlap-mut", const_overlap);

    let dynamic_overlap = r#"
machine touch(a: @mutable [u64], b: @mutable [u64])
requires a.length > 0, b.length > 0
{
    a[0] = 1;
    b[0] = 2;
}

machine bad_split(s: @mutable [u64], mid: u64)
requires s.length == 6, mid < 5
{
    let left: @mutable [u64] = @mutable s[0..mid + 1];
    let right: @mutable [u64] = @mutable s[mid..s.length];
    touch(left, right);
}

public machine main() {
    mutable arr: [u64; 6] = [1, 2, 3, 4, 5, 6];
    bad_split(@mutable arr[..], 2);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-dyn-overlap-mut", dynamic_overlap);
}

#[test]
fn negative_mutate_while_borrowed_fails_closed() {
    // Mutating backing array while a shared subslice borrow is live.
    let mutate_backing = r#"
machine read_first(s: @[u64]) -> u64
requires s.length > 0
{
    s[0]
}

public machine main() {
    mutable arr: [u64; 4] = [1, 2, 3, 4];
    let sub: @[u64] = @arr[0..2];
    arr[0] = 99;
    _ = read_first(sub);
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-mutate-backing-while-borrowed", mutate_backing);

    // Mutating the split index between creating two mutable subranges so they overlap.
    let mutate_split_index = r#"
machine touch(a: @mutable [u64], b: @mutable [u64])
requires a.length > 0, b.length > 0
{
    a[0] = 1;
    b[0] = 2;
}

public machine main() {
    mutable arr: [u64; 6] = [1, 2, 3, 4, 5, 6];
    let s: @mutable [u64] = @mutable arr[..];
    mutable mid: u64 = 3;
    let left: @mutable [u64] = @mutable s[0..mid];
    mid = 1;
    let right: @mutable [u64] = @mutable s[mid..6];
    touch(left, right);
}
"#;
    assert_negative_fails_closed_no_ice(
        "slice-neg-mutate-split-index-while-borrowed",
        mutate_split_index,
    );
}

#[test]
fn negative_mutable_subslice_of_shared_byte_slice_fails_closed() {
    let source = r#"
public machine main() {
    mutable bytes: [u8; 6] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8];
    let shared: @[u8] = @bytes[..];
    let bad: @mutable [u8] = @mutable shared[0..3];
    bad[0] = 9u8;
}
"#;
    assert_negative_fails_closed_no_ice("slice-neg-mut-subslice-of-shared-u8", source);
}
