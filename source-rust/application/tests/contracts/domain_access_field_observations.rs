//! The field selected by an Inaccessible observation has no permitted
//! operations. Its sibling still uses the ordinary mutable loan.

use super::program;

const SOURCE: &str = r#"use {omega}/language/core/layout.omg as layout;
use {omega}/language/core/access/access.omg as access;
use {omega}/language/core/reflect/reflect.omg as reflect;

data Pair { visible: u32; hidden: u32; }
domain Pair::Restricted access Limit;
Limit satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none crashes none terminates {
        let mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Pair::hidden), |layout|::FieldAccess::Inaccessible);
        plan
    }
}
machine select(pair: @mutable Pair in Restricted) -> u32 {
    pair.visible = 42u32;
    pair.visible
}
machine main() crashes Trap {
    let mutable pair: Pair in Restricted = Pair { visible: 1u32, hidden: 17u32 } as +Restricted;
    transition select(@mutable pair) == 42u32 { true -> done(), _ -> fail() }
    machine done() {}
    machine fail() { crash Trap; }
}
"#;

#[test]
fn an_inaccessible_field_allows_use_of_its_sibling() {
    program::assert_silent_return(SOURCE);
}

#[test]
fn a_loan_cannot_read_or_write_the_excluded_field() {
    for (original, changed) in [
        ("    pair.visible\n", "    pair.hidden\n"),
        ("pair.visible =", "pair.hidden ="),
    ] {
        let source = SOURCE.replace(original, changed);
        let line = source
            .lines()
            .position(|line| line.contains(changed.trim()))
            .unwrap()
            + 1;
        let (output, report) = program::invoke(&source, &["run"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("this field is inaccessible")
                && report.contains("select")
                && report.contains(&format!("main.omg:{line}:"))
                && !report.contains("defect of the checker"),
            "{report}"
        );
    }
}

#[test]
fn a_policy_follows_its_semantic_fields_through_reordered_storage() {
    let layout = r#"data Storage = |layout|::LayoutStorage<Pair, Reversed>;
Reversed satisfies |layout|::FixedLayout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none crashes none terminates {
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
machine make() -> Storage crashes Trap {
    let mutable value: Storage;
    value.visible = 1u32;
    value.hidden = 17u32;
    let bytes: @[u8; 8] = @value as @[u8; 8];
    transition bytes[0] == 17u8 && bytes[4] == 1u8 { true -> done(value), _ -> bad() }
    machine done(value: Storage) -> Storage { value }
    machine bad() -> Storage { crash Trap; }
}
machine select(pair: @mutable Storage"#;
    let source = SOURCE
        .replace("machine select(pair: @mutable Pair", layout)
        .replace(
            "let mutable pair: Pair in Restricted = Pair { visible: 1u32, hidden: 17u32 }",
            "let mutable pair: Storage in Restricted = make()",
        );
    program::assert_silent_return(&source);
    let denied = source.replace("    pair.visible\n", "    pair.hidden\n");
    let (output, report) = program::invoke(&denied, &["run"]);
    assert!(
        !output.status.success() && report.contains("this field is inaccessible"),
        "{report}"
    );
}

#[test]
fn a_positive_observation_reports_the_missing_backing_decision() {
    let source = SOURCE.replace(
        "|layout|::FieldAccess::Inaccessible",
        "|layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported }",
    );
    let (output, report) = program::invoke(&source, &["run"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("field observation requiring backing supply"),
        "{report}"
    );
}

#[test]
fn a_recast_array_lends_the_reordered_record_bytes_to_a_slice() {
    program::assert_silent_return(
        r#"use {omega}/language/core/layout.omg;
data Pair { first: u32; second: u32; }
data PairStorage = |layout|::LayoutStorage<Pair, Reversed>;
Reversed satisfies |layout|::FixedLayout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none crashes none terminates {
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
machine observe(pair: @PairStorage) -> bool {
    let fixed: @[u8; 8] = pair as @[u8; 8];
    let bytes: @[u8] = fixed[..];
    transition bytes.length == 8u64 { true -> values(bytes), _ -> (false) }
    machine values(bytes: @[u8]) -> bool requires bytes.length == 8u64 { bytes[0] == 17u8 && bytes[4] == 1u8 }
}
machine main() crashes Trap {
    let mutable pair: PairStorage;
    pair.first = 1u32;
    pair.second = 17u32;
    transition observe(@pair) { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() { crash Trap; }
}
"#,
    );
}

#[test]
fn shared_scalar_recasts_of_fields_and_borrowed_scalars_agree_natively_and_in_psi() {
    program::assert_silent_return(
        r#"data Cell [copy] { head: u8; other: u8; }
machine read_field(cell: @Cell) -> i8 {
    let seen: @i8 = @cell.other as @i8;
    $seen
}
machine view_field(cell: @Cell) -> @i8 {
    @cell.other as @i8
}
machine view_byte(byte: @u8) -> @i8 {
    byte as @i8
}
machine flag_byte(flag: @bool) -> u8 {
    let seen: @u8 = flag as @u8;
    $seen
}
machine main() crashes Trap {
    let cell: Cell = Cell { head: 1u8, other: 255u8 };
    let local_seen: @i8 = @cell.other as @i8;
    let from_field: @i8 = view_field(@cell);
    let byte: u8 = 254u8;
    let from_byte: @i8 = view_byte(@byte);
    let flag: bool = true;
    let word_bits: u32 = 1065353216u32;
    let as_float: @f32 = @word_bits as @f32;
    let one: f32 = $as_float;
    let back_bits: @u32 = @one as @u32;
    transition read_field(@cell) == -1i8
        && $local_seen == -1i8
        && $from_field == -1i8
        && $from_byte == -2i8
        && flag_byte(@flag) == 1u8
        && $back_bits == 1065353216u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() { crash Trap; }
}
"#,
    );
}

const PLACED_VIEW_SOURCE: &str = r#"use {omega}/language/core/layout.omg;
use {omega}/language/core/reflect/reflect.omg;
use {omega}/language/core/access/access.omg;

public data Frame {
    status: u32;
    transmit: u8;
    words: [u32; 4];
    secret: u32;
}

public data FrameStorage = |layout|::LayoutStorage<Frame, FrameLayout>;
public domain Frame::Placed
    access FrameAccess;

public FrameLayout satisfies |layout|::FixedLayout<Frame> {
    public machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none crashes none terminates {
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[3] = |layout|::FieldEntry { key: schema.fields[3].key, representation: |layout|::FieldPlan::At { offset: 24 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 4, size_fixed: 28, size_is_dynamic: false, align: 4 }
    }
}

public FrameAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none crashes none terminates {
        let mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Frame::status),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Frame::transmit),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::None, write: true, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Frame::words),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: true, exposure: |layout|::Exposure::Exported });
        plan
    }
}

machine update(view: @mutable FrameStorage in Frame::Placed, idx: u64) -> u64
requires idx < 4
{
    |layout|::write::<|layout|::Accessor<u8>, u8>(@mutable view.transmit, 9u8);
    view.transmit = 17u8;
    view.words[2] = 99u32;
    view.words[idx] = 123u32;
    let s1: u32 = |layout|::read::<|layout|::Accessor<u32>, u32>(@view.status);
    let s2: u32 = view.status;
    let w2: u32 = view.words[2];
    let wi: u32 = view.words[idx];
    (s1 as u64) + (s2 as u64) + (w2 as u64) + (wi as u64)
}

machine main() crashes Trap {
    let mutable frame: Frame = Frame { status: 41u32, transmit: 3u8, words: [10u32, 20u32, 30u32, 40u32], secret: 777u32 };
    let view: @mutable FrameStorage in Frame::Placed = |access|::view_mut::<Frame, FrameStorage in Frame::Placed>(@mutable frame);
    let sum: u64 = update(view, 1);
    transition sum == 304 && frame.transmit == 17u8 && frame.words[2] == 99u32 && frame.words[1] == 123u32 && frame.secret == 777u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() { crash Trap; }
}
"#;

#[test]
fn placed_access_view_reads_and_writes_agree_natively_and_in_psi() {
    program::assert_silent_return(PLACED_VIEW_SOURCE);
}

#[test]
fn placed_access_view_refuses_disallowed_operations() {
    let cases = [
        (
            "read write-only field",
            "    let s2: u32 = view.status;\n",
            "    let bad: u8 = view.transmit;\n    let s2: u32 = bad as u32;\n",
            "not readable under its access policy",
        ),
        (
            "write read-only field",
            "    view.transmit = 17u8;\n",
            "    view.status = 1u32;\n",
            "not writable under its access policy",
        ),
        (
            "read inaccessible field",
            "    let s2: u32 = view.status;\n",
            "    let s2: u32 = view.secret;\n",
            "is inaccessible under its access policy",
        ),
        (
            "copy accessor region by value",
            "    let w2: u32 = view.words[2];\n",
            "    let copy: [u32; 4] = view.words;\n    let w2: u32 = copy[2];\n",
            "cannot copy a placed access view or accessor region by value",
        ),
        (
            "write through shared placed view",
            "machine update(view: @mutable FrameStorage in Frame::Placed, idx: u64) -> u64",
            "machine update(view: @FrameStorage in Frame::Placed, idx: u64) -> u64",
            "requires a mutable",
        ),
    ];
    for (name, original, changed, expected) in cases {
        let source = PLACED_VIEW_SOURCE.replace(original, changed);
        assert_ne!(source, PLACED_VIEW_SOURCE, "case `{name}` did not match");
        let (output, report) = program::invoke(&source, &["run"]);
        assert!(
            !output.status.success(),
            "case `{name}` unexpectedly succeeded:\n{report}"
        );
        assert!(
            report.contains(expected) && !report.contains("defect of the checker"),
            "case `{name}` missing `{expected}`:\n{report}"
        );
    }
}
