// Verifies `AccessPolicy` field observations (`Inaccessible`, `External`, `Stable`),
// placed access views, reordered `LayoutStorage`, and resident access lifecycles.

use super::program;

const SOURCE: &str = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;

data Pair { visible: u32; hidden: u32; }
domain Pair::Restricted access Limit;
Limit satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Pair::hidden), |layout|::FieldAccess::Inaccessible);
        plan
    }
}
machine select(pair: @mutable Pair in Restricted) -> u32 {
    pair.visible = 42u32;
    pair.visible
}
machine main() crashes? Trap {
    mutable pair: Pair in Restricted = Pair { visible: 1u32, hidden: 17u32 } as +Restricted;
    transition select(@mutable pair) == 42u32 { true -> done(), _ -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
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
Reversed satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
machine make() -> Storage crashes? Trap {
    mutable value: Storage;
    value.visible = 1u32;
    value.hidden = 17u32;
    let bytes: @[u8; 8] = @value as @[u8; 8];
    transition bytes[0] == 17u8 && bytes[4] == 1u8 { true -> done(value), _ -> bad() }
    machine done(value: Storage) -> Storage { value }
    machine bad() -> Storage crashes Trap { crash Trap; }
}
machine select(pair: @mutable Storage"#;
    let source = SOURCE
        .replace("machine select(pair: @mutable Pair", layout)
        .replace(
            "mutable pair: Pair in Restricted = Pair { visible: 1u32, hidden: 17u32 }",
            "mutable pair: Storage in Restricted = make()",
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
        r#"use {omega}/language/core/memory/layout.omg;
data Pair { first: u32; second: u32; }
data PairStorage = |layout|::LayoutStorage<Pair, Reversed>;
Reversed satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 8, size_is_dynamic: false, align: 4 }
    }
}
machine observe(pair: @PairStorage) -> bool8 {
    let fixed: @[u8; 8] = pair as @[u8; 8];
    let bytes: @[u8] = fixed[..];
    transition bytes.length == 8u64 { true -> values(bytes), _ -> (false) }
    machine values(bytes: @[u8]) -> bool8 requires bytes.length == 8u64 { bytes[0] == 17u8 && bytes[4] == 1u8 }
}
machine main() crashes? Trap {
    mutable pair: PairStorage;
    pair.first = 1u32;
    pair.second = 17u32;
    transition observe(@pair) { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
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
machine flag_byte(flag: @bool8) -> u8 {
    let seen: @u8 = flag as @u8;
    $seen
}
machine main() crashes? Trap {
    let cell: Cell = Cell { head: 1u8, other: 255u8 };
    let local_seen: @i8 = @cell.other as @i8;
    let from_field: @i8 = view_field(@cell);
    let byte: u8 = 254u8;
    let from_byte: @i8 = view_byte(@byte);
    let flag: bool8 = true;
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
    machine wrong() crashes Trap { crash Trap; }
}
"#,
    );
}

const PLACED_VIEW_SOURCE: &str = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/memory/access.omg;

public data Frame {
    status: u32;
    transmit: u8;
    words: [u32; 4];
    secret: u32;
}

public data FrameStorage = |layout|::LayoutStorage<Frame, FrameLayout>;
public domain Frame::Placed
    access FrameAccess;

public FrameLayout satisfies |layout|::Layout<Frame> {
    public machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 4 } };
        entries[2] = |layout|::FieldEntry { key: schema.fields[2].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[3] = |layout|::FieldEntry { key: schema.fields[3].key, representation: |layout|::FieldPlan::At { offset: 24 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 4, size_fixed: 28, size_is_dynamic: false, align: 4 }
    }
}

public FrameAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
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

machine main() crashes? Trap {
    mutable frame: Frame = Frame { status: 41u32, transmit: 3u8, words: [10u32, 20u32, 30u32, 40u32], secret: 777u32 };
    let view: @mutable FrameStorage in Frame::Placed = |access|::view_mut::<Frame, FrameStorage in Frame::Placed>(@mutable frame);
    let sum: u64 = update(view, 1);
    transition sum == 304 && frame.transmit == 17u8 && frame.words[2] == 99u32 && frame.words[1] == 123u32 && frame.secret == 777u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;

#[test]
fn assigned_entries_restrict_only_the_selected_field() {
    let source = SOURCE.replace(
        "|access|::observe(@mutable plan, |reflect|::field(Pair::hidden), |layout|::FieldAccess::Inaccessible);",
        r#"plan.fields[1] = |layout|::AccessFieldEntry {
            field: |reflect|::field(Pair::visible),
            access: |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported }
        };
        plan.fields[0] = |layout|::AccessFieldEntry {
            field: |reflect|::field(Pair::hidden),
            access: |layout|::FieldAccess::Stable { read: false, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported }
        };
        plan.field_count = 2;"#,
    );
    program::assert_silent_return(&source);
    let denied = source.replace("    pair.visible\n", "    pair.hidden\n");
    let (output, report) = program::invoke(&denied, &["run"]);
    assert!(
        !output.status.success() && report.contains("this field observation does not permit reads"),
        "{report}"
    );
}

#[test]
fn placed_view_uses_returned_entries_and_appended_observations() {
    let source = PLACED_VIEW_SOURCE.replace(
        "public FrameAccess satisfies",
        r#"machine readable<'text>(field: |reflect|::FieldInfo<'text>) -> |layout|::AccessFieldEntry<'text> reaches none {
    |layout|::AccessFieldEntry {
        field: field,
        access: |layout|::FieldAccess::Stable { read: true, take: false, write: false, swap: false, exposure: |layout|::Exposure::Exported }
    }
}
public FrameAccess satisfies"#,
    ).replace(
        r#"|access|::observe(@mutable plan, |reflect|::field(Frame::status),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::Read, write: false, exposure: |layout|::Exposure::Exported });
        |access|::observe(@mutable plan, |reflect|::field(Frame::transmit),
            |layout|::FieldAccess::External { read: |layout|::ExternalRead::None, write: true, exposure: |layout|::Exposure::Exported });"#,
        r#"plan.fields[1] = readable(|reflect|::field(Frame::status));
        plan.fields[0] = |layout|::AccessFieldEntry {
            field: |reflect|::field(Frame::transmit),
            access: |layout|::FieldAccess::External { read: |layout|::ExternalRead::None, write: true, exposure: |layout|::Exposure::Exported }
        };
        plan.field_count = 2;"#,
    );
    program::assert_silent_return(&source);
    let denied = source.replace(
        "let s2: u32 = view.status;",
        "let denied: u8 = view.transmit; let s2: u32 = denied as u32;",
    );
    let (output, report) = program::invoke(&denied, &["run"]);
    assert!(
        !output.status.success() && report.contains("not readable under its access policy"),
        "{report}"
    );
}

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

const RESIDENT_LIFECYCLE_BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as binding;
use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/process/process_exit.omg as process;
use {omega}/language/core/memory/layout.omg as layout;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "resident_lifecycle" };
    Build::accept_boundary::<|app|::MemorySupply>(builder);
    Build::accept_boundary::<|layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder);
    Build::accept_boundary::<|app|::TestRoots>(builder);
    Build::accept_boundary::<|app|::TestVacant>(builder);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, linux_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, linux_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, linux_x86_64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, linux_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "calloc", version: "GLIBC_2.2.5" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, linux_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "exit", version: "GLIBC_2.2.5" } });
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, linux_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, linux_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, linux_arm64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, linux_arm64);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, linux_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "calloc", version: "GLIBC_2.17" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, linux_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "exit", version: "GLIBC_2.17" } });
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, macos_arm64);
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, macos_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, macos_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, macos_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, macos_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, macos_x86_64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, macos_arm64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, macos_x86_64);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, macos_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol { install_name: "libSystem.B.dylib", symbol: "_calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, macos_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::MachODylibSymbol { install_name: "libSystem.B.dylib", symbol: "_exit" } });
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, windows_x86_64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, windows_x86_64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, windows_x86_64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, windows_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "msvcrt.dll", export: "calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, windows_x86_64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "kernel32.dll", export: "ExitProcess" } });
    Build::select_provider::<|extent|::ExtentRootProvider, |app|::TestRoots>(builder, windows_arm64);
    Build::select_provider::<|extent|::VacantContentTransfer, |app|::TestVacant>(builder, windows_arm64);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, windows_arm64);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, windows_arm64);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::NativeAllocation::allocate>(builder, windows_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "msvcrt.dll", export: "calloc" } });
    Build::bind_native::<|process|::ProcessExit::exit_process>(builder, windows_arm64, |binding|::ForeignBinding::DllImport { import: |binding|::DllImport::PeByName { library: "kernel32.dll", export: "ExitProcess" } });
}
"#;

const RESIDENT_LIFECYCLE_MAIN: &str = r#"use {omega}/language/core/process/process_exit.omg as process;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/extent.omg as extent;
use {omega}/language/core/memory/measure.omg as content;
use {omega}/language/core/math/nat.omg as nat;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;

data TestMemory {}
public data Word { prefix: u64; value: u64; suffix: u64; }
public data WordStorage = |layout|::LayoutStorage<Word, WordLayout>;
public domain Word::Placed access WordAccess;
public data WordPlacement = Word in Word::Placed;

public WordLayout satisfies |layout|::Layout<Word> {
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
    machine profile(storage: @|extent|::Extent in |extent|::Extent::Granted) -> |layout|::ResourceProfile
    reaches none
    {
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
    reaches none
    ensures result in |extent|::Extent::Granted,
        |proof|::Identity::<|content|::IntervalSet<|nat|::Nat>>(
            |extent|::Granted::measure(old(@storage)),
            |extent|::Granted::measure(@result)
        )
    { storage as - |extent|::Extent::Granted }
}

const CAPACITY: u64 = 64;
const MAX_BASE: address = 18446744073709551551;

machine main() crashes? Trap crashes? Abort {
    let addr: address = NativeAllocation::allocate(1, CAPACITY);
    transition addr != 0 && addr <= MAX_BASE {
        true -> allocated(addr),
        false -> bad()
    }
    machine allocated(addr: address) requires addr != 0, addr <= MAX_BASE crashes? Trap crashes? Abort {
        let granted: |extent|::Extent in |extent|::Extent::Granted =
            |extent|::ExtentRootProvider::grant(|extent|::Extent { base: addr, length: CAPACITY })
                as + |extent|::Extent::Granted;
        let vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =
            |extent|::VacantContentTransfer::transfer(granted)
                as + |extent|::Extent::Granted + |extent|::Extent::Vacant;
        transition vacant.length == CAPACITY { true -> partition(vacant), false -> bad() }
    }
    machine partition(vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant) requires vacant.length == CAPACITY crashes? Trap {
        let parts: |extent|::VacantExtentParts = |extent|::split_vacant_extent(vacant, 32);
        let first: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant = exercise(parts.taken);
        let second: |extent|::Extent in |extent|::Extent::Granted = exercise_borrow(parts.rest as = |extent|::Extent::Granted - |extent|::Extent::Vacant);
        transition first.length == 32 && second.length == 32 {
            true -> done(first, second),
            false -> bad()
        }
    }
    machine done(first: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant, second: |extent|::Extent in |extent|::Extent::Granted) { |process|::ProcessExit::exit_process(0); }
    machine bad() crashes Trap { crash Trap; }
}

machine exercise(vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant)
    -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
crashes? Trap {
    transition |access|::initialize_owned::<WordPlacement, Word>(vacant, Word { prefix: 101, value: 17, suffix: 103 }) {
        |layout|::AccessOutcome::Ready { view } -> extract(view),
        |layout|::AccessOutcome::Rejected { returned, reason } -> bad()
    }

    machine extract(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word>)
        -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
    crashes? Trap {
        mutable retained: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Resident<WordPlacement, Word> = storage;
        let view: @mutable WordStorage in Word::Placed =
            |access|::view_resident_mut::<WordPlacement, Word, WordStorage in Word::Placed>(@mutable retained);
        let before: u64 = view.value;
        view.value = 29u64;
        let released: |layout|::AccessReturn<|extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant, Word> =
            |access|::move_out_owned::<WordPlacement, Word>(retained);
        transition { _ -> finish(released.source, released.custody, before) }
    }

    machine finish(storage: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant, value: Word, before: u64)
        -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant
    crashes? Trap {
        transition before == 17 && value.value == 29 && value.prefix == 101 && value.suffix == 103 {
            true -> storage,
            false -> bad()
        }
    }
    machine bad() -> |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant crashes Trap { crash Trap; }
}

machine write_through(storage: @mutable |extent|::Extent in |extent|::Extent::Granted) -> bool8 {
    transition |access|::view_extent_mut::<WordStorage in Word::Placed, TestMemory>(storage) {
        |layout|::AccessOutcome::Ready { view } -> write_ok(view),
        |layout|::AccessOutcome::Rejected { returned, reason } -> (false)
    }
    machine write_ok(view: @mutable WordStorage in Word::Placed) -> bool8 {
        view.prefix = 7u64;
        view.value = 55u64;
        view.suffix = 9u64;
        true
    }
}

machine read_through(storage: @|extent|::Extent in |extent|::Extent::Granted) -> bool8 {
    transition |access|::view_extent::<WordStorage in Word::Placed, TestMemory>(storage) {
        |layout|::AccessOutcome::Ready { view } -> (view.prefix == 7u64 && view.value == 55u64 && view.suffix == 9u64),
        |layout|::AccessOutcome::Rejected { returned, reason } -> (false)
    }
}

machine exercise_borrow(granted: |extent|::Extent in |extent|::Extent::Granted)
    -> |extent|::Extent in |extent|::Extent::Granted
crashes? Trap {
    mutable kept: |extent|::Extent in |extent|::Extent::Granted = granted;
    let written: bool8 = write_through(@mutable kept);
    let read_ok: bool8 = read_through(@kept);
    transition written && read_ok {
        true -> kept,
        false -> bad()
    }
    machine bad() -> |extent|::Extent in |extent|::Extent::Granted crashes Trap { crash Trap; }
}
"#;

#[test]
fn resident_access_lifecycle_and_extent_views_agree_natively_and_in_psi() {
    assert_resident_lifecycle(RESIDENT_LIFECYCLE_MAIN);
}

fn resident_scalar_transfer() -> String {
    RESIDENT_LIFECYCLE_MAIN
        .replace(
            "field(Word::value),\n            |layout|::FieldAccess::Stable { read: true, take: false, write: true, swap: false",
            "field(Word::value),\n            |layout|::FieldAccess::Stable { read: true, take: true, write: true, swap: true",
        )
        .replace(
            "let before: u64 = view.value;\n        view.value = 29u64;",
            r#"let before: u64 = |layout|::take::<|layout|::Accessor<u64>, u64>(@mutable view.value);
        view.value = 29u64;
        let displaced: u64 = |layout|::swap::<|layout|::Accessor<u64>, u64>(@mutable view.value, 43u64);
        view.prefix = displaced;"#,
        )
        .replace("value.value == 29 && value.prefix == 101", "value.value == 43 && value.prefix == 29")
}

#[test]
fn resident_scalar_take_refill_and_swap_return_the_installed_content() {
    assert_resident_lifecycle(&resident_scalar_transfer());
}

#[test]
fn placed_stable_transfers_preserve_independent_resident_scalar_access() {
    let source = RESIDENT_LIFECYCLE_MAIN
        .replacen("write: true, swap: false", "write: true, swap: true", 1)
        .replace(
            "let before: u64 = view.value;\n        view.value = 29u64;",
            r#"mutable local_word: Word = Word { prefix: 7u64, value: 0u64, suffix: 0u64 };
        let local: @mutable WordStorage in Word::Placed = |access|::view_mut::<Word, WordStorage in Word::Placed>(@mutable local_word);
        let displaced: u64 = |layout|::swap::<|layout|::Accessor<u64>, u64>(@mutable local.prefix, 19u64);
        let before: u64 = view.value;
        view.value = local_word.prefix;
        view.prefix = displaced;"#,
        )
        .replace(
            "value.value == 29 && value.prefix == 101",
            "value.value == 19 && value.prefix == 7",
        );
    assert_resident_lifecycle(&source);
}

pub(super) fn resident_project(
    source: &str,
) -> platform_custody::temporary_directory::TemporaryDirectory {
    program::project::stage(
        "omega-resident-lifecycle",
        &[
            ("build.omg", RESIDENT_LIFECYCLE_BUILD),
            ("main.omg", source),
        ],
    )
}

pub(super) fn assert_resident_lifecycle(source: &str) {
    let inputs = &[
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];

    let psi_scratch = resident_project(source);
    let (psi_output, psi_report) =
        program::observations::run(&psi_scratch, &["run", "--outputs", "observed"], inputs);
    let termination = std::fs::read_to_string(psi_scratch.path().join("observed/termination.tsv"));
    assert!(psi_output.status.success(), "{psi_report}\n{termination:?}");
    assert_eq!(termination.unwrap(), "psi\texit\t0\n", "{psi_report}");

    let native_scratch = resident_project(source);
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .arg("build")
        .args(inputs)
        .current_dir(native_scratch.path());
    let result = program::project::build_and_run_command(&mut command);
    assert!(result.compiler.status.success(), "{:?}", result.compiler);
    let compiled = result.execution.unwrap();
    assert!(compiled.status.success(), "{compiled:?}");
}

#[test]
fn resident_access_lifecycle_refuses_forged_vacancy_and_unproved_no_wrap() {
    let inputs = &[
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    let cases = [
        (
            "forged Extent::Vacant cast",
            "        let vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =\n            |extent|::VacantContentTransfer::transfer(granted)\n                as + |extent|::Extent::Granted + |extent|::Extent::Vacant;",
            "        let vacant: |extent|::Extent in |extent|::Extent::Granted & |extent|::Extent::Vacant =\n            granted as = |extent|::Extent::Granted + |extent|::Extent::Vacant;",
            "fresh content needs an authorized introduction: this cast adds `Extent::Vacant`, which carries content, and no conservation law of this machine transfers it",
        ),
        (
            "unproved Extent::Granted no_wrap in ExtentRootProvider",
            "TestRoots satisfies |extent|::ExtentRootProvider {\n    machine grant(root: |extent|::Extent) -> |extent|::Extent\n    reaches none\n    ensures |extent|::no_wrap(result.base, result.length)\n    crashes? Trap\n    {\n        transition root.length <= 1048576 && root.base <= 18446744073708503039 {\n            true -> ok(root),\n            false -> reject_wrap(root)\n        }\n        machine ok(root: |extent|::Extent) -> |extent|::Extent\n        requires root.length <= 1048576, root.base <= 18446744073708503039\n        ensures |extent|::no_wrap(result.base, result.length)\n        { root }\n        machine reject_wrap(root: |extent|::Extent) -> |extent|::Extent crashes Trap { crash Trap; }\n    }\n}",
            "TestRoots satisfies |extent|::ExtentRootProvider {\n    machine grant(root: |extent|::Extent) -> |extent|::Extent { root }\n}",
            "cannot prove ensures contract for exit from TestRoots::grant",
        ),
    ];
    for (name, original, changed, expected) in cases {
        let source = RESIDENT_LIFECYCLE_MAIN.replace(original, changed);
        assert_ne!(
            source, RESIDENT_LIFECYCLE_MAIN,
            "case `{name}` did not match"
        );
        let scratch = program::project::stage(
            "omega-resident-lifecycle-neg",
            &[
                ("build.omg", RESIDENT_LIFECYCLE_BUILD),
                ("main.omg", &source),
            ],
        );
        let (output, report) = program::observations::run(&scratch, &["--check"], inputs);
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

#[test]
fn equality_cannot_observe_an_inaccessible_field() {
    let source = SOURCE.replace("data Pair {", "data Pair [copy] {").replace(
        "machine select(",
        "machine compare(first: Pair in Restricted, second: Pair in Restricted) -> bool8 { first == second }\nmachine select(",
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("equality reads the whole value")
            && report.contains("inaccessible")
            && !report.contains("ForeignIdentity"),
        "{report}"
    );
}
