/*

Exercise the provider selected by the Build in the interpreter and in a compiled executable.

`Build::select_provider<Service, Native>(builder, target)` chooses which
implementation answers a boundary requirement on one target
(`wiki/spec/build/provider_selection.md`). Native application assembly once
refused every such program before execution, even after the selected body was
checked. The settled plan now reaches the boundary settlement with one
provenance row per canonical plan row, so the call runs the selected machine.

The control's entry traps unless `Service::go(3)` returns 4. Its twins keep
the entry and change only the provider: an inline body runs the same way, and
a provider that returns its input unchanged traps in both programs at the
entry's own check rather than being refused before execution.

*/

use super::{project, support};

use std::process::ExitStatus;

const REQUIREMENT: &str = "\
boundary trait Service {
    machine go(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;
}
";

const ENTRY: &str = "\
machine entry() crashes? Trap {
    transition Service::go(3) == 4 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";

const BUILD: &str = "use main.omg as app;
\
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"selected_provider\" };
    Build::select_provider::<|app|::Service, |app|::Native>(builder, linux_x86_64);
    Build::select_provider::<|app|::Service, |app|::Native>(builder, linux_arm64);
    Build::select_provider::<|app|::Service, |app|::Native>(builder, macos_arm64);
    Build::select_provider::<|app|::Service, |app|::Native>(builder, macos_x86_64);
    Build::select_provider::<|app|::Service, |app|::Native>(builder, windows_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry);
}
";

const CONTRACT: &str = "requires value <= 10 ensures result <= 11 reaches none";

fn referenced(body: &str) -> String {
    format!(
        "{REQUIREMENT}machine provider_go(value: u32) -> u32 {CONTRACT} {{ {body} }}
Native satisfies Service {{
    Service::go = provider_go;
}}
{ENTRY}"
    )
}

#[test]
fn provider_constant_keeps_the_selected_body_through_forwarding() {
    let source =
        referenced("value + 1") + "\nconst Pick: Service = Native;\nconst Forward: Service = Pick;";
    let build = BUILD.replace("|app|::Native>", "|app|::Forward>");
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_fixture(invocation, "forwarded-provider", &source, &build);
        assert!(status.success(), "{report}");
    }
}

#[test]
fn provider_constant_requires_the_schema_declared_at_each_name() {
    let source = referenced("value + 1")
        + "\nboundary trait Other { machine go(value: u32) -> u32 reaches none; }\nconst Pick: Other = Native;\nconst Forward: Service = Pick;";
    let build = BUILD.replace("|app|::Native>", "|app|::Forward>");
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "wrong-forwarded-provider",
        &source,
        &build,
    );
    assert!(
        !status.success() && report.contains("different schema"),
        "{report}"
    );
}

#[test]
fn provider_constant_keeps_the_implementation_contract_obligation() {
    let source = referenced("12u32") + "\nconst Pick: Service = Native;";
    let build = BUILD.replace("|app|::Native>", "|app|::Pick>");
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "invalid-provider-constant",
        &source,
        &build,
    );
    assert!(
        !status.success()
            && report.contains("cannot prove ensures")
            && report.contains("result <= 11"),
        "{report}"
    );
}

#[derive(Clone, Copy)]
enum Invocation {
    Interpret,
    BuildAndRun,
}

fn run_fixture(
    invocation: Invocation,
    name: &str,
    source: &str,
    build: &str,
) -> (ExitStatus, String) {
    let scratch = project::stage(name, &[("main.omg", source), ("build.omg", build)]);
    let inputs = [
        "build.omg",
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
    ];
    let output = match invocation {
        Invocation::Interpret => project::omega(scratch.path(), &[&["run"][..], &inputs].concat()),
        Invocation::BuildAndRun => project::build_and_run(scratch.path(), &inputs),
    };
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status, report)
}

fn assert_normal_return(invocation: Invocation, (status, report): (ExitStatus, String)) {
    assert!(status.success(), "{report}");
    match invocation {
        Invocation::Interpret => {
            assert!(report.lines().any(|line| line == "Psi exit 0"), "{report}")
        }
        Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
    }
}

#[test]
fn a_selected_generic_member_inherits_its_requirement_at_each_type() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let program = r#"
public boundary trait Family {
    machine choose<Value>(first: Value, wanted: u32) -> u32 ensures result == wanted reaches none;
}
machine provide<Item>(first: Item, wanted: u32) -> u32 satisfies Family::choose { wanted }
public Both satisfies Family { Family::choose = provide; }
machine entry() crashes? Trap {
    transition Family::choose(1u8, 17u32) == 17u32 && Family::choose(true, 43u32) == 43u32 {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let target = host.target_name();
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "generic_member" }};
    Build::select_provider::<|app|::Family, |app|::Both>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "generic_member", program, &build),
        );
    }
    let wrong = program.replace("{ wanted }", "{ 99u32 }");
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "wrong_generic_member",
        &wrong,
        &build,
    );
    assert!(
        !status.success()
            && report.contains("cannot prove ensures contract")
            && report.contains("wanted"),
        "{report}"
    );
}

#[test]
fn a_selected_boundary_index_family_runs_both_overloads() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = r#"
public data Buffer { byte: u8; }
public boundary trait BufferAccess {
    machine index<Value>(first: Value, width: u8) -> u8 reaches none;
    machine index<First, Second>(value: First, other: Second, last: First) -> First reaches none;
    machine [] index(items: @Buffer, index: u32) -> u8 reaches none;
    machine [] index(items: @Buffer, index: u64) -> u8 reaches none;
}
machine narrow_impl(items: @Buffer, index: u32) -> u8 satisfies BufferAccess::index { items.byte }
machine wide_impl(items: @Buffer, index: u64) -> u8 satisfies BufferAccess::index { 43u8 }
machine byte_impl<Item>(first: Item, width: u8) -> u8 satisfies BufferAccess::index { width }
machine generic_impl<Item, Extra>(value: Item, other: Extra, last: Item) -> Item satisfies BufferAccess::index { value }
public Both satisfies BufferAccess {
    BufferAccess::index = byte_impl;
    BufferAccess::index = generic_impl;
    BufferAccess::index = wide_impl;
    BufferAccess::index = narrow_impl;
}
machine entry() crashes? Trap {
    let buffer: Buffer = Buffer { byte: 17u8 };
    transition BufferAccess::index(@buffer, 0u32) == 17u8 && BufferAccess::index(@buffer, 0u64) == 43u8 {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "operator_family" }};
    Build::select_provider::<|app|::BufferAccess::index, |app|::Both>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "operator_family", program, &build),
        );
    }
    // The token-family selector covers the two [] requirements. The ordinary
    // generic sibling belongs to the whole boundary selection.
    let with_generic = program.replace(
        "BufferAccess::index(@buffer, 0u64) == 43u8 {",
        "BufferAccess::index(@buffer, 0u64) == 43u8 && BufferAccess::index(true, 19u8) == 19u8 {",
    );
    let whole_service = build.replace("::BufferAccess::index,", "::BufferAccess,");
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(
                invocation,
                "generic_index_sibling",
                &with_generic,
                &whole_service,
            ),
        );
    }
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "unselected_index_sibling",
        &with_generic,
        &build,
    );
    assert!(
        !status.success() && report.contains("no provider is selected for boundary requirement"),
        "{report}"
    );
    let swapped = program.replace(
        "generic_impl<Item, Extra>(value: Item, other: Extra, last: Item) -> Item",
        "generic_impl<Item, Extra>(value: Extra, other: Item, last: Extra) -> Extra",
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "swapped_generic_binders",
        &swapped,
        &build,
    );
    assert!(
        !status.success() && report.contains("does not identify one exact inherited overload"),
        "{report}"
    );
    let partial_program = format!(
        "{program}\npublic trait One {{ machine narrow(items: @Buffer, index: u32) -> u8; }}\n\
         public Narrow satisfies One {{ One::narrow = narrow_impl; }}"
    );
    let missing = build.replace("|app|::Both>", "|app|::Narrow>");
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "partial_operator_family",
        &partial_program,
        &missing,
    );
    assert!(
        !status.success()
            && report.contains("cannot cover boundary-operator family")
            && report.contains("BufferAccess::index"),
        "{report}"
    );
}

#[test]
fn a_selected_generic_provider_keeps_its_uncalled_requirement() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = r#"
data Tag {}
data Word {}
data Receipt<T> { value: T; }
data Outcome<T> { case Ready(value: T); case Empty; }
boundary trait Echo<P, T> {
    machine carry(x: u32) -> u32 reaches none;
    machine restore(x: Outcome<Receipt<T>>) -> Outcome<Receipt<T>> reaches none;
}
Copy<P, T, R> satisfies Echo<P, T> {
    machine carry(x: u32) -> u32 reaches none { x }
    machine restore(x: Outcome<Receipt<T>>) -> Outcome<Receipt<T>> reaches none { x }
}
machine entry() {}
"#;
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "uncalled_provider" }};
    Build::select_provider::<|app|::Echo<|app|::Tag, |app|::Word>, |app|::Copy<|app|::Tag, |app|::Word, u32>>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "uncalled_requirement", program, &build),
        );

        let wrong = build.replace(
            "|app|::Copy<|app|::Tag, |app|::Word, u32>",
            "|app|::Copy<|app|::Word, |app|::Tag, u32>",
        );
        let (status, report) =
            run_fixture(invocation, "wrong_uncalled_requirement", program, &wrong);
        assert!(
            !status.success() && report.contains("does not satisfy"),
            "{report}"
        );
    }
}

#[test]
fn a_selected_referenced_provider_is_interpreted_and_compiled() {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "referenced", &referenced("value + 1"), BUILD),
        );
    }
}

#[test]
fn a_selected_inline_provider_is_interpreted_and_compiled() {
    let inline = format!(
        "{REQUIREMENT}Native satisfies Service {{
    machine go(value: u32) -> u32 {CONTRACT} {{ value + 1 }}
}}
{ENTRY}"
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "inline", &inline, BUILD),
        );
    }
}

#[test]
fn a_selected_provider_with_another_answer_traps_at_the_entry_check() {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_fixture(invocation, "wrong-answer", &referenced("value"), BUILD);
        assert!(!status.success(), "{report}");
        assert!(!report.contains("no product route yet"), "{report}");
        match invocation {
            Invocation::Interpret => assert!(report.contains("Psi crash: Trap"), "{report}"),
            Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
        }
    }
}

/// A provider body that writes a field through a placed view. The write is
/// `layout::write` on `view.held`, which the compiler realizes as a generated
/// field accessor with no source declaration of its own.
fn placed_writer(stored: u64) -> String {
    format!(
        "use {{omega}}/language/core/access/access.omg;
use {{omega}}/language/core/layout.omg;
use {{omega}}/language/core/reflect/reflect.omg;

public data Cell {{ held: u64; }}
public domain Cell::Placed access CellAccess;
public data CellStorage = |layout|::LayoutStorage<Cell, CellLayout>;

public CellLayout satisfies |layout|::FixedLayout<Cell> {{
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan
    reaches none {{
        let mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry {{ key: schema.fields[0].key, representation: |layout|::FieldPlan::At {{ offset: 0 }} }};
        |layout|::LayoutPlan {{ entries: entries, entry_count: 1, size_fixed: 8, size_is_dynamic: false, align: 8 }}
    }}
}}

public CellAccess satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {{
        let mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::observe(@mutable plan, |reflect|::field(Cell::held),
            |layout|::FieldAccess::Stable {{ read: true, take: false, write: true, swap: false, exposure: |layout|::Exposure::Exported }});
        plan
    }}
}}

boundary trait Service {{
    machine put(cell: @mutable Cell) reaches none;
}}
Native satisfies Service {{
    machine put(cell: @mutable Cell) reaches none {{
        let view: @mutable CellStorage in Cell::Placed = |access|::view_mut::<Cell, CellStorage in Cell::Placed>(cell);
        |layout|::write::<|layout|::Accessor<u64>, u64>(@mutable view.held, {stored}u64);
    }}
}}

machine entry() crashes? Trap {{
    let mutable cell: Cell = Cell {{ held: 1 }};
    Service::put(@mutable cell);
    transition cell.held == 9 {{ true -> done(), _ -> bad() }}
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"
    )
}

/// Package review reads each call in a selected provider's body for what it
/// may reach and whether it may suspend or block. A generated field accessor
/// does neither (`terminal_semantics::static_reach`,
/// `is_generated_accessor_boundary`), so the provider is reviewed and its
/// program runs. Review once refused the build with "cannot retain the
/// checked boundary operational contract". The twin stores another value and
/// traps at the entry's own check, so the body that ran is the one selected.
#[test]
fn a_selected_provider_writes_through_a_placed_view() {
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "placed-writer", &placed_writer(9), BUILD),
        );
        let (status, report) =
            run_fixture(invocation, "placed-writer-other", &placed_writer(8), BUILD);
        assert!(!status.success(), "{report}");
        match invocation {
            Invocation::Interpret => assert!(report.contains("Psi crash: Trap"), "{report}"),
            Invocation::BuildAndRun => assert!(report.is_empty(), "{report}"),
        }
    }
}

#[test]
fn a_checked_provider_calls_each_callback_with_its_original_arguments() {
    let sample = support::repository_root()
        .join("samples/spec/language/dynamic_trait_dispatch/target_body");
    let program = std::fs::read_to_string(sample.join("main.omg")).unwrap();
    let build = std::fs::read_to_string(sample.join("build.omg")).unwrap();
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "callback-arguments", &program, &build),
        );
    }
}

#[test]
fn two_qualifications_of_the_same_carrier_select_different_providers() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = r#"
data Tag {}
data Other {}
domain Tag::Left;
domain Tag::Right;
boundary trait Service<T> { machine value() -> u32 reaches none; }
First satisfies Service<Tag in Tag::Left> { machine value() -> u32 { 29u32 } }
Second satisfies Service<Tag in Tag::Right> { machine value() -> u32 { 37u32 } }
machine entry() crashes? Trap {
    let left: u32 = Service::<Tag in Tag::Left>::value();
    let right: u32 = Service::<Tag in Tag::Right>::value();
    transition left == 29u32 && right == 37u32 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "qualified_providers" }};
    Build::select_provider::<|app|::Service<|app|::Tag in |app|::Tag::Left>, |app|::First>(builder, {target});
    Build::select_provider::<|app|::Service<|app|::Tag in |app|::Tag::Right>, |app|::Second>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "qualified", program, &build),
        );

        let wrong_provider = build.replace("Tag::Right>, Second", "Tag::Right>, First");
        let (status, report) = run_fixture(
            invocation,
            "wrong_qualified_provider",
            program,
            &wrong_provider,
        );
        assert!(
            !status.success() && report.contains("does not satisfy"),
            "{report}"
        );

        let wrong_carrier = build.replace("Tag in Tag::Right", "Other in Tag::Right");
        let (status, report) = run_fixture(
            invocation,
            "wrong_qualified_carrier",
            program,
            &wrong_carrier,
        );
        assert!(
            !status.success() && report.contains("does not qualify"),
            "{report}"
        );
    }
}

#[test]
fn provider_choices_expand_type_aliases_and_check_their_erased_arguments() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let program = r#"
data Packet<T> { value: T; }
data Pack<T> = Packet<T>;
data WordPacket = Pack<u32>;
data CopyPacket<T [copy]> = Packet<u32>;
data Ticket [linear] {}
boundary trait Reading<T> { machine read() -> u32 reaches none; }
Words satisfies Reading<Packet<u32>> { machine read() -> u32 { 29u32 } }
Wide satisfies Reading<Packet<u64>> { machine read() -> u32 { 37u32 } }
machine entry() crashes? Trap {
    let word: u32 = Reading::<Packet<u32>>::read();
    let wide: u32 = Reading::<Packet<u64>>::read();
    transition word == 29u32 && wide == 37u32 { true -> done(), _ -> bad() }
    machine done() {} machine bad() crashes Trap { crash Trap; }
}
"#;
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "aliased_providers" }};
    Build::select_provider::<|app|::Reading<|app|::WordPacket>, |app|::Words>(builder, {target});
    Build::select_provider::<|app|::Reading<|app|::Pack<u64>>, |app|::Wide>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "aliased_slots", program, &build),
        );
        let erased = build.replace("|app|::WordPacket", "|app|::CopyPacket<|app|::Ticket>");
        let (status, report) = run_fixture(invocation, "invalid_alias_actual", program, &erased);
        assert!(!status.success() && report.contains("copy"), "{report}");
    }
}

#[test]
fn an_ordinary_build_helper_forwards_the_type_of_its_checked_alias() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let product = r#"boundary trait Reading<T> { machine read() -> u32 reaches none; }
Words satisfies Reading<u32> { machine read() -> u32 { 29u32 } }
machine entry() crashes? Trap {
    let word: u32 = Reading::<u32>::read();
    transition word == 29u32 { true -> done(), _ -> bad() }
    machine done() {} machine bad() crashes Trap { crash Trap; }
}
"#;
    let build = format!(
        r#"use main.omg as app;
data Word<T [copy]> = u32;
data Ticket [linear] {{}}
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "helper_alias" }};
    choose::<Word<u64>>(builder);
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}
machine choose<T>(builder: @mutable BuildPlan) {{
    Build::select_provider::<|app|::Reading<T>, |app|::Words>(builder, {target});
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(invocation, "helper_alias", product, &build),
        );

        let invalid = build.replace("Word<u64>", "Word<Ticket>");
        let (status, report) = run_fixture(invocation, "helper_alias_bound", product, &invalid);
        assert!(
            !status.success() && report.contains("requires `[copy]`"),
            "{report}"
        );
    }
}

#[test]
fn a_resident_provider_requires_layout_storage_for_its_value_type() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let program = r#"
use {omega}/language/core/layout.omg as layout;
use {omega}/language/core/reflect/reflect.omg as reflect;
use {omega}/language/core/access/access.omg as access;
public data Word {}
public data Other {}
public data TestMemory {}
public domain Word::Placed access NoFields;
public domain Other::Placed access NoFields;
public data WordPlacement = Word in Word::Placed;
public data OtherPlacement = Other in Other::Placed;
public data WordStorage = |layout|::LayoutStorage<Word, WordLayout>;
public NoFields satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
public WordLayout satisfies |layout|::FixedLayout<Word> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        let entries: [|layout|::FieldEntry; 64];
        |layout|::LayoutPlan { entries: entries, entry_count: 0, size_fixed: 0, size_is_dynamic: false, align: 1 }
    }
}
machine storage_probe() {}
"#;
    let target = host.target_name();
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        for (name, placement, value, storage, reason) in [
            (
                "plain_resident_storage",
                "WordPlacement",
                "Word",
                "Word",
                "`|app|::Word` is an ordinary value type",
            ),
            (
                "wrong_resident_schema",
                "OtherPlacement",
                "Other",
                "WordStorage",
                "storage represents `Word`, but the operation requires `|app|::Other`",
            ),
            (
                "unqualified_resident_index",
                "Word",
                "Word",
                "WordStorage",
                "must name a domain-qualified type",
            ),
            (
                "wrong_resident_index_carrier",
                "OtherPlacement",
                "Word",
                "WordStorage",
                "does not qualify the supplied value type",
            ),
        ] {
            let build = format!(
                r#"use main.omg as app;
use {{omega}}/language/core/layout.omg as layout;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "storage_probe" }};
    Build::accept_boundary::<|layout|::NativeAccess<|app|::{placement}, |app|::{value}, |app|::{storage}, |app|::TestMemory>>(builder);
    Build::select_provider::<|layout|::AccessLifecycle<|app|::{placement}, |app|::{value}>, |layout|::NativeAccess<|app|::{placement}, |app|::{value}, |app|::{storage}, |app|::TestMemory>>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::storage_probe);
}}"#
            );
            let (status, report) = run_fixture(invocation, name, program, &build);
            assert!(!status.success() && report.contains(reason), "{report}");
        }
    }
}

#[test]
fn a_resident_index_alias_preserves_its_imported_value_type() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    // Exercise the original sample's layout, domain and resource profile in a
    // selected provider, ahead of the independent vacancy and loan judgments
    // in the sample's allocating entry.
    let sample = support::repository_root()
        .join("samples/spec/resources/resident_backing/local/main.omg");
    let sample = std::fs::read_to_string(sample).unwrap();
    let (definitions, _) = sample
        .split_once("\nboundary trait NativeAllocation {")
        .unwrap();
    let program = format!("{definitions}\nmachine storage_probe() {{}}\n");
    let target = host.target_name();
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/language/core/layout.omg as layout;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "storage_probe" }};
    Build::accept_boundary::<|app|::MemorySupply>(builder);
    Build::accept_boundary::<|layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder);
    Build::select_provider::<|layout|::ResourceProfileSupply<|app|::TestMemory>, |app|::MemorySupply>(builder, {target});
    Build::select_provider::<|layout|::AccessLifecycle<|app|::WordPlacement, |app|::Word>, |layout|::NativeAccess<|app|::WordPlacement, |app|::Word, |app|::WordStorage, |app|::TestMemory>>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::storage_probe);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        let (status, report) = run_fixture(invocation, "matching_resident_index", &program, &build);
        if status.success() {
            assert_normal_return(invocation, (status, report));
        } else {
            assert!(report.contains("resident placement needs evaluated layout, access policy, live content and the selected resource profile for this grant"), "{report}");
        }
    }
}

#[test]
fn a_build_registration_cannot_replace_a_providers_required_proof() {
    let positive = referenced("value + 1");
    let retired = BUILD.replace(
        "    Build::bind(builder, linux_x86_64",
        "    Build::assume_binding_contract::<|app|::Service::go, |app|::Service::go>(builder);\n    Build::bind(builder, linux_x86_64",
    );
    let (accepted, report) = project::check(
        "retired-provider-registration",
        &[("build.omg", &retired), ("main.omg", &positive)],
        &["--check", "build.omg", "--target", "linux_x86_64"],
    );
    assert!(
        !accepted
            && report.contains("no visible declaration in its source scope")
            && report.contains("build.omg:"),
        "{report}"
    );

    let wrong = referenced("12u32");
    let (accepted, report) = project::check(
        "provider-promises-eleven-returns-twelve",
        &[("build.omg", BUILD), ("main.omg", &wrong)],
        &["--check", "build.omg", "--target", "linux_x86_64"],
    );
    assert!(
        !accepted && report.contains("cannot prove ensures") && report.contains("result <= 11"),
        "{report}"
    );
}

#[test]
fn computed_build_provider_record_runs_in_psi_and_native_and_rejects_invalid_twins() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target = host.target_name();
    let entry = "\
machine entry() crashes? Trap {
    transition Service::go(3) == 4 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
";
    let build_for = |provider: &str| {
        format!(
            r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "computed_provider" }};
    Build::select_provider::<|app|::Service, |app|::{provider}>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
        )
    };

    // 1. Direct operation-record literal constant (no `satisfies Service` naming wrapper).
    let direct_source = format!(
        "{REQUIREMENT}\
machine standalone_go(value: u32) -> u32 satisfies Service::go {CONTRACT} {{ value + 1 }}
const Direct: Service = Service {{ go: standalone_go }};
{entry}"
    );
    let direct_build = build_for("Direct");
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(
                invocation,
                "computed-direct-record",
                &direct_source,
                &direct_build,
            ),
        );
    }

    // 2. Compile-time machine computing the provider record, forwarded through a second constant.
    let computed_source = |use_fast: bool| {
        format!(
            "{REQUIREMENT}\
machine fast_go(value: u32) -> u32 satisfies Service::go {CONTRACT} {{ value + 1 }}
machine slow_go(value: u32) -> u32 satisfies Service::go {CONTRACT} {{ value }}
machine choose_provider(fast: bool) -> Service reaches none {{
    transition fast {{
        true -> Service {{ go: fast_go }},
        false -> Service {{ go: slow_go }},
    }}
}}
const Computed: Service = choose_provider({use_fast});
const Forward: Service = Computed;
{entry}"
        )
    };
    let forward_build = build_for("Forward");
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(
                invocation,
                "computed-forwarded-provider-fast",
                &computed_source(true),
                &forward_build,
            ),
        );
        // Behavioral twin: choosing `slow_go` returns 3 != 4 and traps in both Psi and native.
        let (status, report) = run_fixture(
            invocation,
            "computed-forwarded-provider-slow",
            &computed_source(false),
            &forward_build,
        );
        assert!(!status.success(), "{report}");
    }

    // 3. Multi-member computed provider combining an exact requirement edge and a named implementation member.
    let pair_source = "\
boundary trait PairService {
    machine left(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none;
    machine right(value: u32) -> u32 requires value <= 10 ensures result <= 20 reaches none;
}
machine exact_left(value: u32) -> u32 satisfies PairService::left requires value <= 10 ensures result <= 11 reaches none {
    value + 1
}
RightOnly satisfies PairService {
    machine left(value: u32) -> u32 requires value <= 10 ensures result <= 11 reaches none { value }
    machine right(value: u32) -> u32 requires value <= 10 ensures result <= 20 reaches none { value + 10 }
}
machine assemble_pair() -> PairService reaches none {
    PairService {
        left: exact_left,
        right: RightOnly::right,
    }
}
const Assembled: PairService = assemble_pair();
machine entry() crashes? Trap {
    transition PairService::left(3) == 4 && PairService::right(3) == 13 {
        true -> done(),
        _ -> bad(),
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
";
    let pair_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "computed_pair_provider" }};
    Build::select_provider::<|app|::PairService, |app|::Assembled>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::entry);
}}"#
    );
    for invocation in [Invocation::Interpret, Invocation::BuildAndRun] {
        assert_normal_return(
            invocation,
            run_fixture(
                invocation,
                "computed-pair-provider",
                pair_source,
                &pair_build,
            ),
        );
    }

    // Negative twin 1: selected machine violates the requirement's ensures contract.
    let bad_ensures = format!(
        "{REQUIREMENT}\
machine bad_go(value: u32) -> u32 satisfies Service::go {CONTRACT} {{ 12u32 }}
const Bad: Service = Service {{ go: bad_go }};
{entry}"
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "computed-bad-ensures",
        &bad_ensures,
        &build_for("Bad"),
    );
    assert!(
        !status.success()
            && report.contains("cannot prove ensures")
            && report.contains("result <= 11"),
        "{report}"
    );

    // Negative twin 2: unbound machine (no `satisfies Service::go`) cannot populate a requirement field.
    let unbound = format!(
        "{REQUIREMENT}\
machine plain_go(value: u32) -> u32 {CONTRACT} {{ value + 1 }}
const Unbound: Service = Service {{ go: plain_go }};
{entry}"
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "computed-unbound-machine",
        &unbound,
        &build_for("Unbound"),
    );
    assert!(
        !status.success() && report.contains("bound to that exact requirement"),
        "{report}"
    );

    // Negative twin 3: computed constant of a different schema rejects for `Service`.
    let wrong_schema = format!(
        "{REQUIREMENT}\
boundary trait Other {{ machine go(value: u32) -> u32 reaches none; }}
machine other_go(value: u32) -> u32 satisfies Other::go reaches none {{ value }}
const Wrong: Other = Other {{ go: other_go }};
{entry}"
    );
    let (status, report) = run_fixture(
        Invocation::Interpret,
        "computed-wrong-schema",
        &wrong_schema,
        &build_for("Wrong"),
    );
    assert!(!status.success(), "{report}");
}

/*
A clause that calls a boundary requirement reads the selected provider's body
only when every deployment of the Product selects that same provider. The
Endpoint program below needs `limit()` to equal 7 to admit `bounded(7)`.
Selecting `Seven` everywhere proves it; letting one deployment select `Six`
leaves only the interface contract, so the same call is refused. A guarded
crash route in the helper is admitted when its closed guard is false and
refused when the guard holds.
*/

const ENDPOINT: &str = "\
public boundary trait Endpoint { machine upper() -> u64 reaches none; }
public Seven satisfies Endpoint { machine upper() -> u64 { 7 } }
public Six satisfies Endpoint { machine upper() -> u64 { 6 } }
const DIVISOR: u64 = 1u64;
const ZERO: u64 = 0u64;
machine divide(numerator: u64, denominator: u64) -> u64
crashes? Trap denominator == 0u64
{
    transition denominator == 0u64 { true -> bad(), false -> (numerator / denominator) }
    machine bad() -> u64 crashes? Trap { crash Trap; }
}
LIMIT
machine bounded(value: u64) -> u64 requires value <= limit() ensures result <= limit() { value }
public machine entry() crashes? Trap {
    let value: u64 = bounded(7);
    let difference: u64 = 7u64 - value;
    transition difference == 0 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
";

const PLAIN_LIMIT: &str = "machine limit() -> u64 { Endpoint::upper() }";

const GUARDED_LIMIT: &str = "machine limit() -> u64 crashes? Trap DIVISOR_NAME == 0u64 {
    divide(Endpoint::upper(), DIVISOR_NAME)
}";

fn endpoint_build(linux_arm64: &str) -> String {
    format!(
        "use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"provider_clause\" }};
    Build::select_provider::<|app|::Endpoint, |app|::Seven>(builder, linux_x86_64);
    Build::select_provider::<|app|::Endpoint, |app|::{linux_arm64}>(builder, linux_arm64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry);
}}
"
    )
}

fn check_endpoint(name: &str, limit: &str, linux_arm64: &str) -> (bool, String) {
    let source = ENDPOINT.replace("LIMIT", limit);
    let build = endpoint_build(linux_arm64);
    project::check(
        name,
        &[("build.omg", &build), ("main.omg", &source)],
        &["--check", "build.omg", "--target", "linux_x86_64"],
    )
}

#[test]
fn a_clause_reads_the_provider_every_deployment_selects() {
    let (accepted, report) = check_endpoint("clause-provider", PLAIN_LIMIT, "Seven");
    assert!(accepted, "{report}");

    let (accepted, report) = check_endpoint("clause-provider-split", PLAIN_LIMIT, "Six");
    assert!(!accepted, "{report}");
}

#[test]
fn a_clause_admits_a_crash_route_its_closed_guard_rules_out() {
    let (accepted, report) = check_endpoint(
        "clause-guarded-crash",
        &GUARDED_LIMIT.replace("DIVISOR_NAME", "DIVISOR"),
        "Seven",
    );
    assert!(accepted, "{report}");

    let (accepted, report) = check_endpoint(
        "clause-taken-crash",
        &GUARDED_LIMIT.replace("DIVISOR_NAME", "ZERO"),
        "Seven",
    );
    assert!(
        !accepted && report.contains("crash-free value denotation"),
        "{report}"
    );
}
