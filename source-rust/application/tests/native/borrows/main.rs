// This crate is the end-to-end integration test suite for native borrows
// (`borrow_at`, `borrow_mutable_at`, and `upgrade_mutability`) and the borrow
// / view invariants they interact with. We stage temporary Omega projects
// through `Program` with explicit `Build::enable_unsafe::<...>` grants for the
// current host target, then invoke the `omega` CLI for `--check`, `run`, and
// native `build` + execution. Submodules partition the suite by concern:
// `address_forwarding` tracks raw-address lifetimes across helpers,
// `nested_references` covers `@@T` slots and view reborrowing,
// `qualifications` checks domain-membership preservation, `source_obligations`
// runs accept/reject fixture twins, and `subslice_indexing` verifies
// non-zero-offset stride accounting.

// Raw address borrows (`borrow_at`, `borrow_mutable_at`) are native-only: Psi
// refuses them before guest entry with exit code 200 and an `unavailable`
// termination record, whereas `upgrade_mutability` runs identically in Psi and
// native code. Saved `.psi` artifacts also omit source `Build` unsafe grants,
// so standalone consumers cannot compile reachable native borrows without the
// original source Product.

#![cfg(all(
    any(target_os = "linux", target_os = "macos", target_os = "windows"),
    any(target_arch = "x86_64", target_arch = "aarch64"),
))]

mod address_forwarding;
mod nested_references;
#[path = "../../support/project.rs"]
mod project;
mod qualifications;
mod source_obligations;
mod subslice_indexing;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::process::{Command, Output, Stdio};

const UNSAFE: &str = "use {omega}/language/core/memory/unsafe.omg as native;";
const READ: &str = "RawMemoryRead";
const WRITE: &str = "RawMemoryWrite";
const UPGRADE: &str = "BorrowMutabilityUpgrade";

fn host_profile() -> &'static str {
    target::TargetProfile::host().target_name()
}

// Owns the staged temporary directory containing `build.omg`, `main.omg`, and
// any emitted artifacts for one test invocation.
struct Program(TemporaryDirectory);

impl Program {
    fn new(body: &str, grants: &[&str]) -> Self {
        let enabled = grants
            .iter()
            .map(|atom| format!("    Build::enable_unsafe::<|native|::{atom}>(plan);\n"))
            .collect::<String>();
        let target = host_profile();
        let build_import = if grants.is_empty() {
            ""
        } else {
            "use {omega}/language/core/memory/unsafe.omg as native;\n"
        };
        let build = format!(
            r#"{build_import}use main.omg as app;
machine build(plan: @mutable BuildPlan) {{
    plan.product = BuildProduct::Application {{ name: "native_borrows" }};
{enabled}    Build::bind(plan, {target}::ProgramEntry, |app|::main);
}}"#
        );
        let source = if body.contains("|native|::") {
            format!("{UNSAFE}\n{body}")
        } else {
            body.to_owned()
        };
        Self(project::stage(
            "typed-native-borrow",
            &[("build.omg", &build), ("main.omg", &source)],
        ))
    }

    fn command(&self, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
        command
            .args(arguments)
            .current_dir(self.0.path())
            .env(
                "OMEGA_LIBRARY_ROOT",
                support::repository_root().join("source/library"),
            )
            .stdin(Stdio::null());
        command
    }

    fn check(&self) -> Output {
        self.command(&["--check", "--target", host_profile(), "build.omg"])
            .output()
            .unwrap()
    }

    fn interpreted(&self) -> Output {
        self.command(&["run", "build.omg"]).output().unwrap()
    }

    fn assert_psi_returns(&self) {
        let interpreted = self.interpreted();
        assert!(interpreted.status.success(), "{}", report(&interpreted));
        let stderr = String::from_utf8_lossy(&interpreted.stderr);
        let non_warning_stderr = stderr.lines().any(|line| {
            !line.is_empty() && !line.starts_with("warning:") && !line.starts_with("    at ")
        });
        assert!(
            interpreted.stdout.is_empty() && !non_warning_stderr,
            "{}",
            report(&interpreted)
        );
    }

    fn assert_native_returns(&self) {
        let result = project::build_and_run_command(&mut self.command(&["build", "build.omg"]));
        assert!(
            result.compiler.status.success(),
            "{}",
            report(&result.compiler)
        );
        let native = result.execution.expect("built the executable");
        assert_eq!(native.status.code(), Some(0), "{native:?}");
        assert!(
            native.stdout.is_empty() && native.stderr.is_empty(),
            "{native:?}"
        );
    }
}

fn report(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

const ADDRESSED_BYTES: &str = r#"
machine read_byte(location: address) -> u8 {
    let byte: @u8 = |native|::borrow_at::<u8>(location);
    $byte
}
machine store_byte(location: address) {
    let byte: @mutable u8 = |native|::borrow_mutable_at::<u8>(location);
    $byte = 71u8;
}
machine main() crashes? Trap {
    mutable owned: u8 = 19u8;
    let location: address = address_of(@owned);
    let before: u8 = read_byte(location);
    store_byte(location);
    let after: u8 = read_byte(location);
    transition before == 19u8 && after == 71u8 && owned == 71u8 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

const UPGRADED_BYTE: &str = r#"
machine unused_reader(location: address) -> u8 {
    let native_byte: @u8 = |native|::borrow_at::<u8>(location);
    $native_byte
}
machine change(byte: @u8) {
    let writable: @mutable u8 = |native|::upgrade_mutability::<u8>(byte);
    $writable = 31u8;
}
machine main() crashes? Trap {
    mutable owned: u8 = 17u8;
    change(@owned);
    transition owned == 31u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

#[test]
fn a_mutable_native_borrow_can_replace_its_whole_pointee() {
    let body = r#"
data Pair { tag: u8; value: u64 }
machine reset(location: address) {
    let destination: @mutable TYPE = |native|::borrow_mutable_at::<TYPE>(location);
    $destination = NEW;
}
machine main() crashes? Trap {
    mutable value: TYPE = OLD;
    reset(address_of(@value));
    transition MATCH { true -> {}, false -> wrong() }
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    for (value_type, original, replacement, verify) in [
        (
            "Pair",
            "Pair { tag: 5u8, value: 7u64 }",
            "Pair { tag: 17u8, value: 383u64 }",
            "value.tag == 17u8 && value.value == 383u64",
        ),
        (
            "[u8; 2]",
            "[5u8, 7u8]",
            "[17u8, 31u8]",
            "value[0u64] == 17u8 && value[1u64] == 31u8",
        ),
    ] {
        let source = body
            .replace("TYPE", value_type)
            .replace("OLD", original)
            .replace("NEW", replacement)
            .replace("MATCH", verify);
        Program::new(&source, &[READ, WRITE]).assert_native_returns();

        let shared = source
            .replace("@mutable ", "@")
            .replace("borrow_mutable_at", "borrow_at");
        let refused = Program::new(&shared, &[READ]).check();
        let diagnostic = report(&refused);
        assert!(
            !refused.status.success() && diagnostic.contains("shared access only"),
            "{diagnostic}"
        );
    }
}

#[test]
fn native_references_read_and_write_an_owned_byte_at_its_exposed_address() {
    Program::new(ADDRESSED_BYTES, &[READ, WRITE]).assert_native_returns();
}

#[test]
fn a_foreign_address_lends_the_c_runtimes_thread_local_error_slot() {
    let build = include_str!("../../fixtures/borrows/run/foreign_error_slot/build.omg");
    let source = include_str!("../../fixtures/borrows/run/foreign_error_slot/main.omg");
    let program = Program(project::stage(
        "foreign-error-slot",
        &[("build.omg", build), ("main.omg", source)],
    ));
    program.assert_native_returns();

    let denied = build.replace("Build::enable_unsafe::<|trust|::RawMemoryWrite>(plan);", "");
    project::write(program.0.path(), &[("build.omg", &denied)]);
    let checked = program.check();
    let diagnostic = report(&checked);
    assert!(!checked.status.success(), "{diagnostic}");
    for expected in ["RawMemoryWrite", "borrow_mutable_at", "set_error"] {
        assert!(diagnostic.contains(expected), "{diagnostic}");
    }
}

#[test]
fn an_upgrade_reborrows_the_same_owned_byte_natively_and_in_psi() {
    let program = Program::new(UPGRADED_BYTE, &[UPGRADE]);
    program.assert_native_returns();
    program.assert_psi_returns();
}

fn reading_address(binding: &str, operation: &str) -> String {
    format!(
        r#"
machine inspect(location: address) -> u8 {{
    let byte: {binding} = |native|::{operation}::<u8>(location);
    $byte
}}
machine main() crashes? Trap {{
    mutable owned: u8 = 45u8;
    match inspect(address_of(@owned)) == 45u8 {{ true -> done(), false -> wrong() }};
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"#
    )
}

#[test]
fn each_address_operation_is_refused_before_interpreted_entry() {
    for (binding, operation, grants) in [
        ("@u8", "borrow_at", &[READ][..]),
        ("@mutable u8", "borrow_mutable_at", &[READ, WRITE][..]),
    ] {
        let source = reading_address(binding, operation);
        let program = Program::new(&source, grants);
        let checked = program.check();
        assert!(checked.status.success(), "{}", report(&checked));
        let refused = program.interpreted();
        assert_eq!(refused.status.code(), Some(200), "{}", report(&refused));
        assert!(refused.stdout.is_empty(), "{}", report(&refused));
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(
            stderr.contains("Psi: UNAVAILABLE (")
                && stderr.contains("NativeAddressBorrow")
                && stderr.contains(operation),
            "{operation} was not refused before guest effects: {stderr}"
        );
    }
}

#[test]
fn the_product_enables_every_atom_reached_by_its_native_operations() {
    let mutable_address = reading_address("@mutable u8", "borrow_mutable_at");
    for (source, grants, missing) in [
        (mutable_address.as_str(), &[READ][..], WRITE),
        (mutable_address.as_str(), &[WRITE][..], READ),
        (UPGRADED_BYTE, &[][..], UPGRADE),
    ] {
        let refused = Program::new(source, grants).check();
        let message = report(&refused);
        assert!(!refused.status.success(), "{message}");
        assert!(
            message.contains(&format!("did not enable Unsafe + {missing}")),
            "{message}"
        );
    }
}

#[test]
fn an_address_traced_to_a_local_cannot_promise_the_callers_lifetime() {
    let wrapper = r#"
machine choose<'out>(location: address) -> @'out u8 {
    |native|::borrow_at::<u8>(location)
}
"#;
    let address = [
        wrapper,
        r#"
machine main() crashes? Trap {
    let local: u8 = 29u8;
    let byte: @u8 = choose(address_of(@local));
    transition $byte == 29u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    ]
    .concat();
    Program::new(&address, &[READ]).assert_native_returns();
    let source = r#"
machine stale<'out>() -> @'out u8 {
    let local: u8 = 29u8;
    let location: address = address_of(@local);
    |native|::borrow_at::<u8>(location)
}
machine main() {
    let dangling: @u8 = stale();
    let read: u8 = $dangling;
}
"#;
    // Check only. Executing a program that has escaped local storage would
    // violate the caller's lifetime premise.
    let forwarded = [
        wrapper,
        &source.replace("|native|::borrow_at::<u8>(location)", "choose(location)"),
    ]
    .concat();
    for candidate in [source, &forwarded] {
        let refused = Program::new(candidate, &[READ]).check();
        let diagnostic = report(&refused);
        assert!(!refused.status.success(), "{diagnostic}");
        assert!(
            diagnostic.contains("outlive its local backing storage"),
            "{diagnostic}"
        );
        assert!(!diagnostic.contains("not supported yet"), "{diagnostic}");
    }
}

#[test]
fn upgrading_a_borrow_cannot_extend_its_input_lifetime() {
    let source = r#"
machine extend<'out>(input: @u8) -> @'out mutable u8 {
    |native|::upgrade_mutability::<u8>(input)
}
machine main() {
    mutable local: u8 = 0u8;
    let view: @mutable u8 = extend(@local);
    $view = 1u8;
}
"#;
    let refused = Program::new(source, &[UPGRADE]).check();
    assert_loan_refusal(&refused);
}

#[test]
fn a_known_shared_borrow_cannot_be_used_during_an_exclusive_loan() {
    for (formation, grants) in [
        (
            "|native|::borrow_mutable_at::<u8>(location)",
            &[READ, WRITE][..],
        ),
        ("|native|::upgrade_mutability::<u8>(shared)", &[UPGRADE][..]),
    ] {
        let source = format!(
            r#"
machine main() {{
    mutable owned: u8 = 17u8;
    let location: address = address_of(@owned);
    let shared: @u8 = @owned;
    let exclusive: @mutable u8 = {formation};
    let read: u8 = $shared;
    $exclusive = read;
}}"#
        );
        let refused = Program::new(&source, grants).check();
        assert_loan_refusal(&refused);
    }
}

fn assert_loan_refusal(output: &Output) {
    let message = report(output);
    assert!(!output.status.success(), "{message}");
    let diagnostic = message.to_ascii_lowercase();
    assert!(
        [
            "lifetime",
            "outlive",
            "loan",
            "escapes",
            "conflict",
            "a borrow uses one place as both mutable and read-only"
        ]
        .iter()
        .any(|reason| diagnostic.contains(reason)),
        "{message}"
    );
}

#[test]
fn a_write_through_an_upgrade_updates_only_its_referents_facts() {
    let source = r#"
data Pair { changed: u8; untouched: u8; }
machine restore(pair: @mutable Pair)
requires pair.changed == 0u8 && pair.untouched == 7u8
ensures pair.changed == 0u8 && pair.untouched == 7u8
{
    let view: @mutable u8 = |native|::upgrade_mutability::<u8>(@pair.changed);
    $view = 1u8;
    $view = 0u8;
}
machine main() {
    mutable pair: Pair = Pair { changed: 0u8, untouched: 7u8 };
    restore(@mutable pair);
}
"#;
    let restored = Program::new(source, &[UPGRADE]).check();
    assert!(restored.status.success(), "{}", report(&restored));
    let changed = source.replace("    $view = 0u8;", "");
    let refused = Program::new(&changed, &[UPGRADE]).check();
    let message = report(&refused);
    assert!(!refused.status.success(), "{message}");
    assert!(
        message.contains("cannot prove ensures") && message.contains("restore"),
        "{message}"
    );
    let disjoint = changed.replace(
        "ensures pair.changed == 0u8 && pair.untouched == 7u8",
        "ensures pair.untouched == 7u8",
    );
    let retained = Program::new(&disjoint, &[UPGRADE]).check();
    assert!(retained.status.success(), "{}", report(&retained));
}

#[test]
fn native_slice_borrows_preserve_length_and_indexed_storage() {
    let source = include_str!("../../fixtures/borrows/run/native_slice/main.omg");
    Program::new(source, &[READ, WRITE]).assert_native_returns();

    let refused = Program::new(source, &[READ]).check();
    assert!(!refused.status.success(), "{}", report(&refused));
    assert!(report(&refused).contains(WRITE), "{}", report(&refused));
}

#[test]
fn native_borrows_preserve_a_records_layout_and_field_width() {
    let source = r#"
data Counter { first: u8; count: u32; last: u8; }
machine update(location: address) {
    let counter: @mutable Counter = |native|::borrow_mutable_at::<Counter>(location);
    counter.count = 65793u32;
}
machine read(location: address) -> u32 {
    let counter: @Counter = |native|::borrow_at::<Counter>(location);
    counter.count
}
machine main() crashes? Trap {
    mutable owned: Counter = Counter { first: 11u8, count: 35u32, last: 91u8 };
    let location: address = address_of(@owned);
    update(location);
    match read(location) == 65793u32 && owned.count == 65793u32
        && owned.first == 11u8 && owned.last == 91u8 {
        true -> done(), false -> wrong()
    };
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    Program::new(source, &[READ, WRITE]).assert_native_returns();
}

#[test]
fn every_build_and_dependency_edge_must_admit_a_reachable_upgrade() {
    let editor = r#"use {renderer}/main.omg as renderer;
machine main() {
    mutable value: u8 = 17u8;
    |renderer|::change(@value);
}"#;
    let renderer = r#"use {memory}/main.omg as memory;
public machine change(byte: @u8) { |memory|::change(byte); }"#;
    let memory = format!(
        r#"{UNSAFE}
public machine change(byte: @u8) {{
    let writable: @mutable u8 = |native|::upgrade_mutability::<u8>(byte);
    $writable = 31u8;
}}"#
    );
    let program = Program(project::stage(
        "transitive-native-borrow",
        &[
            ("main.omg", editor),
            ("renderer/main.omg", renderer),
            ("renderer/memory/main.omg", &memory),
        ],
    ));

    for (withholding_build, closed_edge_to, refusal) in [
        (None, None, None),
        (Some("editor"), None, Some("root Product did not enable")),
        (
            Some("renderer"),
            None,
            Some("dependency `renderer` did not enable"),
        ),
        (
            Some("memory"),
            None,
            Some("dependency `memory` did not enable"),
        ),
        (
            None,
            Some("renderer"),
            Some("edge `renderer` did not admit"),
        ),
        (None, Some("memory"), Some("edge `memory` did not admit")),
    ] {
        for (file, name, child) in [
            ("build.omg", "editor", Some("renderer")),
            ("renderer/build.omg", "renderer", Some("memory")),
            ("renderer/memory/build.omg", "memory", None),
        ] {
            let source = chain_build(name, child, withholding_build != Some(name), closed_edge_to);
            project::write(program.0.path(), &[(file, &source)]);
        }
        let checked = program.check();
        let message = report(&checked);
        match refusal {
            None => assert!(checked.status.success(), "{message}"),
            Some(reason) => {
                assert!(!checked.status.success(), "{message}");
                assert!(
                    message.contains(reason)
                        && message.contains("Unsafe + BorrowMutabilityUpgrade")
                        && message.contains("dependency path: editor -> renderer -> memory")
                        && message.contains(
                            "call path: main.omg::main -> main.omg::change -> main.omg::change"
                        )
                        && message.contains("operation: |unsafe|::upgrade_mutability"),
                    "{message}"
                );
            }
        }
    }
}

fn chain_build(
    name: &str,
    child: Option<&str>,
    enabled: bool,
    closed_edge_to: Option<&str>,
) -> String {
    let mut imports = format!("{UNSAFE}\n");
    let mut body = String::new();
    if name == "editor" {
        imports.push_str("use main.omg as app;\n");
        body.push_str("plan.product = BuildProduct::Application { name: \"editor\" };\n");
    } else {
        body.push_str(&format!(
            "plan.product = BuildProduct::Package {{ name: \"{name}\" }};\n"
        ));
    }
    if enabled {
        body.push_str("Build::enable_unsafe::<|native|::BorrowMutabilityUpgrade>(plan);\n");
    }
    if let Some(child) = child {
        imports.push_str("use {omega}/build/dependency.omg as dependency;\n");
        body.push_str(&format!(r#"let request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{child}" }});
"#));
        if closed_edge_to == Some(child) {
            body.push_str("_ = Build::dependency(plan, request);\n");
        } else {
            body.push_str(r#"let allowed: [BoundaryServiceReference; 1] = [Build::service::<|native|::BorrowMutabilityUpgrade>(plan)];
_ = |dependency|::add(plan, request, @allowed[..]);
"#);
        }
    }
    if name == "editor" {
        body.push_str(&format!(
            "Build::bind(plan, {}::ProgramEntry, |app|::main);\n",
            host_profile()
        ));
    }
    format!("{imports}machine build(plan: @mutable BuildPlan) {{\n{body}}}\n")
}

#[test]
fn initialized_native_record_fields_and_array_elements_are_readable() {
    let source = r#"
data Table { tag: u8; pointer: address }
machine field(location: address) -> address {
    let table: @Table = |native|::borrow_at::<Table>(location);
    table.pointer
}
machine element(location: address) -> u64 {
    let array: @[u64; 2] = |native|::borrow_at::<[u64; 2]>(location);
    array[1u64]
}
machine main() crashes? Trap {
    let values: [u64; 2] = [19u64, 31u64];
    let raw: address = address_of(@values);
    let table: Table = Table { tag: 3u8, pointer: raw };
    match element(field(address_of(@table))) == 31u64 { true -> {}, false -> wrong() };
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    Program::new(source, &[READ]).assert_native_returns();
}

#[test]
fn a_native_pointer_cell_can_be_read_and_retargeted() {
    let source = r#"
machine load(location: address) -> u8 {
    let pointer: @address = |native|::borrow_at::<address>(location);
    let value: @u8 = |native|::borrow_at::<u8>($pointer);
    $value
}
machine retarget(location: address, destination: address) {
    let pointer: @mutable address = |native|::borrow_mutable_at::<address>(location);
    $pointer = destination;
}
machine main() crashes? Trap {
    let first: u8 = 19u8;
    let second: u8 = 31u8;
    mutable pointer: address = address_of(@first);
    let before: u8 = load(address_of(@pointer));
    retarget(address_of(@pointer), address_of(@second));
    let after: u8 = load(address_of(@pointer));
    transition before == 19u8 && after == 31u8 && first == 19u8 && second == 31u8 {
        true -> {}, false -> wrong()
    }
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    Program::new(source, &[READ, WRITE]).assert_native_returns();
    let shared = source.replace(
        "let pointer: @mutable address = |native|::borrow_mutable_at",
        "let pointer: @address = |native|::borrow_at",
    );
    let output = Program::new(&shared, &[READ]).check();
    let message = report(&output);
    assert!(
        !output.status.success() && message.contains("grants shared access only"),
        "{message}"
    );
}

#[test]
fn a_derived_address_writes_only_the_middle_byte_of_an_owned_array() {
    let source = r#"
machine change(base: address) crashes? Trap {
    transition base <= 9223372036854775807 { true -> store(base), false -> wrong() }
    machine store(base: address)
    requires base <= 9223372036854775807
    {
        let middle: address = base + 1u64;
        let byte: @mutable u8 = |native|::borrow_mutable_at::<u8>(middle);
        $byte = 83u8;
    }
    machine wrong() crashes? Trap { crash Trap; }
}
machine main() crashes? Trap {
    mutable bytes: [u8; 3] = [11u8, 23u8, 47u8];
    change(address_of(@bytes[0u64]));
    transition bytes[0u64] == 11u8 && bytes[1u64] == 83u8 && bytes[2u64] == 47u8 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    Program::new(source, &[READ, WRITE]).assert_native_returns();
}

#[test]
fn equal_opaque_address_operands_cannot_form_overlapping_incompatible_loans() {
    let source = r#"
machine overlap(location: address) {
    let shared: @u8 = |native|::borrow_at::<u8>(location);
    let exclusive: @mutable u8 = |native|::borrow_mutable_at::<u8>(location);
    let read: u8 = $shared;
    $exclusive = read;
}
machine main() {
    mutable byte: u8 = 47u8;
    overlap(address_of(@byte));
}
"#;
    let refused = Program::new(source, &[READ, WRITE]).check();
    assert_loan_refusal(&refused);
}

#[test]
fn a_caller_tracks_changes_made_by_a_helper_through_its_shared_input() {
    for (call, postcondition, provable) in [
        ("set_one(@pair.changed);", "pair.changed == 0u8", false),
        ("set_one(@pair.changed);", "pair.untouched == 7u8", true),
        (
            "_ = read(@pair.changed);",
            "pair.changed == 0u8 && pair.untouched == 7u8",
            true,
        ),
    ] {
        let source = format!(
            r#"
data Pair {{ changed: u8; untouched: u8; }}
machine set_one(byte: @u8) {{
    let writable: @mutable u8 = |native|::upgrade_mutability::<u8>(byte);
    $writable = 1u8;
}}
machine read(byte: @u8) -> u8 {{ $byte }}
machine observe(pair: @Pair)
requires pair.changed == 0u8 && pair.untouched == 7u8
ensures {postcondition}
{{
    {call}
}}
machine main() {{
    mutable pair: Pair = Pair {{ changed: 0u8, untouched: 7u8 }};
    observe(@pair);
}}
"#
        );
        let checked = Program::new(&source, &[UPGRADE]).check();
        let message = report(&checked);
        assert_eq!(
            checked.status.success(),
            provable,
            "{call} {postcondition}: {message}"
        );
        if !provable {
            assert!(
                message.contains("cannot prove ensures") && message.contains("observe"),
                "{message}"
            );
        }
    }
}

#[test]
fn trusted_saved_psi_still_needs_source_policy_for_reachable_native_borrows() {
    let writer = r#"
machine main() {
    mutable owned: u8 = 17u8;
    let byte: @mutable u8 = |native|::borrow_mutable_at::<u8>(address_of(@owned));
    $byte = 31u8;
}
"#;
    let dormant = r#"
public machine dormant(location: address) -> u8 {
    let byte: @u8 = |native|::borrow_at::<u8>(location);
    $byte
}
machine main() {}
"#;
    for (source, grants, withheld) in [
        (
            writer,
            &[READ, WRITE][..],
            Some("borrow_mutable_at (Unsafe + RawMemoryRead + RawMemoryWrite)"),
        ),
        (
            UPGRADED_BYTE,
            &[UPGRADE][..],
            Some("upgrade_mutability (Unsafe + BorrowMutabilityUpgrade)"),
        ),
        (dormant, &[][..], None),
    ] {
        let producer = Program::new(source, grants);
        let published = producer
            .command(&[
                "--emit-psi",
                "program.psi",
                "--target",
                host_profile(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(published.status.success(), "{}", report(&published));

        let bytes = fs::read(producer.0.path().join("program.psi")).unwrap();
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        let manifest = artifact.manifest().identity().to_string();
        let consumer = TemporaryDirectory::create("saved-native-borrow-consumer", false).unwrap();
        fs::write(consumer.path().join("program.psi"), &bytes).unwrap();
        let built = producer
            .command(&[
                "--trusted-artifact",
                &manifest,
                "--target",
                host_profile(),
                "--build-dir",
                "output",
                "program.psi",
            ])
            .env("OMEGA_LIBRARY_ROOT", consumer.path().join("absent-library"))
            .current_dir(consumer.path())
            .output()
            .unwrap();
        let message = report(&built);
        let image = consumer
            .path()
            .join("output")
            .join(format!("omega-program{}", std::env::consts::EXE_SUFFIX));
        if let Some(withheld) = withheld {
            assert!(!built.status.success(), "{message}");
            assert!(
                message.contains(&format!(
                    "saved Psi has no source Build policy for {withheld} in "
                )) && message.contains("build the original source Product"),
                "{message}"
            );
            assert!(!image.exists());
        } else {
            assert!(built.status.success(), "{message}");
            let ran = Command::new(image).stdin(Stdio::null()).output().unwrap();
            assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        }
    }
}

#[test]
fn a_callers_value_facts_follow_an_address_passed_to_a_native_writer() {
    let write_field = "store(address_of(@pair.changed));";
    for (action, postcondition, provable) in [
        (write_field, "pair.changed == 0u8", false),
        (
            "let temporary: @u8 = @pair.changed;\n    let location: address = address_of(temporary);\n    store(location);",
            "pair.changed == 0u8",
            false,
        ),
        (
            "store_next(address_of(@pair.cells[0u64]));",
            "pair.cells[1u64] == 23u8",
            false,
        ),
        (write_field, "$independent == 7u8", true),
        (
            "_ = load(address_of(@pair.changed));",
            "pair.changed == 0u8 && $independent == 7u8",
            true,
        ),
    ] {
        let source = format!(
            r#"
data Pair {{ changed: u8; cells: [u8; 2]; }}
machine store(location: address) {{
    let view: @mutable u8 = |native|::borrow_mutable_at::<u8>(location);
    $view = 1u8;
}}
machine load(location: address) -> u8 {{
    let view: @u8 = |native|::borrow_at::<u8>(location);
    $view
}}
machine store_next(base: address) {{
    transition base <= 9223372036854775807 {{ true -> inside(base), false -> done() }}
    machine inside(base: address)
    requires base <= 9223372036854775807
    {{
        store(base + 1u64);
    }}
    machine done() {{}}
}}
machine observe(pair: @mutable Pair, independent: @u8)
requires pair.changed == 0u8 && pair.cells[1u64] == 23u8 && $independent == 7u8
ensures {postcondition}
{{
    {action}
}}
machine main() {{
    mutable pair: Pair = Pair {{ changed: 0u8, cells: [11u8, 23u8] }};
    let independent: u8 = 7u8;
    observe(@mutable pair, @independent);
}}
"#
        );
        let checked = Program::new(&source, &[READ, WRITE]).check();
        let message = report(&checked);
        assert_eq!(
            checked.status.success(),
            provable,
            "{action} {postcondition}: {message}"
        );
        if !provable {
            assert!(
                message.contains("cannot prove ensures") && message.contains("observe"),
                "{message}"
            );
        }
    }
}

#[test]
fn upgrading_a_bounded_window_preserves_its_extent_offset_and_owner() {
    assert_upgraded_window("u8", 71, 83);
}

#[test]
fn upgrading_a_word_window_preserves_its_elements_and_stride() {
    assert_upgraded_window("u32", 65538, 131075);
}

fn assert_upgraded_window(element: &str, first: u32, second: u32) {
    for change in [
        format!(
            "let shared: @[{element}] = @items[1..3];\n    let writable: @mutable [{element}] = |native|::upgrade_mutability::<[{element}]>(shared);\n    mark(writable);"
        ),
        String::from("forward(@items[1..3]);"),
        format!(
            "let writable: @mutable [{element}] = upgraded(@items[1..3]);\n    mark(writable);"
        ),
    ] {
        let source = upgraded_window_source(element, first, second, &change);
        let program = Program::new(&source, &[UPGRADE]);
        program.assert_native_returns();
        program.assert_psi_returns();
    }
}

fn upgraded_window_source(element: &str, first: u32, second: u32, change: &str) -> String {
    format!(
        r#"
machine upgraded(shared: @[{element}]) -> @mutable [{element}] {{
    |native|::upgrade_mutability::<[{element}]>(shared)
}}
machine forward(shared: @[{element}]) crashes? Trap {{
    let writable: @mutable [{element}] = |native|::upgrade_mutability::<[{element}]>(shared);
    mark(writable);
}}
machine mark(window: @mutable [{element}]) crashes? Trap {{
    transition window.length == 2u64 {{ true -> store(window), false -> wrong() }}
    machine store(window: @mutable [{element}])
    requires window.length == 2u64
    {{
        window[0u64] = {first}{element};
        window[1u64] = {second}{element};
    }}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
machine main() crashes? Trap {{
    mutable items: [{element}; 4] = [11{element}, 23{element}, 47{element}, 59{element}];
    {change}
    transition items[0u64] == 11{element} && items[1u64] == {first}{element}
        && items[2u64] == {second}{element} && items[3u64] == 59{element} {{
        true -> done(), false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}
"#
    )
}

#[test]
fn a_runtime_selected_writer_can_upgrade_its_callers_window() {
    for (element, first, second) in [("u8", 71, 83), ("u32", 65538, 131075)] {
        let source = upgraded_window_source(element, first, second, "invoke edit(@items[1..3]);").replace(
            "machine main() crashes? Trap {",
            "machine main() crashes? Trap { run(forward); }\nmachine run(edit: Edit) crashes? Trap {",
        );
        let source = format!(
            "data Edit = machine(window: @[{element}]) reaches |native|::BorrowMutabilityUpgrade crashes? Trap;\n{source}"
        );
        let program = Program::new(&source, &[UPGRADE]);
        program.assert_native_returns();
        program.assert_psi_returns();
        let alias = source.replace(
            "invoke edit(@items[1..3]);",
            &format!(
                "let held: @[{element}] = @items[1..3]; invoke edit(@items[1..3]); observe(held);"
            ),
        ) + &format!("\nmachine observe(input: @[{element}]) {{}}\n");
        let output = Program::new(&alias, &[UPGRADE]).check();
        let diagnostic = report(&output);
        assert!(
            !output.status.success() && diagnostic.contains("conflicting reference remains live"),
            "{diagnostic}"
        );
    }
}

#[test]
fn a_helper_upgrading_a_window_excludes_other_loans_and_invalidates_written_values() {
    for (element, first, second) in [("u8", 71, 83), ("u32", 65538, 131075)] {
        let stale =
            upgraded_window_source(
                element,
                first,
                second,
                "forward(@items[1..3]); old(items[1u64]);",
            ) + &format!("\nmachine old(input: {element}) requires input == 23{element} {{}}\n");
        let overlap = upgraded_window_source(
            element,
            first,
            second,
            &format!(
                "let held: @[{element}] = @items[1..3]; forward(@items[1..3]); observe(held);"
            ),
        ) + &format!("\nmachine observe(input: @[{element}]) {{}}\n");
        for (source, expected) in [
            (stale, "cannot prove requires contract for call old"),
            (overlap, "conflicting reference remains live"),
        ] {
            let output = Program::new(&source, &[UPGRADE]).check();
            let diagnostic = report(&output);
            assert!(
                !output.status.success() && diagnostic.contains(expected),
                "{element}: {diagnostic}"
            );
        }
    }
}

#[test]
fn a_shared_callee_reports_the_origin_even_when_the_other_call_path_is_longer() {
    let source = r#"
machine leaf(location: address) -> u8 {
    let byte: @u8 = |native|::borrow_at::<u8>(location);
    $byte
}
machine indirect(location: address) -> u8 { further(location) }
machine further(location: address) -> u8 { leaf(location) }
machine main() crashes? Trap {
    let value: u8 = 49u8;
    let direct: u8 = leaf(address_of(@value));
    let nested: u8 = indirect(address_of(@value));
    transition direct == nested { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}"#;
    let denied = Program::new(source, &[]).check();
    let message = report(&denied);
    assert!(!denied.status.success(), "{message}");
    for expected in [
        "note: call path: main.omg::main -> main.omg::leaf",
        "note: operation: |unsafe|::borrow_at",
    ] {
        assert!(
            message.lines().any(|line| line.trim() == expected),
            "{message}"
        );
    }
    Program::new(source, &[READ]).assert_native_returns();
}
