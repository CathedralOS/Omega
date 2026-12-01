#[path = "support/project.rs"]
mod project;

use compiler::{Artifact, CompileRequest};
use product_publication::CompletedProduct;
use std::path::Path;
use target::TargetProfile;

#[derive(Clone, Copy)]
enum Product {
    Runtime,
    Native,
}

fn compile(
    project: &Path,
    requested: Product,
) -> Result<CompletedProduct, Vec<diagnostics::Diagnostic>> {
    let profile = TargetProfile::host();
    let product = package_manager::project::open_product(
        &project.join("build.omg"),
        profile,
        true,
        &project.join("build"),
        None,
    )?;
    let stage = product.product_stage(&[profile])?;
    let program = stage.program(profile, Vec::new())?;
    let request = match requested {
        Product::Runtime => CompileRequest::Runtime {
            program,
            entry_memory: &[],
        },
        Product::Native => CompileRequest::Native {
            program,
            entry_memory: &[],
        },
    };
    let compiled = compiler::compile(request, Default::default())
        .map_err(compiler::stage_validators::NativeValidationError::into_diagnostics)?;
    match (requested, compiled.artifact) {
        (Product::Runtime, Artifact::Runtime(product))
        | (Product::Native, Artifact::Native(product)) => Ok(product),
        _ => panic!("unexpected compilation product"),
    }
}

#[test]
fn psi_admission_retains_the_native_borrowed_storage_layouts() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    package_compilation::toolchain_library::configure(&library).unwrap();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "checked_read_geometry" };
    Build::select_provider::<|app|::ReadCell, |app|::Reader>(builder, TARGET);
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("TARGET", TargetProfile::host().target_name());
    let source = "data Cell [copy] { prefix: u32; word: u32; suffix: u32; }
public boundary trait ReadCell {
    machine word(cell: @Cell) -> u32 reaches none;
}
Reader satisfies ReadCell {
    machine word(cell: @Cell) -> u32 { cell.word }
}
machine main() crashes Trap {
    let cell: Cell = Cell { prefix: 7, word: 11, suffix: 13 };
    let value: u32 = ReadCell::word(@cell);
    transition value == 11 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() { crash Trap; }
}
";
    let scratch = project::stage(
        "psi-runtime-borrowed-layout",
        &[("main.omg", source), ("build.omg", &build)],
    );
    let project = scratch.path();
    let psi = compile(project, Product::Runtime);
    let native = compile(project, Product::Native);

    for command in ["run", "build"] {
        let execution = project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .args([command, "build.omg"])
                .current_dir(project)
                .env("OMEGA_LIBRARY_ROOT", &library),
        );

        let report = String::from_utf8_lossy(&execution.stderr);
        assert!(execution.status.success(), "{report}");
    }

    let unbound = build
        .lines()
        .filter(|line| !line.contains("Build::select_provider"))
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(project.join("build.omg"), unbound).expect("staged missing provider");
    let refused = compile(project, Product::Runtime);
    drop(scratch);

    let psi = psi.expect("admit the checked provider and its runtime geometry");
    let native = native.expect("realize the same admitted provider");
    let psi_layouts = psi
        .runtime_provisions()
        .expect("Psi runtime provisions")
        .borrowed_storage_layouts();
    let native_layouts = native
        .runtime_provisions()
        .expect("native runtime provisions")
        .borrowed_storage_layouts();
    assert_eq!(psi_layouts, native_layouts);
    let record = psi_layouts
        .iter()
        .find(|layout| layout.byte_size == 12 && layout.alignment == 4)
        .expect("borrowed Cell geometry");
    let offsets: Vec<_> = record
        .fields()
        .iter()
        .map(|field| field.byte_offset)
        .collect();
    assert_eq!(offsets, [0, 4, 8]);

    // Preserve the type ID, field paths, size and alignment, but reverse the
    // outer field offsets. The forged table has a valid canonical encoding.
    let wrong_record = runtime_abi::NativeBorrowedStorageLayout::new(
        record.structural_type,
        record.byte_size,
        record.alignment,
        record.fields().iter().map(|field| {
            (
                record.field_path(field).collect(),
                record.field_repetitions(field).to_vec(),
                8 - field.byte_offset,
                field.logical_scalar,
                field.stored_scalar,
            )
        }),
        [],
        [],
    );
    let mut changed = native_layouts.to_vec();
    let slot = changed
        .iter_mut()
        .find(|row| row.structural_type == record.structural_type)
        .unwrap();
    *slot = wrong_record;
    let changed = runtime_abi::NativeBorrowedStorageLayouts::seal(changed).unwrap();
    let admitted = psi.runtime_provisions().unwrap().host_provisions();
    assert_eq!(
        admitted.require_borrowed_storage_layouts(&changed),
        Err("borrowed storage geometry differs from the admitted runtime input"),
    );

    let Err(refusal) = refused else {
        panic!("a missing provider must prevent runtime admission");
    };
    let mut diagnostic = String::new();
    diagnostics::write_diagnostics(&mut diagnostic, &refusal).unwrap();
    assert!(
        diagnostic.contains("boundary requirement `ReadCell::word` has no provider"),
        "{diagnostic}"
    );
}

#[test]
fn an_entryless_package_checks_the_firmware_table_recast_against_its_policy() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let tables =
        std::fs::read_to_string(library.join("system/targets/uefi_x86_64/tables.omg")).unwrap();
    let build = r#"use main.omg;
machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "table_views" }; }"#;
    let scratch = project::stage(
        "review-table-view",
        &[("build.omg", build), ("tables.omg", &tables)],
    );
    let write = |width| {
        std::fs::write(
            scratch.path().join("main.omg"),
            format!(
                r#"use tables.omg;
public machine inspect(table: @|tables|::EfiSystemTable) -> u8 {{
    let bytes: @[u8; {width}] = table as @[u8; {width}];
    bytes[0]
}}"#
            ),
        )
        .unwrap();
    };
    let run = |args: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(scratch.path())
            .env("OMEGA_LIBRARY_ROOT", &library)
            .args(args)
            .output()
            .unwrap()
    };
    let audit = [
        "packages",
        "audit",
        "--offline",
        "--target",
        "windows_x86_64",
    ];

    write(120);
    let valid = run(&audit);
    let report = String::from_utf8_lossy(&valid.stdout);
    assert!(
        valid.status.success() && report.contains("fresh-analysis complete"),
        "{report}"
    );
    let emitted = run(&[
        "--emit-psi",
        "table.psi",
        "--target",
        "windows_x86_64",
        "build.omg",
    ]);
    assert!(
        emitted.status.success(),
        "{}",
        String::from_utf8_lossy(&emitted.stderr)
    );
    let bytes = std::fs::read(scratch.path().join("table.psi")).unwrap();
    let program = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = program.semantic_module();
    let mut layouts = Vec::new();
    for application in &module.layouts.target_layout_applications {
        for plan in &application.realizations {
            assert_eq!(plan.target, "windows_x86_64");
            let policy = module.identities.text(application.policy_identity).unwrap();
            let expected = match plan.storage.byte_size {
                24 => "CAbiPolicy",
                120 => "EfiSystemTableViewLayout",
                size => panic!("unexpected policy {policy} with size {size}"),
            };
            assert!(policy.contains(expected), "{policy}");
            let offsets: Vec<_> = plan
                .fields
                .iter()
                .map(|field| field.storage.byte_offset().unwrap())
                .collect();
            layouts.push((plan.storage.byte_size, plan.storage.byte_alignment, offsets));
        }
    }
    layouts.sort();
    assert_eq!(
        layouts,
        [
            (24, 8, vec![0, 8, 12, 16, 20]),
            (
                120,
                8,
                vec![0, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112]
            ),
        ]
    );

    write(119);
    let invalid = run(&audit);
    let report = String::from_utf8_lossy(&invalid.stdout);
    assert!(!invalid.status.success());
    assert!(
        report.contains("reference formation changes its captured referent type"),
        "{report}"
    );
}

#[test]
fn exclusive_total_storage_views_agree_in_native_and_psi_and_refuse_invalid_cases() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "exclusive_storage_views" };
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("TARGET", target.target_name());
    let valid_source = r#"data Original { value: u32; }
data Viewed { value: u32; }
machine store_write(view: @write Viewed) { view.value = 73; }
machine store_mut(view: @mutable Viewed) {
    let current: u32 = view.value;
    transition current < 100 {
        true -> bump(view, current),
        _ -> done()
    }
    machine bump(target: @mutable Viewed, current: u32) requires current < 100 {
        target.value = current + 5;
    }
    machine done() {}
}
machine overwrite_direct(storage: @write Original) { store_write(storage as @write Viewed); }
machine update_local(storage: @mutable Original) {
    let view: @mutable Viewed = storage as @mutable Viewed;
    store_mut(view);
}
machine main() crashes? Trap {
    let mutable original: Original = Original { value: 0 };
    overwrite_direct(@write original);
    update_local(@mutable original);
    transition original.value == 78 { true -> done(), _ -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage(
        "exclusive-total-storage-views",
        &[("main.omg", valid_source), ("build.omg", &build)],
    );
    let run = |args: &[&str]| {
        project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(scratch.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(args),
        )
    };
    let psi = run(&["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "Psi run failed: {}",
        String::from_utf8_lossy(&psi.stderr)
    );
    let native = project::build_and_run(scratch.path(), &["build.omg"]);
    assert!(
        native.status.success(),
        "native run failed: {}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(psi.stdout, native.stdout);

    let cases = [
        (
            "widen_write_to_mutable",
            r#"data Original { value: u32; }
data Viewed { value: u32; }
machine store(view: @mutable Viewed) { view.value = 73; }
machine overwrite(storage: @write Original) { store(storage as @mutable Viewed); }
machine main() {
    let mutable original: Original = Original { value: 0 };
    overwrite(@write original);
}
"#,
            "grants write-only access only",
        ),
        (
            "non_total_source_requires",
            r#"data NonNeg
requires self.value >= 0,
{ value: i32; }
data Raw { value: u32; }
machine overwrite(storage: @write NonNeg) {
    let view: @write Raw = storage as @write Raw;
    view.value = 1;
}
machine main() {
    let mutable item: NonNeg = NonNeg { value: 0 };
    overwrite(@write item);
}
"#,
            "writable reference view cannot preserve the source's validity",
        ),
        (
            "shared_non_total_target_requires",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine inspect(storage: @Raw) -> i32 {
    let view: @NonNeg = storage as @NonNeg;
    view.value
}
machine main() {
    let raw: Raw = Raw { value: 0 };
    let _x: i32 = inspect(@raw);
}
"#,
            "reference view requires target validity not established by its source bits",
        ),
        (
            "exclusive_non_total_bool_carrier",
            r#"data RawByte { value: u8; }
data Flagged { ok: bool; }
machine overwrite(storage: @mutable RawByte) {
    let view: @mutable Flagged = storage as @mutable Flagged;
    view.ok = true;
}
machine main() {
    let mutable raw: RawByte = RawByte { value: 0 };
    overwrite(@mutable raw);
}
"#,
            "reference view requires target validity not established by its source bits",
        ),
    ];
    for (name, source, expected_fragment) in cases {
        std::fs::write(scratch.path().join("main.omg"), source).unwrap();
        let checked = run(&["--check", "build.omg"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&checked.stdout),
            String::from_utf8_lossy(&checked.stderr),
        );
        assert!(
            !checked.status.success(),
            "case `{name}` unexpectedly passed:\n{report}"
        );
        assert!(
            report.contains(expected_fragment),
            "case `{name}` missing `{expected_fragment}` in:\n{report}"
        );
    }
}

#[test]
fn deferred_establishment_exclusive_storage_views_agree_in_native_and_psi_and_refuse_unestablished_uses()
 {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "deferred_recast_establishment" };
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("TARGET", target.target_name());
    let valid_source = r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }

data PairRaw { a: u32; b: u32; }
data Ordered
requires self.lo <= self.hi,
{ lo: u32; hi: u32; }

machine inspect_non_neg(view: @NonNeg) -> i32 { view.value }
machine check_ordered(view: @Ordered) -> u32 { view.hi - view.lo }

machine establish_mut(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    view.value = 7;
    inspect_non_neg(view)
}

machine establish_write(storage: @write Raw) {
    let view: @write NonNeg = storage as @write NonNeg;
    view.value = 11;
}

machine establish_ordered(storage: @mutable PairRaw) -> u32 {
    let view: @mutable Ordered = storage as @mutable Ordered;
    view.lo = 3;
    let partial_lo: u32 = view.lo;
    view.hi = partial_lo + 6;
    check_ordered(view)
}

machine abandon_untouched(storage: @mutable Raw) {
    let _view: @mutable NonNeg = storage as @mutable NonNeg;
}

machine main() crashes? Trap {
    let mutable raw: Raw = Raw { value: 0xFFFF_FFFFu32 };
    abandon_untouched(@mutable raw);
    let first: i32 = establish_mut(@mutable raw);
    establish_write(@write raw);
    let mutable pair: PairRaw = PairRaw { a: 99, b: 1 };
    let diff: u32 = establish_ordered(@mutable pair);
    transition first == 7 && raw.value == 11 && pair.a == 3 && pair.b == 9 && diff == 6 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage(
        "deferred-recast-establishment",
        &[("main.omg", valid_source), ("build.omg", &build)],
    );
    let run = |args: &[&str]| {
        project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(scratch.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(args),
        )
    };
    let psi = run(&["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "Psi run failed: {}",
        String::from_utf8_lossy(&psi.stderr)
    );
    let native = project::build_and_run(scratch.path(), &["build.omg"]);
    assert!(
        native.status.success(),
        "native run failed: {}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(psi.stdout, native.stdout);

    let invalid_cases = [
        (
            "read_before_establishment",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine read_early(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    view.value
}
machine main() {
    let mutable raw: Raw = Raw { value: 0 };
    let _x: i32 = read_early(@mutable raw);
}
"#,
            "unestablished storage",
        ),
        (
            "call_valid_t_before_establishment",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine inspect(view: @NonNeg) -> i32 { view.value }
machine call_early(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    inspect(view)
}
machine main() {
    let mutable raw: Raw = Raw { value: 0 };
    let _x: i32 = call_early(@mutable raw);
}
"#,
            "unestablished storage",
        ),
        (
            "call_mut_valid_t_before_establishment",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine touch(view: @mutable NonNeg) { view.value = 1; }
machine call_mut_early(storage: @mutable Raw) {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    touch(view);
}
machine main() {
    let mutable raw: Raw = Raw { value: 0 };
    call_mut_early(@mutable raw);
}
"#,
            "unestablished storage",
        ),
        (
            "return_unfinished_reference",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine leak<'s>(storage: @'s mutable Raw) -> @'s mutable NonNeg {
    storage as @mutable NonNeg
}
machine main() {
    let mutable raw: Raw = Raw { value: 0 };
    let _v: @mutable NonNeg = leak(@mutable raw);
}
"#,
            "a captured home has no exact inline region",
        ),
        (
            "write_invalid_value",
            r#"data Raw { value: u32; }
data NonNeg
requires self.value >= 0,
{ value: i32; }
machine write_bad(storage: @mutable Raw) {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    view.value = -1;
}
machine main() {
    let mutable raw: Raw = Raw { value: 0 };
    write_bad(@mutable raw);
}
"#,
            "requires",
        ),
        (
            "read_unwritten_sibling_field",
            r#"data PairRaw { a: u32; b: u32; }
data Ordered
requires self.lo <= self.hi,
{ lo: u32; hi: u32; }
machine read_unwritten(storage: @mutable PairRaw) -> u32 {
    let view: @mutable Ordered = storage as @mutable Ordered;
    view.lo = 3;
    view.hi
}
machine main() {
    let mutable pair: PairRaw = PairRaw { a: 0, b: 0 };
    let _x: u32 = read_unwritten(@mutable pair);
}
"#,
            "unestablished storage",
        ),
        (
            "call_partially_established_ordered",
            r#"data PairRaw { a: u32; b: u32; }
data Ordered
requires self.lo <= self.hi,
{ lo: u32; hi: u32; }
machine check_ordered(view: @Ordered) -> u32 { view.hi - view.lo }
machine call_partial(storage: @mutable PairRaw) -> u32 {
    let view: @mutable Ordered = storage as @mutable Ordered;
    view.lo = 3;
    check_ordered(view)
}
machine main() {
    let mutable pair: PairRaw = PairRaw { a: 0, b: 0 };
    let _x: u32 = call_partial(@mutable pair);
}
"#,
            "unestablished storage",
        ),
    ];
    for (name, source, expected_fragment) in invalid_cases {
        std::fs::write(scratch.path().join("main.omg"), source).unwrap();
        let checked = run(&["--check", "build.omg"]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&checked.stdout),
            String::from_utf8_lossy(&checked.stderr),
        );
        assert!(
            !checked.status.success(),
            "case `{name}` unexpectedly passed:\n{report}"
        );
        assert!(
            report.contains(expected_fragment),
            "case `{name}` missing `{expected_fragment}` in:\n{report}"
        );
    }
}
