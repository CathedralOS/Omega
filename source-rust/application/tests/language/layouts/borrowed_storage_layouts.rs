// We verify that borrowed storage layouts, exclusive storage views, scalar recast restoration, and
// runtime byte-window borrows agree across Psi and native execution while refusing forged layouts,
// invalid bit patterns, and overlapping borrows.

#[path = "../../support/observations.rs"]
mod observations;
use observations::project;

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
machine main() crashes? Trap {
    let cell: Cell = Cell { prefix: 7, word: 11, suffix: 13 };
    let value: u32 = ReadCell::word(@cell);
    transition value == 11 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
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

fn firmware_table_package(width: u64) -> platform_custody::temporary_directory::TemporaryDirectory {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let tables =
        std::fs::read_to_string(library.join("system/firmware/platforms/uefi/x86_64/tables.omg"))
            .unwrap();
    let build = r#"use main.omg;
machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "table_views" }; }"#;
    let scratch = project::stage(
        "review-table-view",
        &[("build.omg", build), ("tables.omg", &tables)],
    );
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
    scratch
}

fn run_firmware_table_package(path: &Path, arguments: &[&str]) -> std::process::Output {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(path)
        .env("OMEGA_LIBRARY_ROOT", library)
        .args(arguments)
        .output()
        .unwrap()
}

#[test]
fn an_entryless_package_checks_the_firmware_table_recast_against_its_policy() {
    let audit = [
        "packages",
        "audit",
        "--offline",
        "--target",
        "windows_x86_64",
    ];

    let valid = run_firmware_table_package(firmware_table_package(120).path(), &audit);
    let report = String::from_utf8_lossy(&valid.stdout);
    assert!(
        valid.status.success() && report.contains("fresh-analysis complete"),
        "{report}"
    );
    let invalid = run_firmware_table_package(firmware_table_package(119).path(), &audit);
    let report = String::from_utf8_lossy(&invalid.stdout);
    assert!(!invalid.status.success());
    assert!(
        report.contains(
            "source and target types are not representation-compatible in machine `inspect`"
        ),
        "{report}"
    );
}

#[test]
fn an_entryless_package_realizes_only_layouts_needed_by_the_recast() {
    let scratch = firmware_table_package(120);
    let emit = &[
        "--emit-psi",
        "table.psi",
        "--target",
        "windows_x86_64",
        "build.omg",
    ];
    let emitted = run_firmware_table_package(scratch.path(), emit);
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
            assert_eq!(plan.target.as_ref(), "windows_x86_64");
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
                vec![0, 24, 32, 36, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112]
            ),
        ]
    );

    let invalid = run_firmware_table_package(firmware_table_package(119).path(), emit);
    let diagnostic = String::from_utf8_lossy(&invalid.stderr);
    assert!(
        !invalid.status.success()
            && diagnostic.contains("source and target types are not representation-compatible"),
        "{diagnostic}"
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
    mutable original: Original = Original { value: 0 };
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
    let run = |arguments: &[&str]| {
        project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(scratch.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(arguments),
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
            "qualified_view_to_unqualified_parameter",
            r#"data Cell { value: u32; }
domain Cell::Marked;
machine store(view: @write Cell) { view.value = 73; }
machine overwrite(cell: @write Cell in Marked) { store(cell as @write Cell in Marked); }
machine main() {
    mutable cell: Cell in Marked = Cell { value: 0 } as +Marked;
    overwrite(@write cell);
}
"#,
            "carries `Cell::Marked` and the parameter it is passed for declares no domain",
        ),
        (
            "widen_write_to_mutable",
            r#"data Original { value: u32; }
data Viewed { value: u32; }
machine store(view: @mutable Viewed) { view.value = 73; }
machine overwrite(storage: @write Original) { store(storage as @mutable Viewed); }
machine main() {
    mutable original: Original = Original { value: 0 };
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
    mutable item: NonNeg = NonNeg { value: 0 };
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
machine observe(storage: @Raw) -> i32 {
    let view: @NonNeg = storage as @NonNeg;
    view.value
}
machine main() {
    let raw: Raw = Raw { value: 0 };
    _ = observe(@raw);
}
"#,
            "reference view requires target validity not established by its source bits",
        ),
        (
            "non_total_target_bool_field",
            r#"data Raw { value: u8; }
data Flag { value: bool8; }
machine overwrite(storage: @mutable Raw) {
    let view: @mutable Flag = storage as @mutable Flag;
    view.value = true;
}
machine main() {
    mutable raw: Raw = Raw { value: 0 };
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
fn scalar_recast_parent_restoration_agrees_in_native_and_psi_and_refuses_invalid_bits() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "recast_parent_restoration" };
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("TARGET", target.target_name());
    let valid_source = r#"public data Pair [copy]
requires self.start >= 0 && self.start <= self.end,
{
    before: u32;
    start: i32;
    end: i32;
    after: u32;
}
machine retain_view<'storage>(view: @'storage mutable u32) -> @'storage mutable u32 { view }
machine restore(view: @mutable u32, replacement: u32)
ensures $view == replacement,
{ $view = 0xFFFFFFFFu32; $view = replacement; }
public machine inspect(pair: @mutable Pair) {
    let replacement: u32 = 0u32;
    let formed: @mutable u32 = @mutable pair.start as @mutable u32;
    let view: @mutable u32 = retain_view(formed);
    restore(view, replacement);
    pair.end = 10;
}
public machine inspect_direct(pair: @mutable Pair) {
    let view: @mutable u32 = @mutable pair.start as @mutable u32;
    $view = 4u32;
    pair.end = 10;
}
machine main() crashes? Trap {
    mutable first: Pair = Pair { before: 0x13579BDF, start: 3, end: 10, after: 0x2468ACE0 };
    inspect(@mutable first);
    mutable second: Pair = Pair { before: 0x13579BDF, start: 5, end: 10, after: 0x2468ACE0 };
    inspect_direct(@mutable second);
    transition first.start == 0 && first.end == 10
        && second.start == 4 && second.end == 10
        && first.before == 0x13579BDF && first.after == 0x2468ACE0
        && second.before == 0x13579BDF && second.after == 0x2468ACE0 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage(
        "scalar-recast-parent-restoration",
        &[("main.omg", valid_source), ("build.omg", &build)],
    );
    let run = |arguments: &[&str]| {
        project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(scratch.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(arguments),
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

    let negative_cases = [
        (
            "sign_bit_overflows_i32_nonneg",
            "0xFFFFFFFFu32",
            "cannot prove requires clause 1 of a data type",
        ),
        (
            "in_range_u32_violates_start_le_end",
            "20u32",
            "cannot prove requires clause 1 of a data type",
        ),
    ];
    for (name, replacement, expected_fragment) in negative_cases {
        let source = format!(
            r#"public data Pair [copy]
requires self.start >= 0 && self.start <= self.end,
{{
    start: i32;
    end: i32;
}}
machine restore(view: @mutable u32, replacement: u32)
ensures $view == replacement,
{{ $view = replacement; }}
public machine inspect(pair: @mutable Pair) {{
    let view: @mutable u32 = @mutable pair.start as @mutable u32;
    restore(view, {replacement});
    pair.end = 10;
}}
machine main() {{
    mutable pair: Pair = Pair {{ start: 3, end: 10 }};
    inspect(@mutable pair);
}}
"#
        );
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
fn deferred_establishment_on_exclusive_storage_cast_agrees_and_enforces_window() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host();
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "deferred_recast_establishment" };
    Build::bind(builder, TARGET::ProgramEntry, |app|::main);
}
"#
    .replace("TARGET", target.target_name());
    let valid_source = r#"data Raw [copy] { value: u32; }
data NonNeg [copy]
requires self.value >= 0,
{ value: i32; }
machine read_nonneg(view: @NonNeg) -> i32 { view.value }
machine establish_and_use(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    view.value = 7;
    read_nonneg(view)
}
machine main() crashes? Trap {
    mutable raw: Raw = Raw { value: 0xFFFFFFFFu32 };
    let observed: i32 = establish_and_use(@mutable raw);
    transition observed == 7 && raw.value == 7u32 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = project::stage(
        "deferred-recast-establishment",
        &[("main.omg", valid_source), ("build.omg", &build)],
    );
    let run = |arguments: &[&str]| {
        project::observe_command(
            std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(scratch.path())
                .env("OMEGA_LIBRARY_ROOT", &library)
                .args(arguments),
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

    let negative_cases = [
        (
            "consume_before_establishment",
            r#"data Raw [copy] { value: u32; }
data NonNeg [copy]
requires self.value >= 0,
{ value: i32; }
machine read_nonneg(view: @NonNeg) -> i32 { view.value }
machine bad_use(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    read_nonneg(view)
}
machine main() {
    mutable raw: Raw = Raw { value: 0xFFFFFFFFu32 };
    _ = bad_use(@mutable raw);
}
"#,
        ),
        (
            "write_negative_value_leaves_window_open",
            r#"data Raw [copy] { value: u32; }
data NonNeg [copy]
requires self.value >= 0,
{ value: i32; }
machine read_nonneg(view: @NonNeg) -> i32 { view.value }
machine bad_write(storage: @mutable Raw) -> i32 {
    let view: @mutable NonNeg = storage as @mutable NonNeg;
    view.value = -1;
    read_nonneg(view)
}
machine main() {
    mutable raw: Raw = Raw { value: 0u32 };
    _ = bad_write(@mutable raw);
}
"#,
        ),
    ];
    for (name, source) in negative_cases {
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
        let (error, note) = report.split_once("note:").unwrap_or_else(|| {
            panic!("case `{name}` must identify both the use and the cast:\n{report}")
        });
        let line_of = |statement| {
            source
                .lines()
                .position(|line| line.contains(statement))
                .unwrap()
                + 1
        };
        assert!(error.contains("unestablished recast target"), "{report}");
        assert!(
            error.contains(&format!("main.omg:{}:", line_of("read_nonneg(view)"))),
            "{report}"
        );
        assert!(
            note.contains(&format!(
                "main.omg:{}:",
                line_of("storage as @mutable NonNeg")
            )),
            "{report}"
        );
    }
}

fn stage_record_window(
    name: &str,
    source: &str,
) -> platform_custody::temporary_directory::TemporaryDirectory {
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "records" }};
    Build::bind(builder, {}::ProgramEntry, |app|::main);
}}"#,
        TargetProfile::host().target_name()
    );
    project::stage(name, &[("build.omg", build.as_str()), ("main.omg", source)])
}

#[test]
fn runtime_record_borrows_require_the_selected_bytes_and_their_alignment() {
    let source = include_str!("../../fixtures/layouts/run/runtime_record_window/main.omg");
    observations::assert_silent_return(
        || stage_record_window("runtime-record-window", source),
        &["build.omg"],
    );
    for (name, program, expected) in [
        (
            "unproved-start",
            source.replace(" && off % 8 == 0", ""),
            "cannot prove operation safety",
        ),
        (
            "unproved-end",
            source.replace("off <= 32", "off <= 40"),
            "cannot prove operation safety",
        ),
        (
            "under-aligned-map",
            source.replace("align: 8", "align: 1"),
            "byte window cannot establish",
        ),
        (
            "misaligned-field",
            source
                .replace("offset: 0", "offset: 1")
                .replace("size_fixed: 48", "size_fixed: 56"),
            "cannot prove operation safety",
        ),
        (
            "short-record",
            source.replace("off + 16]", "off + 15]"),
            "cannot prove operation safety",
        ),
        (
            "conflicting-write",
            source.replace("    entry.pages", "    map.buf[off] = 99;\n    entry.pages"),
            "conflicting reference remains live",
        ),
    ] {
        let scratch = stage_record_window(name, &program);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(!output.status.success(), "{name}: {report}");
        assert!(report.contains(expected), "{name}: {report}");
    }
}

#[test]
fn scalar_references_read_and_write_the_selected_bytes() {
    let source = include_str!("../../fixtures/layouts/run/runtime_record_window/scalar.omg");
    observations::assert_silent_return(
        || stage_record_window("scalar-byte-windows", source),
        &["build.omg"],
    );
    for (label, program, refusal) in [
        (
            "short",
            source.replacen("off + 8]", "off + 7]", 1),
            "cannot prove operation safety",
        ),
        (
            "alignment",
            source.replacen(" && off % 8 == 0", "", 1),
            "cannot prove operation safety",
        ),
        (
            "bounds",
            source.replacen("off <= 40", "off <= 48", 1),
            "cannot prove operation safety",
        ),
        (
            "write-through-lender",
            source.replace("    $word = value;", "    map.buf[off] = 9;\n    $word = value;"),
            "conflicting reference remains live",
        ),
        (
            "invalid-boolean",
            source.replace("let word: @u64 = @map.buf[16..24] as @u64;\n    $word",
                "let word: @bool8 = @map.buf[16..17] as @bool8;\n    transition $word { true -> yes(), false -> no() }\n    machine yes() -> u64 { 1 }\n    machine no() -> u64 { 0 }"),
            "validity",
        ),
    ] {
        let scratch = stage_record_window(label, &program);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(
            !output.status.success() && report.contains(refusal),
            "{label}: {report}"
        );
    }
}

#[test]
fn byte_window_writes_restore_the_enclosing_maps_invariants() {
    let direct = include_str!("../../fixtures/layouts/run/runtime_record_window/mutable.omg");
    let delegated = direct
        .replace("    entry.kind = 7;", "    set_kind(entry);")
        .replace(
            "machine update(",
            "machine set_kind(entry: @mutable Entry) { entry.kind = 7; }\n\nmachine update(",
        );
    let scalar = direct
        .replace("data Entry { kind: u32; pages: u64; }\n", "")
        .replace("@mutable Entry", "@mutable u64")
        .replace("off + 16]", "off + 8]")
        .replace("entry.kind = 7;", "$entry = 7u64;");
    let scalar_call = scalar
        .replace("    $entry = 7u64;", "    set_word(entry);")
        .replace(
            "machine update(",
            "machine set_word(word: @mutable u64) { $word = 7u64; }\n\nmachine update(",
        );
    for (label, source) in [
        ("store", direct),
        ("call", delegated.as_str()),
        ("scalar", scalar.as_str()),
        ("scalar-call", scalar_call.as_str()),
    ] {
        observations::assert_silent_return(
            || stage_record_window(&format!("record-owner-{label}"), source),
            &["build.omg"],
        );
        let protected = source.replace(
            "requires self.stride <= 16",
            "requires self.stride <= 16\nrequires self.buf[0] == 0",
        );
        let scratch = stage_record_window(&format!("record-owner-{label}-overlap"), &protected);
        let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("cannot prove requires clause 2 of a data type in machine `update`"),
            "{report}"
        );
    }
}

#[test]
fn runtime_writes_outside_a_protected_byte_preserve_its_value() {
    let window =
        include_str!("../../fixtures/layouts/run/runtime_record_window/protected_byte.omg");
    let direct = window.replace(
        "let word: @mutable u64 = @mutable map.buf[off..off + 8] as @mutable u64;\n    $word = 0x1200000000000034u64;",
        "map.buf[off] = 0x34;\n    map.buf[off + 7] = 0x12;",
    );
    // A half-open write ending at the protected byte also leaves it intact.
    let before_byte = window
        .replace("buf[8]", "buf[32]")
        .replace("off >= 16 && off <= 40", "off <= 24");
    observations::assert_silent_return(
        || stage_record_window("write-before-protected-byte", &before_byte),
        &["build.omg"],
    );
    assert_ne!(window, direct);
    for (label, source) in [("window", window), ("index", direct.as_str())] {
        observations::assert_silent_return(
            || stage_record_window(&format!("disjoint-{label}"), source),
            &["build.omg"],
        );
        for (reason, invalid) in [
            ("could-overlap", source.replace("off >= 16 && ", "")),
            (
                "already-invalid",
                source.replace(
                    "    requires off >= 16 && off <= 40 && off % 8 == 0 {",
                    "    requires off >= 16 && off <= 40 && off % 8 == 0 {\n    map.buf[8] = 1;",
                ),
            ),
        ] {
            let scratch = stage_record_window(&format!("{reason}-{label}"), &invalid);
            let (output, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
            assert!(!output.status.success(), "{report}");
            assert!(
                report.contains("cannot prove requires clause 1 of a data type in machine `store`"),
                "{report}"
            );
        }
    }
}

#[test]
fn a_live_runtime_view_only_borrows_the_selected_bytes() {
    let source = include_str!("../../fixtures/layouts/run/runtime_record_window/live_read.omg");
    observations::assert_silent_return(
        || stage_record_window("live-window-disjoint-write", source),
        &["build.omg"],
    );

    for (label, program) in [
        ("inside", source.replace("bytes[0] = 99", "bytes[2] = 99")),
        ("may-overlap", source.replace("off >= 1 && ", "")),
    ] {
        let scratch = stage_record_window(&format!("live-window-{label}"), &program);
        let (result, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
        assert!(!result.status.success(), "{report}");
        assert!(
            report.contains("storage is changed while a conflicting reference remains live"),
            "{report}"
        );
    }
}

#[test]
fn subslices_borrow_the_selected_array_elements() {
    let source = include_str!("../../fixtures/layouts/run/runtime_record_window/live_elements.omg");
    for (name, program) in [
        ("shared", source.to_owned()),
        (
            "mutable",
            source
                .replace("@[u16; 2]", "@mutable [u16; 2]")
                .replace("= @row.words[off..", "= @mutable row.words[off..")
                .replace(
                    "    address_of(@view[0])",
                    "    let before: u16 = view[1];\n    view[1] = 1001;\n    address_of(@view[0])",
                )
                .replace(
                    "view[1] == expected",
                    "before == expected && view[1] == 1001",
                ),
        ),
    ] {
        observations::assert_silent_return(
            || stage_record_window(&format!("element-window-{name}"), &program),
            &["build.omg"],
        );
    }
    for (name, program, reason) in [
        (
            "inside",
            source.replace("row.words[0] = 701", "row.words[2] = 701"),
            "storage is changed while a conflicting reference remains live",
        ),
        (
            "unknown",
            source.replace("off >= 1 && ", ""),
            "storage is changed while a conflicting reference remains live",
        ),
        (
            "cell-borrowed-first",
            source.replace("@mutable row.words[4]", "@mutable row.words[2]"),
            "both mutable and read-only",
        ),
        (
            "whole-view-still-live",
            source
                .replace(
                    "let right: @mutable u16 = @mutable row.words[4];",
                    "mutable right: u16 = 0;",
                )
                .replace("$right", "right")
                .replace(
                    "let view:",
                    "let whole: @[u16] = @row.words[..];\n    let view:",
                )
                .replace("@row.words[off..off + 2]", "whole[off..off + 2]")
                .replace("row.words[0] == 701", "whole[0] == 701"),
            "storage is changed while a conflicting reference remains live",
        ),
    ] {
        let scratch = stage_record_window(&format!("element-window-{name}"), &program);
        let (result, report) = observations::run(&scratch, &["--check"], &["build.omg"]);
        assert!(!result.status.success(), "{report}");
        assert!(report.contains(reason), "{report}");
    }
}
