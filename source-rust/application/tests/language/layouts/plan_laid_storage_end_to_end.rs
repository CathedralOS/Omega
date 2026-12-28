// We verify that plan-laid storage (`CLayout` / `LayoutStorage`) and constant domain facts carried
// through fixed layouts agree across Psi and native execution while refusing mismatched policies
// and invalid alignments.

#[path = "../../support/project.rs"]
mod project;

use std::path::Path;
use target::TargetProfile;

fn run_psi(project: &Path, library: &Path) -> std::process::Output {
    project::observe_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["run", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

fn build_and_run_native(project: &Path, library: &Path) -> project::BuiltProgram {
    project::build_and_run_command(
        std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["build", "build.omg"])
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library),
    )
}

#[test]
fn c_layout_and_constant_domain_fact_agree_on_psi_and_native() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host().target_name();

    // 1. Generic C layout policy (`CAbiPolicy<Record>` via `CLayout<Record>`)
    //    exercising reflected field geometry, target facts, size_of/align_of,
    //    and raw byte view agreement on both Psi and native.
    let c_layout_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "c_layout_e2e" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );
    let c_layout_positive = r#"use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/memory/layout.omg;
data Record [copy] { first: u8; second: u64; last: u16; }
OtherPolicy satisfies |layout|::Layout<Record> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        |c_layout|::CAbiPolicy::<Record>::plan(schema, target)
    }
}
machine explicit(value: |c_layout|::CLayout<Record>) -> |layout|::LayoutStorage<Record, |c_layout|::CAbiPolicy<Record>> { value }
machine main() crashes? Trap {
    mutable record: |c_layout|::CLayout<Record>;
    record.first = 17u8;
    record.second = 42u64;
    record.last = 9u16;
    let same: |layout|::LayoutStorage<Record, |c_layout|::CAbiPolicy<Record>> = explicit(record);
    let local: |c_layout|::CLayout<Record> = same;
    mutable words: [u64; 3];
    words[0] = 17u64;
    words[1] = 42u64;
    words[2] = 9u64;
    let mapped: @|c_layout|::CLayout<Record> = @words as @|c_layout|::CLayout<Record>;
    match local.first == 17u8 && local.second == 42u64 && local.last == 9u16
        && mapped.first == 17u8 && mapped.second == 42u64 && mapped.last == 9u16
        && size_of::<|c_layout|::CLayout<Record>>() == 24u64
        && align_of::<|c_layout|::CLayout<Record>>() == 8u64 {
        true -> done(),
        _ -> bad()
    };
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let c_layout_negative = c_layout_positive.replace(
        "let same: |layout|::LayoutStorage<Record, |c_layout|::CAbiPolicy<Record>> = explicit(record);",
        "let same: |layout|::LayoutStorage<Record, OtherPolicy> = explicit(record);",
    );

    let scratch = project::stage(
        "c-layout-e2e-positive",
        &[
            ("main.omg", c_layout_positive),
            ("build.omg", &c_layout_build),
        ],
    );
    let psi = run_psi(scratch.path(), &library);
    assert!(
        psi.status.success(),
        "CLayout Psi run failed: {}",
        String::from_utf8_lossy(&psi.stderr)
    );
    let built = build_and_run_native(scratch.path(), &library);
    assert!(
        built.compiler.status.success(),
        "CLayout native build failed: {}",
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built
        .execution
        .expect("CLayout native build produced an executable");
    assert!(
        native.status.success(),
        "CLayout native run failed: {}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(psi.stdout, native.stdout);
    drop(scratch);

    let scratch_negative = project::stage(
        "c-layout-e2e-negative",
        &[
            ("main.omg", &c_layout_negative),
            ("build.omg", &c_layout_build),
        ],
    );
    let negative_case_output = run_psi(scratch_negative.path(), &library);
    assert!(
        !negative_case_output.status.success(),
        "CLayout with mismatched policy must be refused"
    );
    drop(scratch_negative);

    let c_layout_non_pow2_align = r#"use {omega}/language/core/memory/c_layout.omg;
use {omega}/language/core/memory/layout.omg;
data Record [copy] { first: u8; second: u64; last: u16; }
BadAlignPolicy satisfies |layout|::Layout<Record> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable bad: |layout|::Schema = move schema;
        bad.fields[0].align = 3;
        |c_layout|::CAbiPolicy::<Record>::plan(move bad, target)
    }
}
machine main() {
    mutable record: |layout|::LayoutStorage<Record, BadAlignPolicy>;
    record.first = 1u8;
    record.second = 2u64;
    record.last = 3u16;
    _ = record.first;
}
"#;
    let scratch_bad_align = project::stage(
        "c-layout-e2e-non-pow2-align",
        &[
            ("main.omg", c_layout_non_pow2_align),
            ("build.omg", &c_layout_build),
        ],
    );
    let bad_align = run_psi(scratch_bad_align.path(), &library);
    assert!(
        !bad_align.status.success(),
        "CAbiPolicy must refuse non-power-of-two field alignment"
    );
    drop(scratch_bad_align);

    // 2. Constant domain fact carried through plan-laid storage (`const SAVED`)
    //    verifying both the domain predicate and authored byte offsets on Psi
    //    and native, with its 41u64 negative twin refused.
    let const_domain_build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "const_domain_layout_e2e" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );
    let const_domain_positive = r#"use {omega}/language/core/memory/layout.omg;
public domain u64::Delivered requires self >= 42u64 && self <= 42u64;
public data Pair [copy] { lo: u64 in Delivered; hi: u64; }
PairLayout satisfies |layout|::Layout<Pair> {
    machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {
        mutable entries: [|layout|::FieldEntry; 64];
        entries[0] = |layout|::FieldEntry { key: schema.fields[0].key, representation: |layout|::FieldPlan::At { offset: 8 } };
        entries[1] = |layout|::FieldEntry { key: schema.fields[1].key, representation: |layout|::FieldPlan::At { offset: 0 } };
        |layout|::LayoutPlan { entries: entries, entry_count: 2, size_fixed: 16, size_is_dynamic: false, align: 8 }
    }
}
machine make() -> |layout|::LayoutStorage<Pair, PairLayout> {
    mutable value: |layout|::LayoutStorage<Pair, PairLayout>;
    value.lo = 42u64 as +Delivered;
    value.hi = 9u64;
    value
}
const SAVED: |layout|::LayoutStorage<Pair, PairLayout> = make();
machine main() crashes? Trap {
    let value: |layout|::LayoutStorage<Pair, PairLayout> = SAVED;
    let difference: u64 = (value.lo as -Delivered) - 42u64;
    let bytes: @[u8; 16] = @value as @[u8; 16];
    transition difference == 0u64 && value.hi == 9u64 && bytes[8] == 42u8 && bytes[0] == 9u8 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let const_domain_negative =
        const_domain_positive.replace("42u64 as +Delivered", "41u64 as +Delivered");

    let scratch = project::stage(
        "const-domain-layout-e2e-positive",
        &[
            ("main.omg", const_domain_positive),
            ("build.omg", &const_domain_build),
        ],
    );
    let psi = run_psi(scratch.path(), &library);
    assert!(
        psi.status.success(),
        "const domain layout Psi run failed: {}",
        String::from_utf8_lossy(&psi.stderr)
    );
    let built = build_and_run_native(scratch.path(), &library);
    assert!(
        built.compiler.status.success(),
        "const domain layout native build failed: {}",
        String::from_utf8_lossy(&built.compiler.stderr)
    );
    let native = built
        .execution
        .expect("const domain layout native build produced an executable");
    assert!(
        native.status.success(),
        "const domain layout native run failed: {}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(psi.stdout, native.stdout);
    drop(scratch);

    let scratch_negative = project::stage(
        "const-domain-layout-e2e-negative",
        &[
            ("main.omg", &const_domain_negative),
            ("build.omg", &const_domain_build),
        ],
    );
    let negative_case_output = run_psi(scratch_negative.path(), &library);
    assert!(
        !negative_case_output.status.success(),
        "const domain layout with 41u64 as +Delivered must be refused"
    );
    drop(scratch_negative);
}

#[test]
fn omega_layout_preserves_default_record_storage() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library");
    let target = TargetProfile::host().target_name();
    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "omega_layout_e2e" }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );
    // Identity order would pack the two small fields together and shrink the record.
    let source = include_str!("../../fixtures/layouts/run/omega_layout/main.omg");
    let scratch = project::stage(
        "omega-layout-e2e",
        &[("main.omg", source), ("build.omg", &build)],
    );
    let psi = run_psi(scratch.path(), &library);
    assert!(psi.status.success(), "Psi failed: {psi:?}");
    let built = build_and_run_native(scratch.path(), &library);
    assert!(built.compiler.status.success(), "{:?}", built.compiler);
    let native = built.execution.expect("expected a native executable");
    assert!(native.status.success(), "native failed: {native:?}");
    assert_eq!(psi.stdout, native.stdout);
    assert_eq!(psi.stderr, native.stderr);

    let mismatch = source.replace("OmegaPolicy<Record>", "OmegaPolicy<Header>");
    let scratch = project::stage(
        "omega-layout-mismatch",
        &[("main.omg", &mismatch), ("build.omg", &build)],
    );
    let rejected = run_psi(scratch.path(), &library);
    assert!(!rejected.status.success());
    let diagnostic = String::from_utf8_lossy(&rejected.stderr);
    assert!(diagnostic.contains("TypeMismatch"), "{diagnostic}");
    assert!(diagnostic.contains("OmegaPolicy<Header>"), "{diagnostic}");
}
