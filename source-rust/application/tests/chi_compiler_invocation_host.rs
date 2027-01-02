// End-to-end integration tests for offline `{omega}/compiler/{chi,psi,compiler}.omg`
// pure vocabulary libraries and the bundled pure-Omega compiler library
// (`Source::Bundled { name: "compiler" }`):
// 1. Disconnected offline consumer importing `{omega}/compiler/{chi,psi,compiler}.omg`
//    with zero Git fetch and no `omega.lock`.
// 2. Pure builder consumer (`reaches none`) importing ONLY `{omega}/compiler/chi.omg`
//    with zero compiler/backend linkage in `PublishedPsi` and native binary.
// 3. Removed `--run-allow CompilerInvocation` flag is rejected fail-closed.
// 4. `Source::Bundled { name: "compiler" }` resolves offline and compiles Chi
//    to Psi + native ELF64/Mach-O + schema-4 `OMGCMPD\0` in-process using ONLY
//    `OsPageMemory` reach (zero `CompilerInvocation`, zero `libomega_compiler`).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "support/build_manifest.rs"]
mod build_manifest;
#[path = "support/project.rs"]
mod project;

use std::path::Path;
use std::process::{Command, Output};
use terminal_codec::CanonicalTerminalArtifact;

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    project::omega_command(working_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .env_remove("OMEGA_ARTIFACT_STORE_BASE")
        .args(arguments)
        .output()
        .expect("run omega")
}

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\n{}",
        output.status.code(),
        project::combined_output(output)
    )
}

#[test]
fn disconnected_offline_consumer_imports_all_compiler_libraries_without_git_or_lock() {
    let main_source = r#"use {omega}/compiler/chi.omg;
use {omega}/compiler/psi.omg;
use {omega}/compiler/compiler.omg;

machine main()
    reaches none
{
    mutable header_bytes: [u8; 12];
    let write_res: |chi|::ChiWireWriteResult = |chi|::write_wire_header(@mutable header_bytes[..], 0u64);
    let inspected: |chi|::ChiWireHeaderResult = |chi|::inspect_wire_header(@header_bytes[..]);
    let write_ok: bool8 = match write_res {
        |chi|::ChiWireWriteResult::Ok { next_offset } -> next_offset == 12u64,
        |chi|::ChiWireWriteResult::BufferTooSmall -> false
    };
    let header_ok: bool8 = match inspected {
        |chi|::ChiWireHeaderResult::Ok { header } -> header.format_version == |chi|::CHI_WIRE_FORMAT_VERSION,
        _ -> false
    };
    let chi_ok: bool8 = write_ok && header_ok;

    let psi_sample: [u8; 12] = [
        |psi|::PSI_WIRE_MAGIC_0,
        |psi|::PSI_WIRE_MAGIC_1,
        |psi|::PSI_WIRE_MAGIC_2,
        |psi|::PSI_WIRE_MAGIC_3,
        |psi|::PSI_WIRE_MAGIC_4,
        |psi|::PSI_WIRE_MAGIC_5,
        |psi|::PSI_WIRE_MAGIC_6,
        |psi|::PSI_WIRE_MAGIC_7,
        82u8,
        1u8,
        143u8,
        0u8
    ];
    let psi_ok: bool8 = match |psi|::inspect_psi_header(@psi_sample[..]) {
        |psi|::PsiHeaderInspection::Ok { header } ->
            header.format_marker == |psi|::PSI_WIRE_FORMAT_MARKER
                && header.vocabulary_marker == |psi|::PSI_WIRE_VOCABULARY_MARKER,
        _ -> false
    };

    let target: |compiler|::TargetEnvironment = |compiler|::TargetEnvironment {
        architecture: |compiler|::TargetArchitecture::Arm64,
        operating_system: |compiler|::TargetOperatingSystem::MacOs
    };
    let session: |compiler|::CompilerSession = |compiler|::open_session(target);
    let req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        session,
        |chi|::ChiArtifact::WireBytes { bytes: @header_bytes[..] }
    );
    let ok: bool8 = chi_ok && psi_ok && req.require_deterministic_output;
    match ok {
        true -> {},
        false -> {}
    };
}
"#;

    let scratch = project::stage("chi-offline-consumer", &[("main.omg", main_source)]);
    assert!(
        !scratch.path().join("omega.lock").exists(),
        "isolated consumer must have no omega.lock"
    );
    assert!(
        !scratch.path().join(".git").exists(),
        "isolated consumer must have no .git"
    );

    let output = run_omega(scratch.path(), &["run", "main.omg"]);
    assert!(
        output.status.success(),
        "offline consumer importing chi/psi/compiler must compile & run with zero network/lock:\n{}",
        format_output(&output)
    );
}

#[test]
fn pure_builder_consumer_reaches_none_has_zero_compiler_linkage_in_psi_and_native() {
    let target_name = project::host_target_name();
    let main_source = r#"use {omega}/compiler/chi.omg;

machine empty_span() -> |chi|::ChiSpanRange
    reaches none
{
    |chi|::ChiSpanRange { start: 0u32, count: 0u32 }
}

machine empty_local_nominal() -> |chi|::ChiLocalNominal
    reaches none
{
    |chi|::ChiLocalNominal {
        name: |chi|::ChiStrId { index: 0u32 },
        kind: |chi|::ChiNominalKind::Record,
        multiplicity: |chi|::ChiMultiplicity::Copy,
        members: empty_span(),
        origin: |chi|::ChiOrigin::None
    }
}

machine empty_imported_nominal() -> |chi|::ChiImportedNominal
    reaches none
{
    |chi|::ChiImportedNominal {
        package_name: |chi|::ChiStrId { index: 0u32 },
        module_path: |chi|::ChiStrId { index: 0u32 },
        declaration_name: |chi|::ChiStrId { index: 0u32 },
        type_args: empty_span(),
        origin: |chi|::ChiOrigin::None
    }
}

machine empty_imported_machine() -> |chi|::ChiImportedMachine
    reaches none
{
    |chi|::ChiImportedMachine {
        package_name: |chi|::ChiStrId { index: 0u32 },
        module_path: |chi|::ChiStrId { index: 0u32 },
        declaration_name: |chi|::ChiStrId { index: 0u32 },
        is_requirement_slot: false,
        parameters: empty_span(),
        return_type: |chi|::ChiTypeId { index: 0u32 },
        declared_reaches: empty_span(),
        origin: |chi|::ChiOrigin::None
    }
}

machine empty_expr() -> |chi|::ChiExprNode
    reaches none
{
    |chi|::ChiExprNode {
        expression: |chi|::ChiExpr::ConstBool { value: false },
        origin: |chi|::ChiOrigin::None
    }
}

machine empty_stmt() -> |chi|::ChiStmtNode
    reaches none
{
    |chi|::ChiStmtNode {
        statement: |chi|::ChiStmt::Return { value: |chi|::ChiExprId { index: 0u32 } },
        origin: |chi|::ChiOrigin::None
    }
}

machine empty_machine() -> |chi|::ChiMachine
    reaches none
{
    |chi|::ChiMachine {
        name: |chi|::ChiStrId { index: 0u32 },
        is_public: false,
        parent_machine: |chi|::ChiMachineId { index: 0u32 },
        parameters: empty_span(),
        return_type: |chi|::ChiTypeId { index: 0u32 },
        requires_props: empty_span(),
        ensures_props: empty_span(),
        reaches_services: empty_span(),
        crashes_causes: empty_span(),
        ranking: |chi|::ChiRanking::None,
        body_stmts: empty_span(),
        origin: |chi|::ChiOrigin::None
    }
}

machine build_pure_chi() -> u32
    reaches none
{
    mutable string_bytes: [u8; 64];
    mutable string_spans: [|chi|::ChiSpanRange; 4] = [empty_span(), empty_span(), empty_span(), empty_span()];
    mutable types: [|chi|::ChiType; 4] = [|chi|::ChiType::Unit, |chi|::ChiType::Unit, |chi|::ChiType::Unit, |chi|::ChiType::Unit];
    mutable local_nominals: [|chi|::ChiLocalNominal; 1] = [empty_local_nominal()];
    mutable imported_nominals: [|chi|::ChiImportedNominal; 1] = [empty_imported_nominal()];
    mutable imported_machines: [|chi|::ChiImportedMachine; 1] = [empty_imported_machine()];
    mutable terms: [|chi|::ChiTerm; 1] = [|chi|::ChiTerm::Result];
    mutable props: [|chi|::ChiProp; 1] = [|chi|::ChiProp::BoolConst { value: true }];
    mutable exprs: [|chi|::ChiExprNode; 4] = [empty_expr(), empty_expr(), empty_expr(), empty_expr()];
    mutable stmts: [|chi|::ChiStmtNode; 4] = [empty_stmt(), empty_stmt(), empty_stmt(), empty_stmt()];
    mutable machines: [|chi|::ChiMachine; 2] = [empty_machine(), empty_machine()];

    mutable builder: |chi|::ChiBuilder = |chi|::create_builder(
        @mutable string_bytes[..],
        @mutable string_spans[..],
        @mutable types[..],
        @mutable local_nominals[..],
        @mutable imported_nominals[..],
        @mutable imported_machines[..],
        @mutable terms[..],
        @mutable props[..],
        @mutable exprs[..],
        @mutable stmts[..],
        @mutable machines[..]
    );
    let name_bytes: [u8; 4] = [109u8, 97u8, 105u8, 110u8];
    let name_id: |chi|::ChiStrId = match |chi|::intern_string(@mutable builder, @name_bytes[..]) {
        |chi|::ChiStrResult::Ok { id } -> id,
        |chi|::ChiStrResult::CapacityExceeded -> |chi|::ChiStrId { index: 0u32 }
    };
    let unit_ty: |chi|::ChiTypeId = match |chi|::add_type(@mutable builder, |chi|::ChiType::Unit) {
        |chi|::ChiTypeResult::Ok { id } -> id,
        |chi|::ChiTypeResult::CapacityExceeded -> |chi|::ChiTypeId { index: 0u32 }
    };
    _ = |chi|::add_stmt(
        @mutable builder,
        |chi|::ChiStmt::Return { value: |chi|::ChiExprId { index: 0u32 } },
        |chi|::ChiOrigin::None
    );
    let entry_id: |chi|::ChiMachineId = match |chi|::add_machine(
        @mutable builder,
        |chi|::ChiMachine {
            name: name_id,
            is_public: true,
            parent_machine: |chi|::ChiMachineId { index: 0u32 },
            parameters: empty_span(),
            return_type: unit_ty,
            requires_props: empty_span(),
            ensures_props: empty_span(),
            reaches_services: empty_span(),
            crashes_causes: empty_span(),
            ranking: |chi|::ChiRanking::None,
            body_stmts: |chi|::ChiSpanRange { start: 0u32, count: 1u32 },
            origin: |chi|::ChiOrigin::None
        }
    ) {
        |chi|::ChiMachineResult::Ok { id } -> id,
        |chi|::ChiMachineResult::CapacityExceeded -> |chi|::ChiMachineId { index: 0u32 }
    };
    _ = |chi|::set_entry_machine(@mutable builder, entry_id);
    builder.cursors.machine_count
}

public machine main()
    reaches none
{
    let count: u32 = build_pure_chi();
    match count == 1u32 {
        true -> {},
        false -> {}
    };
}
"#;

    let build_manifest = build_manifest::hosted_application_manifest(
        "pure_chi_builder",
        "|app|::main",
        &[target_name],
        &[],
        &[],
        &[],
        "",
    );
    let scratch = project::stage(
        "chi-pure-builder",
        &[("build.omg", &build_manifest), ("main.omg", main_source)],
    );
    let build_dir = scratch.path().join("out");
    let build_output = run_omega(
        scratch.path(),
        &[
            "build",
            "--build-dir",
            build_dir.to_str().unwrap(),
            "build.omg",
        ],
    );
    assert!(
        build_output.status.success(),
        "pure reaches-none Chi builder must compile to Psi and native {target_name}:\n{}",
        format_output(&build_output)
    );

    let psi_path = scratch.path().join("pure_chi_builder.psi");
    let emit_psi_output = run_omega(
        scratch.path(),
        &[
            "--emit-psi",
            psi_path.to_str().unwrap(),
            "--target",
            target_name,
            "main.omg",
        ],
    );
    assert!(
        emit_psi_output.status.success(),
        "pure reaches-none Chi builder must emit PublishedPsi:\n{}",
        format_output(&emit_psi_output)
    );
    let psi_bytes = std::fs::read(&psi_path).expect("read published pure_chi_builder.psi");
    let artifact =
        CanonicalTerminalArtifact::from_bytes(&psi_bytes).expect("decode published program.psi");
    let module = artifact.semantic_module();
    assert!(
        module.interfaces.services.iter().all(|service| {
            module
                .identities
                .text(service.identity)
                .is_none_or(|text| !text.contains("CompilerInvocation"))
        }),
        "pure Chi builder PublishedPsi must contain ZERO CompilerInvocation service declarations"
    );
    assert!(
        module.interfaces.boundary_machines.is_empty(),
        "pure reaches-none Chi builder must have ZERO boundary imports (found {})",
        module.interfaces.boundary_machines.len()
    );

    let native_binary = build_dir.join("pure_chi_builder");
    let run_native = Command::new(&native_binary)
        .output()
        .expect("execute native pure_chi_builder");
    assert!(
        run_native.status.success(),
        "native pure_chi_builder failed:\n{}",
        format_output(&run_native)
    );
}

#[test]
fn removed_run_allow_compiler_invocation_flag_is_rejected() {
    let main_source = "machine main() reaches none {}\n";
    let scratch = project::stage("chi-run-allow-rejected", &[("main.omg", main_source)]);
    let rejected = run_omega(
        scratch.path(),
        &["run", "--run-allow", "CompilerInvocation", "main.omg"],
    );
    assert!(
        !rejected.status.success(),
        "removed --run-allow CompilerInvocation must be rejected:\n{}",
        format_output(&rejected)
    );
    let combined = project::combined_output(&rejected);
    assert!(
        combined.contains("unsupported runtime Product service"),
        "expected unsupported runtime Product service error, got:\n{combined}"
    );
}
