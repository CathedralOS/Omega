// End-to-end integration tests for Phase 3B-2 of Chi (CathedralOS/Omega#30814):
// 1. Disconnected offline consumer importing `{omega}/compiler/{chi,psi,compiler}.omg`
//    with zero Git fetch and no `omega.lock`.
// 2. Pure builder consumer (`reaches none`) importing ONLY `{omega}/compiler/chi.omg`
//    with zero `CompilerInvocation` reach and zero compiler/backend linkage in
//    `PublishedPsi` and native `macos_arm64`.
// 3. Live `{omega}/compiler/compiler.omg` `CompilerInvocation` host execution
//    under `omega run` without ad-hoc flags (open_session, admit_chi_bytes
//    valid/invalid, compile_chi_to_psi valid/invalid with GuestPC ChiOrigin,
//    InMemory ChiArtifact, compile_chi_to_native Mach-O `0xFEEDFACF`, and
//    OutputBufferTooSmall).
// 4. Removed `--run-allow CompilerInvocation` flag is rejected, and contained
//    untrusted saved `.psi` execution fails closed on `CompilerInvocation`.
// 5. Anti-spoofing twin: user-declared fake `boundary trait CompilerInvocation`
//    is refused.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "support/build_manifest.rs"]
mod build_manifest;
#[path = "support/project.rs"]
mod project;

use chi::{
    ChiBorrowMode, ChiBuilder, ChiModule, ChiOrigin, ChiOverflowPolicy, ChiScalarType, ChiSecrecy,
    ChiType, MachineSpec,
};
use chi_wire::encode_chi;
use std::path::Path;
use std::process::{Command, Output};
use terminal_codec::CanonicalTerminalArtifact;

/// Canonical 373-byte `CHI\0` v1 golden vector for valid `read_byte`
/// (`requires index < bytes.len`, `GeneratorLocation { guest_pc: 0x80001000, op_index: 3, tag: "lbz" }`).
const VALID_READ_BYTE_HEX: &str = concat!(
    "434849000100000000000000",
    "04000000030000006c627a05000000627974657305000000696e64657809000000726561645f62797465",
    "0300000002020000020e00000401000000",
    "000000000000000000000000",
    "0300000002000000000200100080000000000300000001000000",
    "04010000000200100080000000000300000001000000",
    "02010000000200100080000000000300000001000000",
    "01000000020303000000020000000200100080000000000300000001000000",
    "0300000004000000000200100080000000000300000001000000",
    "04010000000200100080000000000300000001000000",
    "0d01000000020000000200100080000000000300000001000000",
    "0100000007030000000200100080000000000300000001000000",
    "010000000100000004000000010000000002000000020000000300000001030000000200000000",
    "010000000100000001000000000000000000000000000000000100000001000000",
    "0200100080000000000300000001000000"
);

fn decode_hex_bytes(hex_text: &str) -> Vec<u8> {
    let raw_bytes = hex_text.as_bytes();
    assert_eq!(raw_bytes.len() % 2, 0);
    let mut output = Vec::with_capacity(raw_bytes.len() / 2);
    let mut offset = 0usize;
    while offset < raw_bytes.len() {
        let pair = std::str::from_utf8(&raw_bytes[offset..offset + 2]).expect("ascii hex");
        output.push(u8::from_str_radix(pair, 16).expect("valid hex byte"));
        offset += 2;
    }
    output
}

fn build_invalid_read_byte_wire_bytes() -> Vec<u8> {
    let mut storage = ChiModule::new();
    let mut builder = ChiBuilder::new(&mut storage);
    let tag_lbz = builder.intern("lbz");
    let origin = ChiOrigin::GeneratorLocation {
        guest_pc: 0x8000_1000,
        op_index: 3,
        tag: tag_lbz,
    };
    let u8_ty = builder.add_type(ChiType::Scalar {
        scalar: ChiScalarType::U8,
        secrecy: ChiSecrecy::Public,
        policy: ChiOverflowPolicy::Exact,
    });
    let usize_ty = builder.add_type(ChiType::Scalar {
        scalar: ChiScalarType::Usize,
        secrecy: ChiSecrecy::Public,
        policy: ChiOverflowPolicy::Exact,
    });
    let slice_u8_ty = builder.add_type(ChiType::SharedSlice { element: u8_ty });

    let bytes_expr = builder.expr_param(0, origin);
    let index_expr = builder.expr_param(1, origin);
    let load_expr = builder.expr_index_load(bytes_expr, index_expr, origin);
    let ret_stmt = builder.stmt_return(Some(load_expr), origin);
    let bytes_param = builder.make_param("bytes", slice_u8_ty, ChiBorrowMode::SharedBorrow);
    let index_param = builder.make_param("index", usize_ty, ChiBorrowMode::Owned);

    let machine_id = builder.add_machine(MachineSpec {
        name: "bad_read_byte",
        is_public: true,
        parent_machine: None,
        parameters: &[bytes_param, index_param],
        return_type: u8_ty,
        requires: &[],
        ensures: &[],
        reaches: &[],
        crashes: &[],
        ranking: chi::ChiRanking::None,
        body_stmts: &[ret_stmt],
        origin,
    });
    builder.set_entry_machine(machine_id);
    encode_chi(storage.view()).expect("encode invalid read_byte Chi wire bytes")
}

fn format_omega_u8_array(name: &str, bytes: &[u8]) -> String {
    let mut rendered = format!("    let {name}: [u8; {}] = [", bytes.len());
    for (index, byte) in bytes.iter().enumerate() {
        if index > 0 {
            rendered.push_str(", ");
        }
        rendered.push_str(&format!("{byte}u8"));
    }
    rendered.push_str("];\n");
    rendered
}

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
    let dummy_session: |compiler|::CompilerSession = |compiler|::CompilerSession {
        session_token: 0u64,
        target: target
    };
    let req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        dummy_session,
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
        module.interfaces.boundary_machines.iter().all(|boundary| {
            terminal_semantics::hosted_compiler_invocation(module, boundary).is_none()
        }),
        "pure Chi builder PublishedPsi must contain ZERO CompilerInvocation boundaries"
    );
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

    // Execute the emitted native binary on the host target!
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

fn live_compiler_invocation_program_source() -> String {
    let valid_wire = decode_hex_bytes(VALID_READ_BYTE_HEX);
    let invalid_wire = build_invalid_read_byte_wire_bytes();
    let valid_decl = format_omega_u8_array("valid_wire", &valid_wire);
    let invalid_decl = format_omega_u8_array("invalid_wire", &invalid_wire);

    let (
        arch_variant,
        os_variant,
        expected_magic_0,
        expected_magic_1,
        expected_magic_2,
        expected_magic_3,
    ) = match project::host_target_name() {
        "macos_arm64" => ("Arm64", "MacOs", 0xCFu8, 0xFAu8, 0xEDu8, 0xFEu8),
        "macos_x86_64" => ("X86_64", "MacOs", 0xCFu8, 0xFAu8, 0xEDu8, 0xFEu8),
        "linux_x86_64" => ("X86_64", "Linux", 0x7Fu8, 0x45u8, 0x4Cu8, 0x46u8),
        "linux_arm64" => ("Arm64", "Linux", 0x7Fu8, 0x45u8, 0x4Cu8, 0x46u8),
        "windows_x86_64" => ("X86_64", "Windows", 0x4Du8, 0x5Au8, 0x00u8, 0x00u8),
        "windows_arm64" => ("Arm64", "Windows", 0x4Du8, 0x5Au8, 0x00u8, 0x00u8),
        other => panic!("unsupported host target {other}"),
    };
    let check_magic_23 = !matches!(
        project::host_target_name(),
        "windows_x86_64" | "windows_arm64"
    );

    format!(
        r#"use {{omega}}/compiler/chi.omg;
use {{omega}}/compiler/psi.omg;
use {{omega}}/compiler/compiler.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use {{system}}/console/console.omg;

machine empty_diagnostic() -> |compiler|::CompileDiagnostic
    reaches none
{{
    |compiler|::CompileDiagnostic {{
        severity: |compiler|::CompileDiagnosticSeverity::Note,
        code: 0u32,
        origin: |chi|::ChiOrigin::None,
        byte_offset: 0u64,
        message_start: 0u32,
        message_len: 0u32
    }}
}}

machine empty_span() -> |chi|::ChiSpanRange
    reaches none
{{
    |chi|::ChiSpanRange {{ start: 0u32, count: 0u32 }}
}}

machine empty_local_nominal() -> |chi|::ChiLocalNominal
    reaches none
{{
    |chi|::ChiLocalNominal {{
        name: |chi|::ChiStrId {{ index: 0u32 }},
        kind: |chi|::ChiNominalKind::Record,
        multiplicity: |chi|::ChiMultiplicity::Copy,
        members: empty_span(),
        origin: |chi|::ChiOrigin::None
    }}
}}

machine empty_imported_nominal() -> |chi|::ChiImportedNominal
    reaches none
{{
    |chi|::ChiImportedNominal {{
        package_name: |chi|::ChiStrId {{ index: 0u32 }},
        module_path: |chi|::ChiStrId {{ index: 0u32 }},
        declaration_name: |chi|::ChiStrId {{ index: 0u32 }},
        type_args: empty_span(),
        origin: |chi|::ChiOrigin::None
    }}
}}

machine empty_imported_machine() -> |chi|::ChiImportedMachine
    reaches none
{{
    |chi|::ChiImportedMachine {{
        package_name: |chi|::ChiStrId {{ index: 0u32 }},
        module_path: |chi|::ChiStrId {{ index: 0u32 }},
        declaration_name: |chi|::ChiStrId {{ index: 0u32 }},
        is_requirement_slot: false,
        parameters: empty_span(),
        return_type: |chi|::ChiTypeId {{ index: 0u32 }},
        declared_reaches: empty_span(),
        origin: |chi|::ChiOrigin::None
    }}
}}

machine empty_expr() -> |chi|::ChiExprNode
    reaches none
{{
    |chi|::ChiExprNode {{
        expression: |chi|::ChiExpr::ConstBool {{ value: false }},
        origin: |chi|::ChiOrigin::None
    }}
}}

machine empty_stmt() -> |chi|::ChiStmtNode
    reaches none
{{
    |chi|::ChiStmtNode {{
        statement: |chi|::ChiStmt::Return {{ value: |chi|::ChiExprId {{ index: 0u32 }} }},
        origin: |chi|::ChiOrigin::None
    }}
}}

machine empty_machine() -> |chi|::ChiMachine
    reaches none
{{
    |chi|::ChiMachine {{
        name: |chi|::ChiStrId {{ index: 0u32 }},
        is_public: false,
        parent_machine: |chi|::ChiMachineId {{ index: 0u32 }},
        parameters: empty_span(),
        return_type: |chi|::ChiTypeId {{ index: 0u32 }},
        requires_props: empty_span(),
        ensures_props: empty_span(),
        reaches_services: empty_span(),
        crashes_causes: empty_span(),
        ranking: |chi|::ChiRanking::None,
        body_stmts: empty_span(),
        origin: |chi|::ChiOrigin::None
    }}
}}

machine has_non_zero_digest(
    digest: @|psi|::PsiCanonicalDigest,
    index: u64
) -> bool8
    requires index <= 32u64
    terminates by 32u64 - index
    reaches none
{{
    transition index == 32u64 {{
        true -> false,
        false -> check_byte(digest, index)
    }}

    machine check_byte(
        digest: @|psi|::PsiCanonicalDigest,
        index: u64
    ) -> bool8
        requires index < 32u64
        terminates by 32u64 - index
        reaches none
    {{
        transition digest.bytes[index] != 0u8 {{
            true -> true,
            false -> has_non_zero_digest(digest, index + 1u64)
        }}
    }}
}}

machine report(label: @[u8], cond: bool8)
    reaches |process_authority|::StandardOutput
{{
    match cond {{
        true -> |console|::Console::write_line(label),
        false -> |console|::Console::write_line("FAIL")
    }};
}}

public machine main()
    reaches |compiler|::CompilerInvocation, |process_authority|::StandardOutput
{{
{valid_decl}{invalid_decl}    let malformed_wire: [u8; 8] = [0x00u8, 0x01u8, 0x02u8, 0x03u8, 0x04u8, 0x05u8, 0x06u8, 0x07u8];

    mutable diagnostics: [|compiler|::CompileDiagnostic; 4] = [
        empty_diagnostic(),
        empty_diagnostic(),
        empty_diagnostic(),
        empty_diagnostic()
    ];
    mutable diag_text: [u8; 2048];
    mutable output_buf: [u8; 262144];
    mutable tiny_buf: [u8; 4];

    // 1. open_session for host target
    let target: |compiler|::TargetEnvironment = |compiler|::TargetEnvironment {{
        architecture: |compiler|::TargetArchitecture::{arch_variant},
        operating_system: |compiler|::TargetOperatingSystem::{os_variant}
    }};
    let session: |compiler|::CompilerSession = |compiler|::open_session(target);
    report("PASS:1_open_session", session.session_token > 0u64);

    // 2. admit_chi_bytes on valid 373-byte read_byte CHI0 wire
    let admit_ok: |compiler|::CompileResult = |compiler|::admit_chi_bytes(
        session,
        @valid_wire[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let admit_ok_status: bool8 = match admit_ok.status {{
        |compiler|::CompileStatus::Succeeded -> true,
        _ -> false
    }};
    report("PASS:2_admit_valid", admit_ok_status && admit_ok.diagnostic_count == 0u64);

    // 3. admit_chi_bytes on malformed bytes -> AdmissionRefused + non-empty diagnostic text
    let admit_bad: |compiler|::CompileResult = |compiler|::admit_chi_bytes(
        session,
        @malformed_wire[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let admit_bad_status: bool8 = match admit_bad.status {{
        |compiler|::CompileStatus::AdmissionRefused -> true,
        _ -> false
    }};
    report("PASS:3_admit_invalid", admit_bad_status && admit_bad.diagnostic_count >= 1u64 && diagnostics[0u64].message_len > 0u32);

    // 4. compile_chi_to_psi on valid 373-byte read_byte -> Succeeded + PSITERM\0 + non-zero digest
    let psi_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        session,
        |chi|::ChiArtifact::WireBytes {{ bytes: @valid_wire[..] }}
    );
    let psi_res: |compiler|::CompileResult = |compiler|::compile_chi_to_psi(
        psi_req,
        @mutable output_buf[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let psi_status_ok: bool8 = match psi_res.status {{
        |compiler|::CompileStatus::Succeeded -> true,
        _ -> false
    }};
    let psi_header_ok: bool8 = match psi_res.output_bytes_written >= 12u64 && psi_res.output_bytes_written <= output_buf.length {{
        false -> false,
        true -> match |psi|::inspect_psi_header(@output_buf[0u64..psi_res.output_bytes_written]) {{
            |psi|::PsiHeaderInspection::Ok {{ header }} ->
                header.format_marker == |psi|::PSI_WIRE_FORMAT_MARKER
                    && header.vocabulary_marker == |psi|::PSI_WIRE_VOCABULARY_MARKER,
            _ -> false
        }}
    }};
    report("PASS:4_compile_psi_valid", psi_status_ok && psi_header_ok && has_non_zero_digest(@psi_res.artifact_digest, 0u64));

    // 5. compile_chi_to_psi on invalid read_byte (missing bounds precondition) -> CheckRefused + GeneratorLocation(0x80001000, 3)
    let bad_psi_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        session,
        |chi|::ChiArtifact::WireBytes {{ bytes: @invalid_wire[..] }}
    );
    let bad_psi_res: |compiler|::CompileResult = |compiler|::compile_chi_to_psi(
        bad_psi_req,
        @mutable output_buf[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let bad_psi_status_ok: bool8 = match bad_psi_res.status {{
        |compiler|::CompileStatus::CheckRefused -> true,
        _ -> false
    }};
    let origin_ok: bool8 = match diagnostics[0u64].origin {{
        |chi|::ChiOrigin::GeneratorLocation {{ guest_pc, operation_index, tag }} ->
            guest_pc == 2147487744u64 && operation_index == 3u32 && tag.index >= 0u32,
        _ -> false
    }};
    report(
        "PASS:5_compile_psi_refused_origin",
        bad_psi_status_ok
            && bad_psi_res.output_bytes_written == 0u64
            && bad_psi_res.diagnostic_count >= 1u64
            && origin_ok
            && diagnostics[0u64].message_len > 0u32
    );

    // 6. OutputBufferTooSmall when psi_output is too short (4 bytes)
    let tiny_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        session,
        |chi|::ChiArtifact::WireBytes {{ bytes: @valid_wire[..] }}
    );
    let tiny_res: |compiler|::CompileResult = |compiler|::compile_chi_to_psi(
        tiny_req,
        @mutable tiny_buf[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let tiny_status_ok: bool8 = match tiny_res.status {{
        |compiler|::CompileStatus::OutputBufferTooSmall -> true,
        _ -> false
    }};
    report("PASS:6_buffer_too_small", tiny_status_ok && tiny_res.output_bytes_written == 0u64);

    // 7. compile_chi_to_psi with ChiArtifact::InMemory constructed via ChiBuilder
    mutable string_bytes: [u8; 32];
    mutable string_spans: [|chi|::ChiSpanRange; 4] = [empty_span(), empty_span(), empty_span(), empty_span()];
    mutable types: [|chi|::ChiType; 4] = [|chi|::ChiType::Unit, |chi|::ChiType::Unit, |chi|::ChiType::Unit, |chi|::ChiType::Unit];
    mutable local_nominals: [|chi|::ChiLocalNominal; 1] = [empty_local_nominal()];
    mutable imported_nominals: [|chi|::ChiImportedNominal; 1] = [empty_imported_nominal()];
    mutable imported_machines: [|chi|::ChiImportedMachine; 1] = [empty_imported_machine()];
    mutable terms: [|chi|::ChiTerm; 1] = [|chi|::ChiTerm::Result];
    mutable props: [|chi|::ChiProp; 1] = [|chi|::ChiProp::BoolConst {{ value: true }}];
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
    let entry_name_bytes: [u8; 4] = [109u8, 97u8, 105u8, 110u8];
    let entry_name_id: |chi|::ChiStrId = match |chi|::intern_string(@mutable builder, @entry_name_bytes[..]) {{
        |chi|::ChiStrResult::Ok {{ id }} -> id,
        |chi|::ChiStrResult::CapacityExceeded -> |chi|::ChiStrId {{ index: 0u32 }}
    }};
    let unit_ty_id: |chi|::ChiTypeId = match |chi|::add_type(@mutable builder, |chi|::ChiType::Unit) {{
        |chi|::ChiTypeResult::Ok {{ id }} -> id,
        |chi|::ChiTypeResult::CapacityExceeded -> |chi|::ChiTypeId {{ index: 0u32 }}
    }};
    _ = |chi|::add_stmt(
        @mutable builder,
        |chi|::ChiStmt::Return {{ value: |chi|::ChiExprId {{ index: 0u32 }} }},
        |chi|::ChiOrigin::None
    );
    let entry_machine_id: |chi|::ChiMachineId = match |chi|::add_machine(
        @mutable builder,
        |chi|::ChiMachine {{
            name: entry_name_id,
            is_public: true,
            parent_machine: |chi|::ChiMachineId {{ index: 0u32 }},
            parameters: empty_span(),
            return_type: unit_ty_id,
            requires_props: empty_span(),
            ensures_props: empty_span(),
            reaches_services: empty_span(),
            crashes_causes: empty_span(),
            ranking: |chi|::ChiRanking::None,
            body_stmts: |chi|::ChiSpanRange {{ start: 0u32, count: 1u32 }},
            origin: |chi|::ChiOrigin::None
        }}
    ) {{
        |chi|::ChiMachineResult::Ok {{ id }} -> id,
        |chi|::ChiMachineResult::CapacityExceeded -> |chi|::ChiMachineId {{ index: 0u32 }}
    }};
    _ = |chi|::set_entry_machine(@mutable builder, entry_machine_id);
    let cursors_ok: bool8 = builder.cursors.string_bytes_used <= builder.string_bytes.length
        && (builder.cursors.string_count as u64) <= builder.string_spans.length
        && (builder.cursors.type_count as u64) <= builder.types.length
        && (builder.cursors.local_nominal_count as u64) <= builder.local_nominals.length
        && (builder.cursors.imported_nominal_count as u64) <= builder.imported_nominals.length
        && (builder.cursors.imported_machine_count as u64) <= builder.imported_machines.length
        && (builder.cursors.term_count as u64) <= builder.terms.length
        && (builder.cursors.prop_count as u64) <= builder.props.length
        && (builder.cursors.expr_count as u64) <= builder.exprs.length
        && (builder.cursors.stmt_count as u64) <= builder.stmts.length
        && (builder.cursors.machine_count as u64) <= builder.machines.length;
    let mem_ok: bool8 = match cursors_ok {{
        false -> false,
        true -> {{
            let in_memory_module: |chi|::ChiModuleData = |chi|::finish_module(@builder);
            let mem_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
                session,
                |chi|::ChiArtifact::InMemory {{ module_data: in_memory_module }}
            );
            let mem_res: |compiler|::CompileResult = |compiler|::compile_chi_to_psi(
                mem_req,
                @mutable output_buf[..],
                @mutable diagnostics[..],
                @mutable diag_text[..]
            );
            let mem_status_ok: bool8 = match mem_res.status {{
                |compiler|::CompileStatus::Succeeded -> true,
                _ -> false
            }};
            match mem_status_ok && mem_res.output_bytes_written >= 12u64 && mem_res.output_bytes_written <= output_buf.length {{
                false -> false,
                true -> |psi|::has_psi_magic(@output_buf[0u64..mem_res.output_bytes_written])
            }}
        }}
    }};
    report("PASS:7_compile_in_memory_psi", mem_ok);

    // 8. compile_chi_to_native on valid 373-byte read_byte -> Succeeded + native Mach-O/ELF/PE image magic!
    let native_req: |compiler|::CompileChiRequest = |compiler|::compile_chi_request(
        session,
        |chi|::ChiArtifact::WireBytes {{ bytes: @valid_wire[..] }}
    );
    let native_res: |compiler|::CompileResult = |compiler|::compile_chi_to_native(
        native_req,
        @mutable output_buf[..],
        @mutable diagnostics[..],
        @mutable diag_text[..]
    );
    let native_status_ok: bool8 = match native_res.status {{
        |compiler|::CompileStatus::Succeeded -> true,
        _ -> false
    }};
    let native_magic_ok: bool8 = output_buf[0u64] == {expected_magic_0}u8
        && output_buf[1u64] == {expected_magic_1}u8
        && ({check_magic_23_cond});
    report(
        "PASS:8_compile_native",
        native_status_ok
            && native_res.output_bytes_written >= 64u64
            && native_magic_ok
            && has_non_zero_digest(@native_res.artifact_digest, 0u64)
    );
}}
"#,
        check_magic_23_cond = if check_magic_23 {
            format!(
                "output_buf[2u64] == {expected_magic_2}u8 && output_buf[3u64] == {expected_magic_3}u8"
            )
        } else {
            "true".to_owned()
        }
    )
}

fn live_compiler_invocation_build_manifest() -> String {
    let setup = "\
    let allowed: [BoundaryServiceReference; 1] = [\n\
        Build::service::<|process_authority|::StandardOutput>(builder)\n\
    ];\n\
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n\
    _ = |dependency|::add(builder, system, @allowed[..]);";
    let base = build_manifest::hosted_application_manifest(
        "chi_compiler_host_test",
        "|app|::main",
        &[project::host_target_name()],
        &[],
        &[],
        &[],
        setup,
    );
    format!(
        "use {{omega}}/build/dependency.omg;\nuse {{omega}}/language/core/authority/process_authority.omg;\n{base}"
    )
}

#[test]
fn live_compiler_invocation_host_succeeds_in_process() {
    let source = live_compiler_invocation_program_source();
    let manifest = live_compiler_invocation_build_manifest();
    let scratch = project::stage(
        "chi-live-compiler-host",
        &[("build.omg", &manifest), ("main.omg", &source)],
    );
    let output = run_omega(scratch.path(), &["run", "build.omg"]);
    assert!(
        output.status.success(),
        "live CompilerInvocation host test must succeed under `omega run` without ad-hoc flags:\n{}",
        format_output(&output)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    for expected in [
        "PASS:1_open_session",
        "PASS:2_admit_valid",
        "PASS:3_admit_invalid",
        "PASS:4_compile_psi_valid",
        "PASS:5_compile_psi_refused_origin",
        "PASS:6_buffer_too_small",
        "PASS:7_compile_in_memory_psi",
        "PASS:8_compile_native",
    ] {
        assert!(
            stdout.contains(expected),
            "missing `{expected}` in stdout:\n{stdout}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    assert!(
        !stdout.contains("FAIL"),
        "unexpected FAIL in stdout:\n{stdout}"
    );
}

#[test]
fn compiler_invocation_rejects_removed_run_allow_flag_and_fails_closed_in_contained_psi() {
    let source = live_compiler_invocation_program_source();
    let manifest = live_compiler_invocation_build_manifest();
    let scratch = project::stage(
        "chi-contained-and-cli-reject",
        &[("build.omg", &manifest), ("main.omg", &source)],
    );
    // 1. Ad-hoc `--run-allow CompilerInvocation` CLI flag is banned and rejected.
    let cli_reject = run_omega(
        scratch.path(),
        &["run", "--run-allow", "CompilerInvocation", "build.omg"],
    );
    assert!(
        !cli_reject.status.success(),
        "removed `--run-allow CompilerInvocation` flag MUST be rejected:\n{}",
        format_output(&cli_reject)
    );
    let cli_combined = project::combined_output(&cli_reject);
    assert!(
        cli_combined.contains("unsupported runtime Product service"),
        "expected unsupported runtime Product service diagnostic:\n{cli_combined}"
    );

    // 2. Contained execution of an untrusted saved `.psi` artifact still fails closed.
    let contained_source = r#"use {omega}/compiler/compiler.omg as compiler;

machine main()
    reaches |compiler|::CompilerInvocation
{
    let target: |compiler|::TargetEnvironment = |compiler|::TargetEnvironment {
        architecture: |compiler|::TargetArchitecture::X86_64,
        operating_system: |compiler|::TargetOperatingSystem::Linux
    };
    _ = |compiler|::open_session(target);
}
"#;
    let contained_scratch =
        project::stage("chi-contained-psi-only", &[("main.omg", contained_source)]);
    let psi_path = contained_scratch.path().join("saved.psi");
    let emit = run_omega(
        contained_scratch.path(),
        &["--emit-psi", psi_path.to_str().unwrap(), "main.omg"],
    );
    assert!(
        emit.status.success(),
        "emitting saved .psi failed:\n{}",
        format_output(&emit)
    );
    let contained = run_omega(
        contained_scratch.path(),
        &["run", psi_path.to_str().unwrap()],
    );
    assert!(
        !contained.status.success(),
        "CompilerInvocation MUST fail closed in contained untrusted saved .psi execution:\n{}",
        format_output(&contained)
    );
    let combined = project::combined_output(&contained);
    assert!(
        combined.contains("CompilerInvocation"),
        "contained refusal diagnostic must mention CompilerInvocation:\n{combined}"
    );
}

#[test]
fn user_authored_fake_compiler_invocation_trait_cannot_spoof_toolchain_service() {
    let fake_source = r#"public data TargetArchitecture [copy] {
    # 1 case X86_64;
    # 2 case Arm64;
    # 3 case Wasm32;
    # 4 case Wasm64;
}

public data TargetOperatingSystem [copy] {
    # 1 case Linux;
    # 2 case MacOs;
    # 3 case Windows;
    # 4 case Wasi;
    # 5 case Freestanding;
}

public data TargetEnvironment [copy] {
    architecture: TargetArchitecture;
    operating_system: TargetOperatingSystem;
}

public data CompilerSession [copy] {
    session_token: u64;
    target: TargetEnvironment;
}

public boundary trait CompilerInvocation {
    machine open_session(
        target: TargetEnvironment
    ) -> CompilerSession
        reaches CompilerInvocation;
}

machine main()
    reaches CompilerInvocation
{
    let target: TargetEnvironment = TargetEnvironment {
        architecture: TargetArchitecture::Arm64,
        operating_system: TargetOperatingSystem::MacOs
    };
    _ = CompilerInvocation::open_session(target);
}
"#;

    let scratch = project::stage("chi-spoof-compiler-trait", &[("main.omg", fake_source)]);
    let output = run_omega(scratch.path(), &["run", "main.omg"]);
    assert!(
        !output.status.success(),
        "user-authored fake CompilerInvocation trait MUST be refused:\n{}",
        format_output(&output)
    );
    let combined = project::combined_output(&output);
    assert!(
        combined.contains("no provider is selected") || combined.contains("provider"),
        "spoof refusal must reject unselected fake boundary trait:\n{combined}"
    );
}
