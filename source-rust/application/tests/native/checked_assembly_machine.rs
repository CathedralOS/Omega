// We test checked `asm machine` blocks across x86-64 and AArch64: register
// initialization and local-edge contracts, zero-overhead adjacent emission,
// port I/O and software-interrupt authority, modeled Psi system registers, and
// zero-prologue hardware entry images.
#[path = "../support/build_manifest.rs"]
mod build_manifest;
#[path = "../support/observations.rs"]
mod observations;

use observations::project;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

fn stage_source(source: &str) -> TemporaryDirectory {
    project::stage("checked-assembly", &[("main.omg", source)])
}

fn assert_x86_check_succeeds(source: &str) {
    let (output, report) = observations::run(
        &stage_source(source),
        &["--check", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    assert!(output.status.success(), "{report}");
}

fn assert_x86_check_refused(source: &str, expected_fragments: &[&str]) -> String {
    let (output, _report) = observations::run(
        &stage_source(source),
        &["--check", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    project::assert_output_refused(&output, expected_fragments, "x86-64 --check")
}

fn assert_x86_run_silent(source: &str) {
    let (output, report) = observations::run(
        &stage_source(source),
        &["run", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    assert!(
        output.status.success() && output.stdout.is_empty(),
        "{report}"
    );
}

fn emit_and_decode_psi(
    directory: &Path,
    target_name: &str,
    entry_file: &str,
    psi_filename: &str,
) -> CanonicalTerminalArtifact {
    project::assert_omega_succeeds(
        directory,
        &[
            "--emit-psi",
            psi_filename,
            "--target",
            target_name,
            entry_file,
        ],
    );
    let psi_bytes = std::fs::read(directory.join(psi_filename)).unwrap();
    CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap()
}

fn inspect_and_decode_psi(
    source: &str,
    machine_name: &str,
    target_name: &str,
    psi_filename: &str,
) -> CanonicalTerminalArtifact {
    let directory = stage_source(source);
    let (output, report) = observations::run(
        &directory,
        &[
            "psi",
            "inspect",
            "--machine",
            machine_name,
            "--target",
            target_name,
            "--output",
            psi_filename,
        ],
        &["main.omg"],
    );
    assert!(output.status.success(), "{report}");
    let psi_bytes = std::fs::read(directory.path().join(psi_filename)).unwrap();
    CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap()
}

fn has_register_access_event(
    artifact: &CanonicalTerminalArtifact,
    predicate: impl Fn(&terminal_psi::RegisterAccessEvent) -> bool,
) -> bool {
    artifact.view().module().machines.iter().any(|machine| {
        machine.blocks.iter().any(|block| {
            block.operations.iter().any(|operation| {
                matches!(
                    &operation.kind,
                    terminal_psi::OperationKind::RegisterAccess { event, .. } if predicate(event)
                )
            })
        })
    })
}

const ANSWER: &str = r#"
asm machine answer() -> u32 {
    mov eax, 42;
    transition -> finish;

    asm machine finish requires eax == 42u32 { ret; }
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

#[test]
fn a_checked_assembly_return_reaches_its_caller_in_psi_and_native() {
    let result_register = if cfg!(target_arch = "aarch64") {
        "w0"
    } else {
        "eax"
    };
    let source = ANSWER.replace("eax", result_register);
    observations::assert_silent_return(|| stage_source(&source), &["main.omg"]);
}

#[test]
fn the_incoming_register_value_must_prove_the_local_entry_requirement() {
    assert_x86_check_refused(
        &ANSWER.replace("mov eax, 42", "mov eax, 41"),
        &["entry requirement of assembly block", "finish"],
    );
}

#[test]
fn a_working_register_has_no_default_incoming_value() {
    assert_x86_check_refused(
        &ANSWER.replace("mov eax, 42", "mov eax, ecx"),
        &["reads a register before"],
    );
}

#[test]
fn moves_can_only_read_registers_initialized_in_the_same_machine() {
    let source = "asm machine main() { mov eax, 37; mov ecx, eax; ret; }";
    assert_x86_check_succeeds(source);
    for moves in [
        "mov ecx, eax",
        "mov eax, 37; ret; } asm machine other() { mov ecx, eax",
    ] {
        assert_x86_check_refused(
            &source.replace("mov eax, 37; mov ecx, eax", moves),
            &["reads a register before"],
        );
    }
}

/// A machine generic over a value is checked once per value it is applied at,
/// on a copy of its declaration. The copy keeps an assembly block's
/// instructions and its facts: each application proves `bounded` again on
/// its own `value`. The twin moves 11, which the copied `ensures` refuses.
#[test]
fn a_generic_machine_keeps_its_assembly_block_at_each_application() {
    const SPECIALIZED: &str = r#"
use {omega}/language/core/proof/foundation.omg as proof;
let bounded(value: u32): |proof|::Strict<0> = value >= 0 && value <= 10;
asm machine specialized<const Instance: u64>() -> u32
requires bounded(7)
ensures bounded(result + 0) && result == 9
{
    mov eax, 9;
    ret;
}
machine main() crashes? Trap {
    let first: u32 = specialized::<1>();
    let second: u32 = specialized::<2>();
    transition first == 9 && second == 9 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_x86_check_succeeds(SPECIALIZED);
    assert_x86_check_refused(
        &SPECIALIZED.replace("mov eax, 9", "mov eax, 11"),
        &["ensures", "specialized"],
    );
}

#[test]
fn the_artifact_retains_the_local_edge_and_its_discharged_precondition() {
    use terminal_psi::AssemblyExitConstraint::{Adjacent, ScalarReturn};

    let scratch = stage_source(ANSWER);
    let artifact = emit_and_decode_psi(scratch.path(), "linux_x86_64", "main.omg", "answer.psi");
    let module = artifact.view().module();
    let answer = module
        .machines
        .iter()
        .find(|machine| {
            machine
                .blocks
                .iter()
                .any(|block| matches!(block.assembly_exit, Some(ScalarReturn(_))))
        })
        .expect("checked assembly return in the published program");
    let [start, finish] = answer.blocks.as_slice() else {
        panic!("two local blocks");
    };
    let Some(Adjacent { target, registers }) = &start.assembly_exit else {
        panic!("adjacent local transfer");
    };
    assert_eq!(*target, finish.id);
    assert_eq!(
        registers.iter().map(|view| view.name()).collect::<Vec<_>>(),
        ["eax"]
    );
    let Some(ScalarReturn(view)) = finish.assembly_exit else {
        panic!("checked scalar return");
    };
    assert_eq!(view.name(), "eax");
    assert!(
        module
            .proofs
            .scalar_block_invariants
            .iter()
            .any(|invariant| invariant.machine == answer.id
                && invariant.header == finish.id
                && invariant.arrivals.len() == 1)
    );
}

const NO_INLINING_BUILD: &str = r#"
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "assembly_return" };
    Optimizations::disable(@mutable plan.optimizations, Optimization::SelectedAcyclicCallInlining);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#;

#[test]
fn an_adjacent_edge_emits_no_jump_or_register_setup() {
    let scratch = project::stage(
        "adjacent-edge-no-inline",
        &[("build.omg", NO_INLINING_BUILD), ("main.omg", ANSWER)],
    );
    assert_immediate_return_image(
        scratch.path(),
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
        &[42],
    );
}

#[test]
fn address_of_retains_leaf_instructions_without_an_explicit_code_layout_query() {
    let source = r#"
asm machine answer() -> u32
    verbatim
{
    nop;
    mov eax, 42;
}

machine main() crashes? Trap {
    let entry: address = address_of::<answer>();
    transition entry != 0 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let scratch = stage_source(source);
    let image = build_linux_x86_64_image(scratch.path(), &["main.omg"]);
    let leaf = [0x90, 0xb8, 42, 0, 0, 0, 0xc3];
    assert!(image.windows(leaf.len()).any(|bytes| bytes == leaf));
}

#[test]
fn selecting_call_inlining_inlines_ordinary_semantic_asm_machine() {
    let build_source = build_manifest::hosted_application_manifest(
        "assembly_return",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &["SelectedAcyclicCallInlining"],
        &[],
        "",
    );
    let scratch = project::stage(
        "inlined-checked-assembly",
        &[("build.omg", &build_source), ("main.omg", ANSWER)],
    );
    let image = build_linux_x86_64_image(
        scratch.path(),
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(
        !image_has_direct_call_to_immediate_return(&image, &[42]),
        "ordinary semantic asm machine should inline under SelectedAcyclicCallInlining instead of emitting an out-of-line call"
    );
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        project::assert_executable_exit(
            &scratch.path().join("image").join("assembly_return"),
            0,
            "inlined checked assembly executable",
        );
    }
}

fn build_linux_x86_64_image(directory: &Path, inputs: &[&str]) -> Vec<u8> {
    let mut arguments = vec!["build", "--target", "linux_x86_64", "--build-dir", "image"];
    arguments.extend_from_slice(inputs);
    let report = project::assert_omega_succeeds(directory, &arguments);
    let executable = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .expect("published native executable");
    std::fs::read(directory.join(executable)).unwrap()
}

fn image_has_direct_call_to_immediate_return(
    image_bytes: &[u8],
    expected_immediates: &[u32],
) -> bool {
    let called_bodies = image_bytes
        .windows(5)
        .enumerate()
        .filter_map(|(offset, call)| {
            if call[0] != 0xe8 {
                return None;
            }
            let displacement = i32::from_le_bytes(call[1..].try_into().unwrap());
            let start = (offset + 5).checked_add_signed(displacement as isize)?;
            image_bytes.get(start..)
        });
    called_bodies.into_iter().any(|callee| {
        expected_immediates
            .iter()
            .try_fold(callee, |remaining, &value| {
                after_write_to_eax(remaining, value)
            })
            .is_some_and(|tail| tail.first() == Some(&0xc3))
    })
}

fn assert_immediate_return_image(directory: &Path, inputs: &[&str], expected_immediates: &[u32]) {
    let image_bytes = build_linux_x86_64_image(directory, inputs);
    // Follow a direct CALL in the image. Its destination begins with the
    // authored immediate write and the very next byte starts RET. A branch or
    // register copy at `finish` breaks this assertion even if main still exits 0.
    assert!(
        image_has_direct_call_to_immediate_return(&image_bytes, expected_immediates),
        "no direct call reaches the required consecutive register writes and RET"
    );
}

// The emitter can use either the register-immediate or r/m-immediate MOV,
// including a full-width move with the same zero-extended result.
fn after_write_to_eax(bytes: &[u8], value: u32) -> Option<&[u8]> {
    for prefix in [&[0xb8][..], &[0xc7, 0xc0], &[0x48, 0xc7, 0xc0]] {
        if let Some(rest) = bytes
            .strip_prefix(prefix)
            .and_then(|rest| rest.strip_prefix(&value.to_le_bytes()[..]))
        {
            return Some(rest);
        }
    }
    bytes
        .strip_prefix(&[0x48, 0xb8][..])?
        .strip_prefix(&u64::from(value).to_le_bytes()[..])
}

#[cfg(target_arch = "x86_64")]
#[test]
fn a_register_overwritten_after_a_local_edge_retains_both_versions() {
    let source = ANSWER.replace("mov eax, 42;", "mov eax, 1;").replace(
        "requires eax == 42u32 { ret; }",
        "requires eax == 1u32 { mov eax, 42; ret; }",
    );
    let scratch = project::stage(
        "overwritten-register-no-inline",
        &[("build.omg", NO_INLINING_BUILD), ("main.omg", &source)],
    );
    assert_immediate_return_image(
        scratch.path(),
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
        &[1, 42],
    );
    observations::assert_silent_return(|| stage_source(&source), &["main.omg"]);
    assert_x86_check_refused(
        &source.replace("mov eax, 1;", "mov eax, 2;"),
        &["entry requirement of assembly block", "finish"],
    );
}

const PORT_WRITES: &str = r#"
use {omega}/language/core/hardware/assembly.omg;
asm machine send(port: u16, byte: u8) reaches |assembly|::PortIo {
    out 0x0040u16, byte;
    out port, byte;
    ret;
}
asm machine slave() reaches |assembly|::PortIo {
    out 0x00a0u16, 0x31u8;
    ret;
}
public machine acknowledge() reaches |assembly|::PortIo {
    slave();
    send(0x0020u16, 0x20u8);
}
"#;

fn inspect_port_writes(
    source: &str,
    target_name: &str,
) -> (TemporaryDirectory, std::process::Output, String) {
    let scratch = stage_source(source);
    let (output, report) = observations::run(
        &scratch,
        &[
            "psi",
            "inspect",
            "--machine",
            "acknowledge",
            "--target",
            target_name,
            "--output",
            "ports.psi",
        ],
        &["main.omg"],
    );
    (scratch, output, report)
}

fn assert_port_write_refused(source: &str, expected_fragments: &[&str]) -> String {
    let (_, output, report) = inspect_port_writes(source, "uefi_x86_64");
    project::assert_output_refused(&output, expected_fragments, "port-write inspect");
    report
}

#[test]
fn port_writes_retain_their_operands_and_require_an_x86_environment() {
    use terminal_interpreter::{
        TerminalProgram, TerminalRuntimeSupplyRequest, terminal_target_context,
    };

    let (scratch, output, report) = inspect_port_writes(PORT_WRITES, "uefi_x86_64");
    assert!(output.status.success(), "{report}");
    let mut instructions = report
        .lines()
        .filter(|line| line.contains("kind=PortWrite "));
    let immediate = instructions.next().expect("one immediate port write");
    let port_service = report
        .lines()
        .find_map(|line| {
            let declaration = line.strip_prefix("service id=service:")?;
            let (service, identity) = declaration.split_once(" identity=")?;
            (identity == r"trait-application(declaration(nominal\(toolchain-owner\,path\(PortIo\)\)),arguments(),lifetimes()) parents=[]")
                .then_some(service)
        })
        .expect("the genuine core PortIo service");
    assert!(
        immediate.contains(&format!("service=service:{port_service} service_identity="))
            && immediate.ends_with("port=0x00a0 value=0x31"),
        "{report}"
    );
    assert!(instructions.next().is_none(), "{report}");
    let register_service = format!("service: Some(ServiceId({port_service})), event: PortWrite {{");
    let register_writes = report
        .lines()
        .filter(|line| line.contains("kind=RegisterAccess ") && line.contains(&register_service))
        .count();
    assert_eq!(register_writes, 2, "{report}");

    let bytes = std::fs::read(scratch.path().join("ports.psi")).unwrap();
    let artifact = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let module = artifact.view().module();
    let (sender, writes) = module
        .machines
        .iter()
        .find_map(|machine| {
            let writes = machine
                .operations()
                .filter_map(|operation| match operation.kind {
                    terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::PortWrite { port, value },
                        ..
                    } => Some((port, value)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            (!writes.is_empty()).then_some((machine, writes))
        })
        .expect("the machine that writes its arguments");
    let [port, byte] = sender.parameters.as_slice() else {
        panic!("expected a port and byte input");
    };
    let fixed = sender
        .operations()
        .find(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(0x40),
                }
            )
        })
        .and_then(|operation| operation.result.as_scalar())
        .expect("the literal PIT channel port");
    assert_eq!(writes, [(fixed.id, byte.id), (port.id, byte.id)]);
    let authorized = psi_authorization::authorize_terminal_artifact(
        Arc::new(artifact),
        Some(&psi_authorization::HostProducerTrust::accept(
            "test compiler",
        )),
    )
    .unwrap();
    let terminal_program = TerminalProgram::admit(&authorized);
    for (target_name, compatible) in [("uefi_x86_64", true), ("linux_arm64", false)] {
        let target_context = terminal_target_context(authorized.artifact().view(), target_name);
        let supplies = terminal_program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                target_machines: Some(&target_context),
                target_layouts: None,
                native_code_layouts: None,
                memory_ordering: None,
                x86_flags: None,
            })
            .unwrap();
        let requirements = terminal_program.execution_requirements(
            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&supplies),
        );
        if compatible {
            requirements.unwrap();
        } else {
            assert!(
                matches!(
                    requirements,
                    Err(
                        terminal_interpreter::TerminalInterpretError::UnsupportedSemanticVariant(
                            "assembly catalog target requirement is not established by the target environment"
                        )
                    )
                ),
                "{requirements:?}"
            );
        }
    }
}

#[test]
fn port_writes_require_the_catalog_operand_width() {
    assert_port_write_refused(
        &PORT_WRITES.replace("0x31u8", "0x31u16"),
        &["scalar carrier `u16`", "context requires `u8`"],
    );
}

#[test]
fn a_port_write_infers_its_service_when_the_ceiling_is_omitted() {
    let source = PORT_WRITES.replace(" reaches |assembly|::PortIo", "");
    let (_, output, report) = inspect_port_writes(&source, "uefi_x86_64");
    assert!(
        output.status.success() && report.contains("kind=PortWrite "),
        "{report}"
    );
}

#[test]
fn an_unrelated_service_cannot_authorize_a_port_write() {
    let source = PORT_WRITES
        .replace(
            "use {omega}/language/core/hardware/assembly.omg;",
            "use {omega}/language/core/hardware/assembly.omg;\npublic boundary trait Other {}",
        )
        .replace("reaches |assembly|::PortIo", "reaches Other");
    let report = assert_port_write_refused(
        &source,
        &["assembly operation reaches PortIo outside this machine's authored service ceiling"],
    );
    assert!(!report.contains("defect of the checker"), "{report}");
}

#[test]
fn a_port_operand_cannot_read_an_uninitialized_register() {
    let source = r#"
use {omega}/language/core/hardware/assembly.omg;
public asm machine acknowledge() reaches |assembly|::PortIo {
    out 0x20u16, (eax as u8);
    ret;
}
"#;
    assert_port_write_refused(source, &["register before"]);
}

#[test]
fn only_clobbered_register_values_expire_after_the_port_write() {
    let source = r#"
use {omega}/language/core/hardware/assembly.omg;
public asm machine acknowledge() reaches |assembly|::PortIo {
    mov ebx, 7; out 0x20u16, 0x20u8; mov ecx, ebx;
    ret;
}
"#;
    let (_, accepted, report) = inspect_port_writes(source, "uefi_x86_64");
    assert!(accepted.status.success(), "{report}");
    assert_port_write_refused(&source.replace("ebx", "eax"), &["register before"]);
}

#[test]
fn register_aliases_share_one_value_across_widths_and_saved_psi() {
    for (target, wide, narrow, increment) in [
        ("windows_x86_64", "rax", "eax", "add eax, 1"),
        ("linux_arm64", "x0", "w0", "adds w0, w0, 1"),
    ] {
        let source = format!(
            r#"
asm machine increment(seed: u64) -> u64 {{
    mov {wide}, seed;
    {increment};
    ret;
}}
machine main() crashes? Trap {{
    let entry: address = address_of::<increment>();
    let first: u64 = increment(4294967300u64);
    let second: u64 = increment(8589934591u64);
    transition entry != 0 && first == 5 && second == 0 {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
        );
        let directory = stage_source(&source);
        project::assert_omega_succeeds(directory.path(), &["run", "--target", target, "main.omg"]);
        let _artifact = emit_and_decode_psi(directory.path(), target, "main.omg", "alias.psi");
        project::assert_omega_succeeds(directory.path(), &["run", "--target", target, "alias.psi"]);
        project::assert_omega_succeeds(
            directory.path(),
            &["build", "--target", target, "main.omg"],
        );
        for (invalid, reason) in [
            (
                source.replace(&format!("mov {wide}, seed;"), ""),
                "register before",
            ),
            (
                source.replace(increment, &format!("mov {narrow}, {wide}")),
                "matching register widths",
            ),
            (
                source.replace(
                    "-> u64 {",
                    &format!("-> u64 registers {wide} = seed, {narrow} = 0u32 {{"),
                ),
                "more than once",
            ),
        ] {
            let (output, _) = observations::run(
                &stage_source(&invalid),
                &["--check", "--target", target],
                &["main.omg"],
            );
            project::assert_output_refused(&output, &[reason], target);
        }
    }
}

fn check_assembly_program(directory: &Path, target: &str, entry: &str) {
    project::assert_omega_succeeds(directory, &["run", "--target", target, entry]);
    let _artifact = emit_and_decode_psi(directory, target, entry, "assembly.psi");
    project::assert_omega_succeeds(directory, &["run", "--target", target, "assembly.psi"]);
    project::assert_omega_succeeds(directory, &["build", "--target", target, entry]);
}

#[test]
fn arm_carry_is_no_borrow_and_high_product_uses_both_old_words() {
    let source = r#"
asm machine combine(seed: u64) -> u64 {
    mov x0, seed;
    mov x1, 1;
    subs x2, x0, x1;
    umulh x2, x0, x1;
    adcs x0, x0, x1;
    ret;
}
asm machine square(seed: u64) -> u64 {
    mov x0, seed;
    umulh x0, x0, x0;
    ret;
}
machine main() crashes? Trap {
    let below: u64 = combine(0u64);
    let equal: u64 = combine(1u64);
    let wrapped: u64 = combine(18446744073709551615u64);
    let high: u64 = square(18446744073709551615u64);
    transition below == 1 && equal == 3 && wrapped == 1 && high == 18446744073709551614u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let target = "linux_arm64";
    check_assembly_program(stage_source(source).path(), target, "main.omg");
    for (invalid, reason) in [
        (source.replace("subs x2, x0, x1;", ""), "register before"),
        (
            source.replace("umulh x0, x0, x0", "umulh w0, w0, w0"),
            "same-width register",
        ),
        (
            source.replace("adcs x0, x0, x1", "adcs x0, x0, 1"),
            "register",
        ),
    ] {
        let (output, _) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", target],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &[reason], target);
    }
}

#[test]
fn immediate_shifts_mask_counts_and_publish_only_defined_status() {
    let source = r#"
asm machine carry(seed: u32) -> u32 {
    mov eax, seed;
    mov ecx, 77;
    shl eax, 33;
    cmovc eax, ecx;
    ret;
}
asm machine rotated(seed: u32) -> u32 {
    mov eax, seed;
    mov ecx, 55;
    cmp eax, eax;
    rol eax, 1;
    ror eax, 2;
    shr eax, 32;
    cmovne eax, ecx;
    ret;
}
asm machine sign(seed: u64) -> u64 {
    mov rax, seed;
    sar rax, 63;
    ret;
}
machine main() crashes? Trap {
    let taken: u32 = carry(2147483649u32);
    let clear: u32 = carry(2u32);
    let word: u32 = rotated(1u32);
    let negative: u64 = sign(9223372036854775808u64);
    transition taken == 77u32 && clear == 4u32 && word == 2147483648u32 && negative == 18446744073709551615u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    assert_x86_check_refused(
        &source.replace("shl eax, 33", "shl eax, 256"),
        &["in-range shift count"],
    );
    assert_x86_check_refused(
        &source.replace("cmovne eax, ecx", "cmovo eax, ecx"),
        &["register before"],
    );
    assert_x86_check_refused(&source.replace("cmp eax, eax;", ""), &["register before"]);
}

#[test]
fn x86_products_preserve_independent_chains_and_require_target_features() {
    let build = r#"
use main.omg as app;
use {omega}/language/core/hardware/x86_64.omg as chip;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "chains" };
    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Adx, policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_x86_64[1] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Bmi2, policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_x86_64[2] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Lzcnt, policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_x86_64[3] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Bmi1, policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_x86_64[4] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Popcnt, policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let shifts = r#"
asm machine counts(seed: u32) -> u32 {
    mov eax, seed;
    mov ecx, 99;
    lzcnt edx, eax;
    cmovc edx, ecx;
    tzcnt ebx, eax;
    cmovz ebx, ecx;
    popcnt eax, eax;
    cmovp eax, ecx;
    add eax, edx;
    add eax, ebx;
    ret;
}
asm machine rotate(seed: u32, distance: u32) -> u32 {
    mov eax, seed;
    mov ebx, distance;
    cmp eax, eax;
    shlx eax, eax, ebx;
    sarx ebx, eax, ebx;
    shrx eax, eax, ebx;
    rorx eax, ebx, 255;
    cmovne eax, ebx;
    ret;
}
machine main() crashes? Trap {
    let result: u32 = rotate(1073741824u32, 33u32);
    let zero: u32 = counts(0u32);
    let odd: u32 = counts(1u32);
    let even: u32 = counts(12u32);
    transition result == 2147483649u32 && zero == 131u32 && odd == 131u32 && even == 32u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let source = r#"
asm machine combine(seed: u64) -> u64 {
    mov rax, seed;
    mov rbx, 1;
    add rax, rbx;
    mov rdx, seed;
    mov rax, seed;
    mulx rdx, rax, rax;
    adcx rax, rdx;
    adox rax, rdx;
    ret;
}
machine main() crashes? Trap {
    let carry: u64 = combine(18446744073709551615u64);
    let overflow: u64 = combine(9223372036854775807u64);
    transition carry == 18446744073709551614u64 && overflow == 9223372036854775808u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let stage = |source: &str, build: &str| {
        project::stage(
            "checked-chains",
            &[("main.omg", source), ("build.omg", build)],
        )
    };
    let target = "linux_x86_64";
    check_assembly_program(stage(source, build).path(), target, "build.omg");
    check_assembly_program(stage(shifts, build).path(), target, "build.omg");
    for (invalid, settings, reason) in [
        (
            shifts.replace("255;", "256;"),
            build.to_owned(),
            "in-range shift count",
        ),
        (
            shifts.replace("255;", "ebx;"),
            build.to_owned(),
            "in-range shift count",
        ),
        (
            shifts.replace("shrx eax, eax, ebx", "shrx eax, eax, 1"),
            build.to_owned(),
            "in-range shift count",
        ),
        (
            shifts.to_owned(),
            build.replace("Guaranteed", "Disabled"),
            "disabled CPU feature",
        ),
        (
            shifts.replace("cmovc edx", "cmovo edx"),
            build.to_owned(),
            "register before",
        ),
        (
            source.replace("mov rdx, seed;", ""),
            build.to_owned(),
            "register before",
        ),
        (
            source.replace("mulx rdx, rax", "mulx rax, rax"),
            build.to_owned(),
            "distinct physical",
        ),
        (
            source.replace("add rax, rbx;", ""),
            build.to_owned(),
            "register before",
        ),
        (
            source.to_owned(),
            build.replace("Guaranteed", "Disabled"),
            "disabled CPU feature",
        ),
    ] {
        let (output, _) = observations::run(
            &stage(&invalid, &settings),
            &["--check", "--target", target],
            &["build.omg"],
        );
        project::assert_output_refused(&output, &[reason], target);
    }
}

#[test]
fn recognized_forms_without_a_modeled_event_refuse_before_execution() {
    let serialization = "requires a modeled instruction serialization event";
    let cache = "requires a modeled cache effect and execution environment";
    for (target, mnemonic, reason) in [
        ("linux_x86_64", "serialize", serialization),
        ("linux_arm64", "isb", serialization),
        ("linux_x86_64", "invd", cache),
        ("linux_x86_64", "wbinvd", cache),
        ("linux_x86_64", "wbnoinvd", cache),
    ] {
        let source =
            format!("asm machine body() {{ {mnemonic}; ret; }}\nmachine main() {{ body(); }}");
        let (output, _) = observations::run(
            &stage_source(&source),
            &["--check", "--target", target],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &[reason], mnemonic);
    }
}

#[test]
fn semantic_arithmetic_cannot_promise_an_exact_encoding() {
    let source = r#"
asm machine increment(seed: u32) -> u32 {
    mov eax, seed;
    add eax, 1;
    ret;
}
machine main() {
    _ = increment(2);
}
"#;
    assert_x86_check_succeeds(source);
    assert_x86_check_refused(
        &source.replace("-> u32 {", "-> u32 verbatim {"),
        &["verbatim", "arithmetic"],
    );
}

#[test]
fn logical_word_forms_observe_old_sources_and_preserve_arm_flags() {
    for (target, body) in [
        (
            "linux_x86_64",
            "mov rax, 15; mov rcx, 10; and rax, rcx; or rax, 16; xor rax, rcx; ret;",
        ),
        (
            "linux_arm64",
            "mov x0, 15; mov x1, 10; mov x2, 16; cmp x0, x0; and x0, x1, x0; orr x0, x2, x0; eor x0, x1, x0; add x0, x0, 1; sub x0, x0, 1; b.eq done; transition -> wrong; asm machine wrong { mov x0, 0; ret; } asm machine done { ret; }",
        ),
    ] {
        let source = format!(
            r#"
asm machine bits() -> u64 {{
    {body}
}}
machine main() crashes? Trap {{
    let result: u64 = bits();
    transition result == 16 {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
        );
        let directory = stage_source(&source);
        check_assembly_program(directory.path(), target, "main.omg");
        let invalid = source
            .replace("xor rax, rcx", "xor rax, ecx")
            .replace("eor x0, x1, x0", "eor x0, x1, 3");
        let (output, _) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", target],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &["source"], target);
    }
}

#[test]
fn scalar_transforms_use_the_selected_word_width_and_snapshot_the_count() {
    for (target, body, expected, invalid) in [
        (
            "linux_x86_64",
            "mov eax, 16909060; cmp eax, eax; bswap eax; not eax; jne wrong;",
            !0x0403_0201u32,
            "bswap eax, eax",
        ),
        (
            "linux_arm64",
            "mov w0, 1; mov w1, 33; cmp w0, w0; rbit w0, w0; asr w0, w0, 31; lsl w1, w0, w1; mvn w0, w1; rev w0, w0; clz w0, w0; mul w0, w0, w0; lsr w0, w0, 1; ror w0, w0, 0; b.ne wrong;",
            24u32,
            "asr w0, w0, 32",
        ),
    ] {
        let (result, valid) = if target == "linux_arm64" {
            ("w0", "asr w0, w0, 31")
        } else {
            ("eax", "bswap eax")
        };
        let source = format!(
            r#"
asm machine bits() -> u32 {{
    {body}
    transition -> done;
    asm machine done {{ ret; }}
    asm machine wrong {{ mov {result}, 0; ret; }}
}}
machine main() crashes? Trap {{
    let value: u32 = bits();
    transition value == {expected}u32 {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}"#
        );
        check_assembly_program(stage_source(&source).path(), target, "main.omg");
        let (output, _) = observations::run(
            &stage_source(&source.replace(valid, invalid)),
            &["--check", "--target", target],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &["word operation requires"], target);
    }
}

#[test]
fn arm_division_is_total_and_preserves_flags() {
    let source = r#"
asm machine signed(dividend: u32, divisor: u32) -> u32 {
    mov w0, divisor;
    mov w1, dividend;
    cmp w1, w1;
    sdiv w0, w1, w0;
    csel w0, w0, w1, eq;
    ret;
}
asm machine unsigned(dividend: u64, divisor: u64) -> u64 {
    mov x0, dividend;
    mov x1, divisor;
    udiv x0, x0, x1;
    ret;
}
machine main() crashes? Trap {
    let minimum: u32 = signed(2147483648u32, 4294967295u32);
    let truncated: u32 = signed(4294967289u32, 2);
    let none: u32 = signed(4294967295u32, 0);
    let wide: u64 = unsigned(18446744073709551615u64, 3);
    let empty: u64 = unsigned(7, 0);
    transition minimum == 2147483648u32 && truncated == 4294967293u32 && none == 0 && wide == 6148914691236517205u64 && empty == 0 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_arm64", "main.omg");
}

#[test]
fn register_rotates_reduce_the_count_modulo_the_word_size() {
    let source = r#"
asm machine rotate(input: u64, count: u64) -> u64 {
    mov x1, input;
    mov x0, count;
    rorv x0, x1, x0;
    ret;
}
machine main() crashes? Trap {
    let identity: u64 = rotate(33, 64);
    let wrapped: u64 = rotate(1, 65);
    let limit: u64 = rotate(1, 63);
    transition identity == 33 && wrapped == 9223372036854775808u64 && limit == 2 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_arm64", "main.omg");
    let (output, _) = observations::run(
        &stage_source(&source.replace("rorv x0, x1, x0", "rorv x0, x1, 1")),
        &["--check", "--target", "linux_arm64"],
        &["main.omg"],
    );
    project::assert_output_refused(&output, &["word operation requires"], "linux_arm64");
}

#[test]
fn conditional_bytes_require_tracked_writable_storage() {
    let source = r#"
asm machine write_bit(output: @mutable u8, first: u32, second: u32) {
    mov eax, first;
    mov ecx, second;
    cmp eax, ecx;
    setge $output;
    ret;
}
machine main() crashes? Trap {
    mutable first: u8 = 9u8;
    mutable second: u8 = 9u8;
    write_bit(@mutable first, 4294967295u32, 1);
    write_bit(@mutable second, 1, 1);
    transition first == 0u8 && second == 1u8 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    assert_x86_check_refused(
        &source.replace("setge $output", "setge eax"),
        &["tracked memory place"],
    );
    assert_x86_check_refused(
        &source.replace("setge $output", "setge al"),
        &["tracked memory place"],
    );
}

#[test]
fn checked_atomic_updates_share_prior_values_and_enforce_the_cell_type() {
    let source = r#"
data State { counter: AtomicU32; }
asm machine update(state: @mutable State, value: u32) -> u32 {
    mov eax, value;
    xchg state.counter, eax;
    lock.xadd state.counter, eax;
    mov edx, 17;
    cmovc eax, edx;
    ret;
}
machine main() crashes? Trap {
    mutable state: State;
    state.counter.store(10u32, GlobalOrder);
    let prior: u32 = update(@mutable state, 4u32);
    let after: u32 = state.counter.load(GlobalOrder);
    let wrapped: u32 = update(@mutable state, 4294967295u32);
    let final_value: u32 = state.counter.load(GlobalOrder);
    transition prior == 4u32 && after == 14u32 && wrapped == 17u32 && final_value == 13u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    for invalid in [
        source.replace("lock.xadd", "xadd"),
        source.replace("xchg state.counter, eax", "xchg state.counter, rax"),
        source.replace("lock.xadd state.counter", "lock.xadd value"),
        source.replace("mov eax, value;", ""),
    ] {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_x86_64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn compare_exchange_observes_once_and_sets_x86_comparison_flags() {
    let source = r#"
data State { counter: AtomicU32; }
asm machine attempt(state: @mutable State, expected: u32, proposed: u32) -> u32 {
    mov eax, expected;
    mov edx, proposed;
    lock.cmpxchg state.counter, edx;
    mov ecx, 111;
    cmovz eax, ecx;
    mov ecx, 222;
    cmovb eax, ecx;
    ret;
}
machine main() crashes? Trap {
    mutable state: State;
    state.counter.store(10u32, GlobalOrder);
    let hit: u32 = attempt(@mutable state, 10u32, 42u32);
    let less: u32 = attempt(@mutable state, 2u32, 3u32);
    let greater: u32 = attempt(@mutable state, 64u32, 5u32);
    let after: u32 = state.counter.load(GlobalOrder);
    transition hit == 111u32 && less == 222u32 && greater == 42u32 && after == 42u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    for invalid in [
        source.replace("lock.cmpxchg", "cmpxchg"),
        source.replace("mov eax, expected;", ""),
        source.replace("state.counter, edx", "state.counter, rdx"),
        source.replace("lock.cmpxchg state.counter", "lock.cmpxchg expected"),
    ] {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_x86_64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn arm_atomic_updates_require_lse_and_preserve_old_values() {
    let source = r#"
data State { counter: AtomicU64; }
asm machine update(state: @mutable State, value: u64) -> u64 {
    mov x0, value;
    swpal x0, x1, state.counter;
    ldadda x1, x0, state.counter;
    stclrl x0, state.counter;
    ret;
}
machine main() crashes? Trap {
    mutable state: State;
    state.counter.store(10u64, GlobalOrder);
    let prior: u64 = update(@mutable state, 4u64);
    let after: u64 = state.counter.load(GlobalOrder);
    transition prior == 4u64 && after == 10u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let build = r#"
use main.omg as app;
use {omega}/language/core/hardware/aarch64.omg as chip;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "updates" };
    builder.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Lse, policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}
"#;
    let compare = r#"
data State { counter: AtomicU64; }
asm machine attempt(state: @mutable State, expected: u64, proposed: u64) -> u64 {
    mov x0, expected;
    mov x1, proposed;
    casal x0, x1, state.counter;
    ret;
}
machine main() crashes? Trap {
    mutable state: State;
    state.counter.store(10u64, GlobalOrder);
    let hit: u64 = attempt(@mutable state, 10u64, 42u64);
    let miss: u64 = attempt(@mutable state, 11u64, 15u64);
    let after: u64 = state.counter.load(GlobalOrder);
    transition hit == 10u64 && miss == 42u64 && after == 42u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let stage = |source: &str, plan: &str| {
        project::stage(
            "checked-atomic",
            &[("main.omg", source), ("build.omg", plan)],
        )
    };
    for program in [source, compare] {
        check_assembly_program(stage(program, build).path(), "linux_arm64", "build.omg");
        let (output, report) = observations::run(
            &stage(program, &build.replace("Guaranteed", "Disabled")),
            &["--check", "--target", "linux_arm64"],
            &["build.omg"],
        );
        assert!(
            !output.status.success() && report.contains("disabled CPU feature"),
            "{report}"
        );
    }
}

#[test]
fn x86_products_use_the_original_pair_and_invalidate_unrelated_status() {
    let source = r#"
asm machine top(left: u64, right: u64) -> u64 {
    mov rax, left;
    mov rdx, right;
    mul rdx;
    mov rax, rdx;
    ret;
}
asm machine signed_top(left: u64, right: u64) -> u64 {
    mov rax, left;
    mov rdx, right;
    imul rdx;
    mov rax, rdx;
    ret;
}
asm machine low(left: u32, right: u32) -> u32 {
    mov eax, left;
    mov ecx, right;
    imul eax, ecx;
    mov edx, 17;
    cmovo eax, edx;
    ret;
}
machine main() crashes? Trap {
    let high: u64 = top(18446744073709551615u64, 3u64);
    let negative: u64 = signed_top(18446744073709551615u64, 3u64);
    let fits: u32 = low(4294967295u32, 3u32);
    let overflow: u32 = low(2147483648u32, 4294967295u32);
    transition high == 2u64 && negative == 18446744073709551615u64 && fits == 4294967293u32 && overflow == 17u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    for invalid in [
        source
            .replace("imul eax, ecx;", "cmp eax, ecx; imul eax, ecx;")
            .replace("cmovo", "cmovz"),
        source.replace("mov rax, left;", ""),
        source.replace("imul eax, ecx;", "imul eax, rcx;"),
    ] {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_x86_64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn x86_double_width_div_and_idiv_check_results_traps_and_refusals() {
    let source = r#"
data Pair32 [copy] {
    quotient: u32;
    remainder: u32;
}
data Pair64 [copy] {
    quotient: u64;
    remainder: u64;
}

asm machine div32_proved(high: u32, low: u32, divisor: u32, out_rem: @mutable u32) -> u32
requires divisor != 0 && high < divisor
{
    mov edx, high;
    mov eax, low;
    mov ecx, divisor;
    div ecx;
    mov $out_rem, edx;
    ret;
}

asm machine div32_alias_edx(high: u32, low: u32, out_rem: @mutable u32) -> u32
crashes? Trap
{
    mov edx, high;
    mov eax, low;
    div edx;
    mov $out_rem, edx;
    ret;
}

asm machine div64_proved(high: u64, low: u64, divisor: u64, out_rem: @mutable u64) -> u64
requires divisor != 0 && high < divisor
{
    mov rdx, high;
    mov rax, low;
    mov rcx, divisor;
    div rcx;
    mov $out_rem, rdx;
    ret;
}

asm machine div64_trapping(high: u64, low: u64, divisor: u64, out_rem: @mutable u64) -> u64
crashes? Trap
{
    mov rdx, high;
    mov rax, low;
    mov rcx, divisor;
    div rcx;
    mov $out_rem, rdx;
    ret;
}

asm machine idiv32_trapping(high: u32, low: u32, divisor: u32, out_rem: @mutable u32) -> u32
crashes? Trap
{
    mov edx, high;
    mov eax, low;
    mov ecx, divisor;
    idiv ecx;
    mov $out_rem, edx;
    ret;
}

asm machine idiv64_trapping(high: u64, low: u64, divisor: u64, out_rem: @mutable u64) -> u64
crashes? Trap
{
    mov rdx, high;
    mov rax, low;
    mov rcx, divisor;
    idiv rcx;
    mov $out_rem, rdx;
    ret;
}

asm machine idiv64_alias_rax(high: u64, low: u64, out_rem: @mutable u64) -> u64
crashes? Trap
{
    mov rdx, high;
    mov rax, low;
    idiv rax;
    mov $out_rem, rdx;
    ret;
}

machine main() crashes? Trap {
    mutable rem32: u32 = 0u32;
    // (1 * 2^32 + 5) / 3 = 1431655767 rem 0
    let q32: u32 = div32_proved(1u32, 5u32, 3u32, @mutable rem32);

    // Aliasing divisor with `edx`: (0 * 2^32 + 20) / 0 would trap; use non-zero `high = 2` -> wait: high >= high traps!
    // So use `div32_alias_edx` only for valid aliasing? Note `high == divisor` ALWAYS overflows unsigned `div edx`,
    // whereas `idiv64_alias_rax` with `high = 0, low = 5` computes `(0:5) / 5 = 1 rem 0`!
    mutable rem_alias: u64 = 99u64;
    let q_alias: u64 = idiv64_alias_rax(0u64, 5u64, @mutable rem_alias);

    // 64-bit unsigned double-width division exercising Knuth 2-digit normalization & correction:
    // (0x7fff_ffff_ffff_fffe * 2^64 + 0xffff_ffff_ffff_ffff) / 0x8000_0000_0000_0001
    // = 0xffff_ffff_ffff_fffc rem 3
    mutable rem64: u64 = 0u64;
    let q64: u64 = div64_proved(
        9223372036854775806u64,
        18446744073709551615u64,
        9223372036854775809u64,
        @mutable rem64
    );

    // 32-bit signed IDIV: (-7) / 3 = -2 (0xfffffffe) rem -1 (0xffffffff), and (-2^32 - 1) / 2 = INT32_MIN rem -1.
    mutable srem32_a: u32 = 0u32;
    let sq32_a: u32 = idiv32_trapping(4294967295u32, 4294967289u32, 3u32, @mutable srem32_a);
    mutable srem32_b: u32 = 0u32;
    let sq32_b: u32 = idiv32_trapping(4294967294u32, 4294967295u32, 2u32, @mutable srem32_b);

    // 64-bit signed IDIV: (-7) / (-3) = 2 rem -1, and INT64_MIN / 1 = INT64_MIN rem 0.
    mutable srem64_a: u64 = 0u64;
    let sq64_a: u64 = idiv64_trapping(
        18446744073709551615u64,
        18446744073709551609u64,
        18446744073709551613u64,
        @mutable srem64_a
    );
    mutable srem64_b: u64 = 77u64;
    let sq64_b: u64 = idiv64_trapping(
        18446744073709551615u64,
        9223372036854775808u64,
        1u64,
        @mutable srem64_b
    );

    transition q32 == 1431655767u32 && rem32 == 0u32
        && q_alias == 1u64 && rem_alias == 0u64
        && q64 == 18446744073709551612u64 && rem64 == 3u64
        && sq32_a == 4294967294u32 && srem32_a == 4294967295u32
        && sq32_b == 2147483648u32 && srem32_b == 4294967295u32
        && sq64_a == 2u64 && srem64_a == 18446744073709551615u64
        && sq64_b == 9223372036854775808u64 && srem64_b == 0u64
    {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");

    // Runtime trap checks: divide-by-zero, unsigned quotient overflow (`high >= divisor`),
    // `INT32_MIN / -1`, `INT64_MIN / -1`, and `div edx` (`high >= high` overflow).
    for trap_call in [
        "mutable r: u64 = 0u64; _ = div64_trapping(0u64, 10u64, 0u64, @mutable r);",
        "mutable r: u64 = 0u64; _ = div64_trapping(3u64, 0u64, 3u64, @mutable r);",
        "mutable r: u32 = 0u32; _ = div32_alias_edx(5u32, 10u32, @mutable r);",
        "mutable r: u32 = 0u32; _ = idiv32_trapping(4294967295u32, 2147483648u32, 4294967295u32, @mutable r);",
        "mutable r: u64 = 0u64; _ = idiv64_trapping(18446744073709551615u64, 9223372036854775808u64, 18446744073709551615u64, @mutable r);",
        "mutable r: u64 = 0u64; _ = idiv64_trapping(0u64, 7u64, 0u64, @mutable r);",
    ] {
        let trap_program = format!(
            "{prefix}\nmachine main() crashes? Trap {{\n    {trap_call}\n}}\n",
            prefix = source.split("machine main()").next().expect("main"),
        );
        let staged = stage_source(&trap_program);
        let (output, report) =
            observations::run(&staged, &["run", "--target", "linux_x86_64"], &["main.omg"]);
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "expected Psi trap for `{trap_call}`, got: {report}"
        );
    }

    // Negative compile-time controls: missing proof/crash declaration, undefined status read,
    // uninitialized implicit dividend half, wrong arity, immediate divisor, verbatim form,
    // and cross-target register.
    let invalid_programs = [
        // Missing `high < divisor` on crash-free unsigned `div`.
        source.replace(
            "requires divisor != 0 && high < divisor",
            "requires divisor != 0",
        ),
        // Off-by-one `high <= divisor` allows `high == divisor` overflow on crash-free unsigned `div`.
        source.replace(
            "requires divisor != 0 && high < divisor",
            "requires divisor != 0 && high <= divisor",
        ),
        // Omitting `requires` altogether on crash-free unsigned `div`.
        source.replace("requires divisor != 0 && high < divisor", ""),
        // Reading ZF after `div` must fail because `div` leaves all arithmetic flags undefined.
        r#"
asm machine stale_flag(high: u32, low: u32, divisor: u32) -> u32
crashes? Trap
{
    mov edx, high;
    mov eax, low;
    mov ecx, divisor;
    cmp eax, ecx;
    div ecx;
    cmovz eax, edx;
    ret;
}
machine main() crashes? Trap { _ = stale_flag(0u32, 10u32, 2u32); }
"#
        .to_owned(),
        // Missing initialization of implicit `edx`.
        r#"
asm machine missing_high(low: u32, divisor: u32) -> u32
crashes? Trap
{
    mov eax, low;
    mov ecx, divisor;
    div ecx;
    ret;
}
machine main() crashes? Trap { _ = missing_high(10u32, 2u32); }
"#
        .to_owned(),
        // Verbatim `div` must remain refused without exact encoding certification.
        r#"
asm machine verbatim_div(low: u32, divisor: u32) -> u32
verbatim
crashes? Trap
{
    mov edx, 0;
    mov eax, low;
    mov ecx, divisor;
    div ecx;
    ret;
}
machine main() crashes? Trap { _ = verbatim_div(10u32, 2u32); }
"#
        .to_owned(),
        // Two-operand `div` or immediate `div` must fail closed.
        r#"
asm machine bad_arity(low: u32, divisor: u32) -> u32
crashes? Trap
{
    mov edx, 0;
    mov eax, low;
    mov ecx, divisor;
    div eax, ecx;
    ret;
}
machine main() crashes? Trap { _ = bad_arity(10u32, 2u32); }
"#
        .to_owned(),
        r#"
asm machine bad_imm(low: u32) -> u32
crashes? Trap
{
    mov edx, 0;
    mov eax, low;
    div 3;
    ret;
}
machine main() crashes? Trap { _ = bad_imm(10u32); }
"#
        .to_owned(),
        // Snapshotting undefined RFLAGS after `div` via `pushfq` must reject.
        r#"
asm machine bad_snapshot(low: u32, divisor: u32, out_flags: @mutable u64) -> u32
crashes? Trap
{
    mov edx, 0;
    mov eax, low;
    mov ecx, divisor;
    div ecx;
    pushfq $out_flags;
    ret;
}
machine main() crashes? Trap {
    mutable flags: u64 = 0u64;
    _ = bad_snapshot(10u32, 2u32, @mutable flags);
}
"#
        .to_owned(),
        // Secret operands must not reach faulting `div` without explicit Declassification.
        r#"
use {omega}/language/core/secret.omg as secret;
asm machine secret_div(low: u32, divisor: |secret|::Secret<u32>) -> u32
crashes? Trap
{
    mov edx, 0;
    mov eax, low;
    mov ecx, divisor;
    div ecx;
    ret;
}
machine main() crashes? Trap {
    let secret_divisor: |secret|::Secret<u32> = 2u32 as |secret|::Secret<u32>;
    _ = secret_div(10u32, secret_divisor);
}
"#
        .to_owned(),
    ];
    for invalid in invalid_programs {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_x86_64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn arm_writeback_scales_bytes_and_keeps_the_access_order() {
    let source = r#"
asm machine copy(input: @[u64; 4], output: @mutable [u64; 4]) -> u64 {
    mov x3, 0;
    ldp.pre x1, x2, input[x3], 8;
    stp.post x2, x1, output[x3], 16;
    ldr.post x4, input[x3], -8;
    str.pre x4, output[x3], -16;
    mov x0, x3;
    ret;
}
asm machine extend(input: @[u8; 2]) -> u64 {
    mov x3, 0;
    ldrsb.pre x0, input[x3], 1;
    ret;
}
machine main() crashes? Trap {
    let input: [u64; 4] = [3u64, 5u64, 8u64, 13u64];
    let small: [u8; 2] = [3u8, 255u8];
    mutable output: [u64; 4] = [7u64, 7u64, 7u64, 7u64];
    let index: u64 = copy(@input, @mutable output);
    let signed: u64 = extend(@small);
    transition index == 0u64 && output[0] == 13u64 && output[1] == 8u64 && output[2] == 5u64 && output[3] == 7u64 && signed == 18446744073709551615u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_arm64", "main.omg");
    for invalid in [
        source.replace("ldp.pre x1, x2", "ldp.pre x1, x3"),
        source.replace("stp.post x2, x1", "stp.post x3, x1"),
        source.replace("ldrsb.pre x0", "ldrb.pre w3"),
        source.replace("input[x3], 8;", "input[x3], 24;"),
        source.replace("input[x3], 8;", "input[x3], 4;"),
        source.replace("input[x3], 8;", "input[0], 8;"),
        source.replace("input[x3], 8;", "input[x3];"),
        source.replace("input[x3], -8;", "input[x3], 256;"),
        source.replace("input[x3], -8;", "input[x3], x1;"),
        source.replace("str.pre x4, output", "str.pre x4, input"),
    ] {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_arm64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn pairs_capture_the_index_and_check_both_elements() {
    let source = r#"
asm machine fold(input: @[u64; 4], output: @mutable [u64; 4], offset: u64) -> u64
    requires offset < 3u64
{
    mov x0, offset;
    ldp x0, x1, input[x0];
    stp x1, x0, output[1];
    add x0, x0, x1;
    ret;
}
machine main() crashes? Trap {
    let input: [u64; 4] = [3u64, 5u64, 8u64, 13u64];
    mutable output: [u64; 4] = [7u64, 7u64, 7u64, 7u64];
    let total: u64 = fold(@input, @mutable output, 2u64);
    transition total == 21u64 && output[0] == 7u64 && output[1] == 13u64 && output[2] == 8u64 && output[3] == 7u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_arm64", "main.omg");
    for invalid in [
        source.replace("ldp x0, x1", "ldp x0, x0"),
        source.replace("ldp x0, x1", "ldp x0, w1"),
        source.replace("output[1];", "output[3];"),
        source.replace("requires offset < 3u64", "requires offset < 4u64"),
        source.replace("stp x1, x0, output", "stp x1, x0, input"),
        source.replace("input[x0];", "input[x0], 16;"),
    ] {
        let (output, report) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_arm64"],
            &["main.omg"],
        );
        assert!(
            !output.status.success() && !report.contains("internal compiler error"),
            "{report}"
        );
    }
}

#[test]
fn effective_address_is_arithmetic_without_a_load_or_a_flag_write() {
    let source = r#"
asm machine combine(base: u64, index: u64) -> u64 {
    mov rax, base;
    mov rcx, index;
    cmp rax, rax;
    lea rax, rax + rcx * 4 + 8;
    lea rax, rax - 1;
    cmovne rax, rcx;
    ret;
}
machine main() crashes? Trap {
    let ordinary: u64 = combine(2,3);
    let wrapped: u64 = combine(18446744073709551615u64,1);
    transition ordinary == 21u64 && wrapped == 10u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    for invalid in ["rcx * 3", "ecx * 4", "rcx * 16"] {
        assert_x86_check_refused(&source.replace("rcx * 4", invalid), &["LEA requires"]);
    }
}

#[test]
fn indexed_moves_require_a_proved_offset_and_a_live_register() {
    let source = r#"
asm machine read(words: @[u32; 4], index: u64) -> u32
    requires index < 2u64
{
    mov rcx, index;
    mov eax, words[rcx * 2u64];
    ret;
}
machine main() crashes? Trap {
    let words: [u32; 4] = [11u32, 13u32, 17u32, 19u32];
    let result: u32 = read(@words, 1u64);
    transition result == 17u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    check_assembly_program(stage_source(source).path(), "linux_x86_64", "main.omg");
    assert_x86_check_refused(&source.replace("mov rcx, index;", ""), &["register before"]);
    assert_x86_check_refused(&source.replace("< 2u64", "< 3u64"), &["cannot prove"]);
}

#[test]
fn narrow_memory_uses_the_place_width_for_loads_and_stores() {
    let source = r#"
asm machine extend(input: @u8, output: @mutable u16) -> u64 {
    ldrb w1, $input;
    mov w2, 2147483648;
    orr w1, w1, w2;
    sturh w1, $output;
    ldursb x0, $input;
    ret;
}
machine main() crashes? Trap {
    let byte: u8 = 129u8;
    mutable half: u16 = 0u16;
    let result: u64 = extend(@byte, @mutable half);
    transition result == 18446744073709551489u64 && half == 129u16 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}"#;
    check_assembly_program(stage_source(source).path(), "linux_arm64", "main.omg");
    for invalid in [
        source.replace("ldrb w1", "ldrh w1"),
        source.replace("ldrb w1", "ldrb x1"),
        source.replace("ldursb x0", "ldursw x0"),
        source.replace("sturh w1", "sturb w1"),
        source.replace("ldrb w1, $input", "ldrb w1, w2"),
    ] {
        let (output, _) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", "linux_arm64"],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &["tracked memory place"], "linux_arm64");
    }
}

#[test]
fn conditional_edges_observe_independent_status_bits() {
    for (target, left, right, branches) in [
        (
            "linux_x86_64",
            "eax",
            "ecx",
            ["jb", "ja", "jle", "jg", "jo", "js", "jp", "jne"],
        ),
        (
            "linux_arm64",
            "w0",
            "w1",
            [
                "b.lo", "b.hi", "b.le", "b.gt", "b.vs", "b.mi", "b.eq", "b.ne",
            ],
        ),
    ] {
        use std::fmt::Write;
        let mut program = String::new();
        let mut bindings = String::new();
        let mut checks = Vec::new();
        for (index, branch) in branches.iter().enumerate() {
            writeln!(
                program,
                r#"
asm machine condition_{index}(first: u32, second: u32) -> u32 {{
    mov {left}, first;
    mov {right}, second;
    cmp {left}, {right};
    {branch} taken;
    transition -> adjacent;
    asm machine adjacent {{ mov {left}, 0; ret; }}
    asm machine taken {{ mov {left}, 1; ret; }}
}}"#
            )
            .unwrap();
            for (first, second) in [(0u32, 1u32), (7, 7), (0x8000_0000, 1), (5, 2)] {
                let difference = first.wrapping_sub(second);
                let expected = match *branch {
                    "jb" | "b.lo" => first < second,
                    "ja" | "b.hi" => first > second,
                    "jle" | "b.le" => (first as i32) <= second as i32,
                    "jg" | "b.gt" => (first as i32) > second as i32,
                    "jo" | "b.vs" => (first as i32).overflowing_sub(second as i32).1,
                    "js" | "b.mi" => (difference as i32) < 0,
                    "jp" => (difference as u8).count_ones().is_multiple_of(2),
                    "b.eq" => first == second,
                    "jne" | "b.ne" => first != second,
                    _ => panic!("unrecognized test condition"),
                };
                let result = checks.len();
                writeln!(
                    bindings,
                    "    let result_{result}: u32 = condition_{index}({first}u32, {second}u32);"
                )
                .unwrap();
                checks.push(format!("result_{result} == {}u32", u32::from(expected)));
            }
        }
        writeln!(
            program,
            r#"
machine main() crashes? Trap {{
{bindings}
    transition {} {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}"#,
            checks.join(" && ")
        )
        .unwrap();
        let directory = stage_source(&program);
        check_assembly_program(directory.path(), target, "main.omg");
        let missing = program.replacen(&format!("cmp {left}, {right};"), "", 1);
        let (output, _) = observations::run(
            &stage_source(&missing),
            &["--check", "--target", target],
            &["main.omg"],
        );
        assert!(
            !output.status.success(),
            "{target} accepted a read of an undefined flag"
        );
    }
}

#[test]
fn secret_words_cannot_be_reclassified_by_a_public_condition() {
    let source = r#"
use {omega}/language/core/secret.omg as secret;
asm machine compare(input: |secret|::Secret<u32>) -> u32 {
    mov eax, input;
    cmp eax, 1;
    jb smaller;
    transition -> other;
    asm machine other { mov eax, 0; ret; }
    asm machine smaller { mov eax, 1; ret; }
}
machine main() crashes? Trap {
    let input: |secret|::Secret<u32> = 0u32 as |secret|::Secret<u32>;
    let result: u32 = compare(input);
    transition result == 1 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let ordinary = source
        .replace("0u32 as |secret|::Secret<u32>", "0u32")
        .replace("|secret|::Secret<u32>", "u32");
    assert_x86_run_silent(&ordinary);
    assert_x86_check_refused(source, &["matching register widths"]);
}

#[test]
fn a_backedge_cannot_supply_the_first_condition_input() {
    let source = r#"
asm machine check_entry(seed: u32) -> u32 terminates? {
    mov eax, seed;
    cmp eax, 1;
    transition -> head;
    asm machine head {
        jb done;
        transition -> again;
        asm machine again { mov eax, 0; cmp eax, 1; jmp head; }
    }
    asm machine done { ret; }
}
machine main() terminates? crashes? Trap {
    let result: u32 = check_entry(2);
    transition result == 0 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_x86_run_silent(source);
    assert_x86_check_refused(
        &source.replacen("cmp eax, 1;", "", 1),
        &["assembly reads a register before an instruction or entry binding initialized it"],
    );
}

#[test]
fn conditional_writes_keep_the_original_flags_and_read_both_sources() {
    for (target, body) in [
        (
            "linux_x86_64",
            "mov eax, first; mov ecx, second; cmp eax, ecx; cmovb eax, ecx; cmove eax, ecx;",
        ),
        (
            "linux_arm64",
            "mov w0, first; mov w1, second; cmp w0, w1; csel w0, w1, w0, lo; cset w2, ne; add w0, w0, w2;",
        ),
    ] {
        let extra = u32::from(target == "linux_arm64");
        let source = format!(
            r#"
asm machine pick(first: u32, second: u32) -> u32 {{
    {body}
    ret;
}}
machine main() crashes? Trap {{
    let less: u32 = pick(1, 7);
    let greater: u32 = pick(9, 2);
    let equal: u32 = pick(5, 5);
    transition less == {}u32 && greater == {}u32 && equal == 5u32 {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#,
            7 + extra,
            9 + extra
        );
        check_assembly_program(stage_source(&source).path(), target, "main.omg");
        let invalid = source
            .replace("cmovb eax, ecx", "cmovb eax, r8d")
            .replace("csel w0, w1", "csel w0, w8");
        let (output, _) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", target],
            &["main.omg"],
        );
        assert!(
            !output.status.success(),
            "{target} allowed an uninitialized source"
        );
    }
}

#[test]
fn arm_word_addition_reads_independent_sources_before_the_destination_write() {
    let source = r#"
asm machine sum(seed: u32) -> u32 {
    mov w1, seed;
    mov w0, 7;
    adds w0, w1, w0;
    adds w0, w0, 4096;
    ret;
}
machine main() crashes? Trap {
    let entry: address = address_of::<sum>();
    let value: u32 = sum(5);
    transition entry != 0 && value == 4108 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let directory = stage_source(source);
    let target = "linux_arm64";
    project::assert_omega_succeeds(
        directory.path(),
        &["--check", "--target", target, "main.omg"],
    );
    project::assert_omega_succeeds(directory.path(), &["run", "--target", target, "main.omg"]);
    let _artifact = emit_and_decode_psi(directory.path(), target, "main.omg", "sum.psi");
    project::assert_omega_succeeds(directory.path(), &["run", "--target", target, "sum.psi"]);
    project::assert_omega_succeeds(directory.path(), &["build", "--target", target, "main.omg"]);
    for (replacement, reason) in [
        ("adds w0, w0", "requires three operands"),
        ("adds w0, w0, 4097", "immediate source"),
        ("adds w0, eax, 1", "incompatible target architectures"),
    ] {
        let invalid = source.replace("adds w0, w0, 4096", replacement);
        let (output, _) = observations::run(
            &stage_source(&invalid),
            &["--check", "--target", target],
            &["main.omg"],
        );
        project::assert_output_refused(&output, &[reason], replacement);
    }
}

#[test]
fn assembly_machine_cfg_carries_working_registers_and_zero_flag_branches() {
    let positive = r#"
asm machine countdown(seed: u32) -> u32 requires seed == 2 ensures result == 0 terminates? {
    mov eax, seed;
    transition -> loop;
    asm machine loop requires eax > 0 {
        sub eax, 1;
        jnz loop;
        transition -> done;
        asm machine done requires eax == 0 ensures eax == 0 {
            ret;
        }
    }
}

machine main() terminates? crashes? Trap {
    let value: u32 = countdown(2);
    transition value == 0 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_x86_run_silent(positive);
    assert_x86_check_refused(
        &positive.replace("mov eax, seed;\n    ", ""),
        &["initialized register on its incoming edge"],
    );
}

#[test]
fn assembly_machine_explicit_control_flow_and_structural_field_contracts() {
    let positive = r#"
const SEVEN: u64 = 7u64;
data Counted [copy] requires length == 7 { length: u64; }
machine main() crashes? Trap {
    let selected: Counted = Counted { length: 7 };
    mutable output: u64 = 99;
    copy(@mutable output, selected);
    transition output == 7 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
    asm machine copy(output: @mutable u64, selected: Counted)
    ensures $output == 7 {
        mov $output, selected.length;
        transition -> done;
        asm machine done requires $output == SEVEN ensures $output == selected.length && $output == 7 {
            nop;
            ret;
        }
    }
}
"#;
    assert_x86_run_silent(positive);
    assert_x86_check_refused(
        &positive.replace("transition -> done;", "transition -> missing;"),
        &["assembly transition requires an adjacent visible block"],
    );
    assert_x86_check_refused(
        &positive.replace("requires $output == SEVEN", "requires $output == 9"),
        &["entry requirement of assembly block", "done"],
    );
}

#[test]
fn asm_machine_serves_entry_register_bindings_branches_backedges_and_ensures() {
    let drain = r#"
asm machine drain(count: u32)
terminates?
registers ecx = count
{
    transition -> check;

    asm machine check {
        test ecx, ecx;
        jz done;
        transition -> step;

        asm machine step
        requires ecx > 0
        {
            sub ecx, 1;
            jmp check;
        }
    }

    asm machine done
    requires ecx == 0
    ensures ecx == 0
    {
        ret;
    }
}

asm machine sum_pair(a: u32, b: u32) -> u32
requires a == 10u32 && b == 32u32
ensures result == 42u32
registers eax = a, edx = b
{
    transition -> add_them;

    asm machine add_them
    requires eax == 10u32 && edx == 32u32
    ensures eax == 42u32
    {
        add eax, edx;
        transition -> finish;

        asm machine finish
        requires eax == 42u32
        {
            ret;
        }
    }
}

public machine main() terminates? crashes? Trap {
    drain(3u32);
    let total: u32 = sum_pair(10u32, 32u32);
    transition total == 42u32 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_x86_run_silent(drain);

    // Both forms of transition must reach the next physical block, and invalid
    // terminators / contracts / register clauses must refuse cleanly.
    for (before, after, expected_reason) in [
        (
            "transition -> check;",
            "transition -> done;",
            "assembly transition requires an adjacent visible block",
        ),
        (
            "transition -> step;",
            "transition -> done;",
            "assembly transition requires an adjacent visible block",
        ),
        (
            "jz done;",
            "jz done; test ecx, ecx;",
            "follows a terminating instruction",
        ),
        (
            "transition -> check;",
            "ret; transition -> check;",
            "follows a completed transfer",
        ),
        (
            "transition -> check;",
            "",
            "requires an explicit transfer or exit",
        ),
        ("transition -> step;", "", "complete explicit terminator"),
        ("ensures eax == 42u32", "ensures eax == 99u32", "add_them"),
        (
            "registers eax = a, edx = b",
            "registers eax = a, eax = b",
            "binds `eax` more than once",
        ),
        (
            "asm machine check {",
            "asm machine check registers eax = 1 {",
            "only permitted on an independently entered `asm machine`",
        ),
    ] {
        assert_x86_check_refused(&drain.replace(before, after), &[expected_reason]);
    }
}

#[test]
fn asm_machine_conditional_branch_executes_natively_and_in_psi() {
    let (register_name, decrement_instruction, branch_zero, jump_loop) =
        if cfg!(target_arch = "aarch64") {
            ("w0", "subs w0, w0, 1;", "b.eq done;", "b loop_head;")
        } else {
            ("eax", "sub eax, 1;", "jz done;", "jmp loop_head;")
        };
    let source = format!(
        r#"
asm machine countdown(seed: u32) -> u32
requires seed == 2u32
ensures result == 0u32
terminates?
registers {register_name} = seed
{{
    transition -> loop_head;
    asm machine loop_head requires {register_name} > 0u32 {{
        {decrement_instruction}
        {branch_zero}
        transition -> repeat;
        asm machine repeat requires {register_name} > 0u32 {{ {jump_loop} }}
    }}
    asm machine done requires {register_name} == 0u32 ensures {register_name} == 0u32 {{ ret; }}
}}

public machine main() terminates? crashes? Trap {{
    match countdown(2u32) == 0u32 {{ true -> ok(), false -> bad() }};
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
    );
    observations::assert_silent_return(|| stage_source(&source), &["main.omg"]);
}

#[test]
fn interpreted_system_registers_and_gdt_require_and_update_supplied_psi_model() {
    use terminal_interpreter::{
        TerminalDescriptorTableState, TerminalExecutionStatus, TerminalInstantiation,
        TerminalInterpretError, TerminalProcessorStateEnvironment, TerminalProgram,
        TerminalRuntimeSupplyRequest, TerminalX86FlagsEnvironment, terminal_target_context,
    };
    use terminal_psi::{ControlRegister, RegisterOperation, SystemRegister};

    let run_modeled_exercise =
        |source: &str,
         target_name: &str,
         psi_filename: &str,
         x86_flags: Option<TerminalX86FlagsEnvironment>,
         expected_missing_register: SystemRegister,
         processor_model: TerminalProcessorStateEnvironment| {
            let artifact = inspect_and_decode_psi(source, "exercise", target_name, psi_filename);
            let authorized = psi_authorization::authorize_terminal_artifact(
                Arc::new(artifact),
                Some(&psi_authorization::HostProducerTrust::accept(
                    "test compiler",
                )),
            )
            .unwrap();
            let terminal_program = TerminalProgram::admit(&authorized);
            let target_context = terminal_target_context(authorized.artifact().view(), target_name);
            let base_supplies = terminal_program
                .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                    entry: None,
                    installation: None,
                    host_imports: &[],
                    external_completions: &[],
                    target_machines: Some(&target_context),
                    target_layouts: None,
                    native_code_layouts: None,
                    memory_ordering: None,
                    x86_flags,
                })
                .unwrap();

            // Without a supplied processor model, preflight must reject explicitly.
            let missing_model_result = terminal_program.execution_requirements(
                terminal_interpreter::TerminalExecutionRequirementsRequest::installed(
                    &base_supplies,
                ),
            );
            assert!(
                matches!(
                    missing_model_result,
                    Err(TerminalInterpretError::UnsupportedCapability(
                        terminal_interpreter::TerminalUnsupportedCapability::RegisterAccess {
                            operation: RegisterOperation::SystemRead(register)
                        }
                    )) if register == expected_missing_register
                ),
                "{missing_model_result:?}"
            );

            let supplied = base_supplies.with_processor_state(processor_model).unwrap();
            terminal_program
                .execution_requirements(
                    terminal_interpreter::TerminalExecutionRequirementsRequest::installed(
                        &supplied,
                    ),
                )
                .unwrap();
            let mut instance = terminal_program
                .instantiate(TerminalInstantiation {
                    installation: Some(&supplied),
                    ..TerminalInstantiation::default()
                })
                .unwrap();
            let outcome = instance
                .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
                .unwrap();
            assert!(
                matches!(outcome, TerminalExecutionStatus::Complete(_)),
                "{outcome:?}"
            );
            (
                instance.x86_flags().map(|flags| flags.snapshot()),
                instance
                    .processor_state()
                    .and_then(|state| state.descriptor_tables().map(|tables| tables.gdtr_base)),
                instance
                    .processor_state()
                    .and_then(|state| state.system_register(SystemRegister::SctlrEl1)),
            )
        };

    // 1. x86-64 control register + MSR + interrupt control + SGDT/LGDT round-trip.
    let x86_source = r#"
public machine exercise() reaches MachineControl crashes? Trap {
    mutable cr0: u64 = 0u64;
    mutable msr_val: u64 = 0u64;
    mutable gdtr: [u8; 10] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    inspect_registers(@mutable cr0, @mutable msr_val, @mutable gdtr);
    transition gdtr[0] == 39u8 && gdtr[1] == 0u8 && cr0 == 2147811379u64 && msr_val == 1281u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
    asm machine inspect_registers(cr0: @mutable u64, msr_val: @mutable u64, gdtr: @mutable [u8; 10]) reaches MachineControl {
        read_cr0 $cr0;
        write_cr0 $cr0;
        rdmsr $msr_val, 3221225600u32;
        wrmsr 3221225600u32, $msr_val;
        cli;
        sgdt @mutable $gdtr;
        lgdt @$gdtr;
        ret;
    }
}
"#;
    let x86_model = TerminalProcessorStateEnvironment::x86_64()
        .with_system_register(SystemRegister::Control(ControlRegister::Cr0), 2147811379u64)
        .unwrap()
        .with_model_specific_register(3221225600u32, 1281u64)
        .unwrap()
        .with_interrupt_control()
        .unwrap()
        .with_descriptor_tables(TerminalDescriptorTableState {
            gdtr_limit: 39,
            gdtr_base: 0x0000_0000_0010_0000,
            task_register: 0x28,
            code_segment: 0x08,
            data_segment: 0x10,
            extra_segment: 0x10,
            stack_segment: 0x10,
            fs_segment: 0,
            gs_segment: 0,
        })
        .unwrap();
    let (flags_snapshot, gdtr_base, _) = run_modeled_exercise(
        x86_source,
        "uefi_x86_64",
        "x86.psi",
        Some(TerminalX86FlagsEnvironment::new(0x202).unwrap()),
        SystemRegister::Control(ControlRegister::Cr0),
        x86_model,
    );
    assert_eq!(flags_snapshot, Some(0x002));
    assert_eq!(gdtr_base, Some(0x0000_0000_0010_0000));

    // 2. AArch64 system register read/write on a supplied AArch64 Psi model.
    let arm_source = r#"
public machine exercise() reaches MachineControl crashes? Trap {
    mutable sctlr: u64 = 0u64;
    mutable esr: u64 = 0u64;
    read_system(@write sctlr, @write esr);
    transition sctlr == 42u64 && esr == 99u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
    asm machine read_system(sctlr: @write u64, esr: @write u64) reaches MachineControl {
        read_sctlr_el1 $sctlr;
        write_sctlr_el1 77u64;
        read_esr_el1 $esr;
        ret;
    }
}
"#;
    let arm_model = TerminalProcessorStateEnvironment::aarch64()
        .with_system_register(SystemRegister::SctlrEl1, 42u64)
        .unwrap()
        .with_system_register(SystemRegister::EsrEl1, 99u64)
        .unwrap();
    let (_, _, observed_sctlr) = run_modeled_exercise(
        arm_source,
        "linux_arm64",
        "arm.psi",
        None,
        SystemRegister::SctlrEl1,
        arm_model,
    );
    assert_eq!(observed_sctlr, Some(77u64));
}

#[test]
fn exact_control_hardware_entry_emits_zero_prologue_x86_64_image() {
    use terminal_psi::{AssemblyExitConstraint, AssemblyHardwareEntry};

    let build_source = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "syscall_stub_efi" };
    builder.subsystem = Subsystem::EfiApplication;
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, uefi_x86_64::PhysicalEntry, |app|::efi_main);
}
"#;
    let main_source = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;
use {system}/firmware/platforms/uefi/x86_64/session.omg as session;
use {system}/entry/platforms/uefi/x86_64/entry.omg as firmware;
use {system}/firmware/platforms/uefi/x86_64/handoff.omg as boot;

asm machine syscall_entry(user_rip: u64, user_rflags: u64, user_rsp: u64)
requires user_rip <= 140737488355327u64
requires user_rflags == 514u64
requires user_rsp <= 140737488355327u64
requires |assembly_model|::model_specific_written(3221225601u32, 5348058917240832u64)
requires |assembly_model|::model_specific_written(3221225602u32, 18446603336221196288u64)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    swapgs;
    swapgs;
    sysretq user_rip, user_rflags;
}

public machine efi_main(
    session: |firmware|::EfiBootSession in |session|::EfiBootSession::Active,
    system_table: @|firmware|::EfiSystemTable in |session|::FirmwareArrival
) -> |firmware|::EfiReturn in |session|::EfiReturn::PreExitReturn
reaches |assembly|::MachineControl
{
    let _table: u64 = system_table.boot_services;
    install();
    |firmware|::return_to_firmware(session, |boot|::EFI_SUCCESS)
    asm machine install() reaches |assembly|::MachineControl { wrmsr 3221225602u32, syscall_entry; ret; }
}
"#;

    let scratch = project::stage(
        "exact-control-hardware-entry",
        &[("build.omg", build_source), ("main.omg", main_source)],
    );

    // 1. Emit canonical Terminal Psi and confirm the hardware-entry exit constraint survives round-trip.
    let artifact = emit_and_decode_psi(scratch.path(), "uefi_x86_64", "build.omg", "stub.psi");
    assert!(
        artifact.view().module().machines.iter().any(|machine| {
            machine.blocks.iter().any(|block| {
                block.assembly_exit
                    == Some(AssemblyExitConstraint::HardwareEntryExit(
                        AssemblyHardwareEntry::Syscall,
                    ))
            })
        }),
        "published Terminal Psi must carry HardwareEntryExit(Syscall)"
    );

    // 2. Build the native x86-64 PE32+ image through all 15 native stages.
    project::assert_omega_succeeds(
        scratch.path(),
        &[
            "build",
            "--target",
            "uefi_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let image_bytes = std::fs::read(scratch.path().join("out/syscall_stub_efi.exe")).unwrap();
    // Emitted machine code must contain `swapgs; swapgs` (`0f 01 f8 0f 01 f8`) and `sysretq` (`48 0f 07`).
    assert!(
        image_bytes
            .windows(6)
            .any(|instruction_bytes| instruction_bytes == [0x0f, 0x01, 0xf8, 0x0f, 0x01, 0xf8]),
        "native x86-64 image must contain paired `swapgs` bytes"
    );
    assert!(
        image_bytes
            .windows(3)
            .any(|instruction_bytes| instruction_bytes == [0x48, 0x0f, 0x07]),
        "native x86-64 image must contain `sysretq` (`48 0f 07`) bytes"
    );

    // 3. Negative twin: omitting the exit `swapgs` before `sysretq` must refuse.
    project::stage_and_assert_omega_refused(
        "exact-control-hardware-entry-bad-gs",
        &[
            ("build.omg", build_source),
            (
                "main.omg",
                &main_source.replace("swapgs;\n    swapgs;", "swapgs;"),
            ),
        ],
        &["--check", "--target", "uefi_x86_64", "build.omg"],
        &[],
    );
}

#[test]
fn software_interrupt_requires_constant_u8_vector_and_dual_authority() {
    use terminal_psi::RegisterAccessEvent;

    let positive = r#"
use {omega}/language/core/hardware/assembly.omg as assembly;

asm machine raise_vector(v: u8)
reaches |assembly|::MachineControl + |assembly|::InterruptControl {
    int 48;
    ret;
}

public machine main() {}
"#;
    let scratch = stage_source(positive);
    let artifact = emit_and_decode_psi(scratch.path(), "linux_x86_64", "main.omg", "int48.psi");
    assert!(
        has_register_access_event(&artifact, |event| matches!(
            event,
            RegisterAccessEvent::SoftwareInterrupt { vector: 48 }
        )),
        "published Terminal Psi must carry RegisterAccessEvent::SoftwareInterrupt {{ vector: 48 }}"
    );

    // Negative twins: missing InterruptControl, missing MachineControl, vector 256, non-constant vector.
    for (before, after) in [
        (
            "|assembly|::MachineControl + |assembly|::InterruptControl",
            "|assembly|::MachineControl",
        ),
        (
            "|assembly|::MachineControl + |assembly|::InterruptControl",
            "|assembly|::InterruptControl",
        ),
        ("int 48", "int 256"),
        ("int 48", "int v"),
    ] {
        assert_x86_check_refused(&positive.replace(before, after), &[]);
    }
}

#[test]
fn port_io_16_32_and_rdtsc_enforce_authority_and_execute_natively() {
    use terminal_psi::RegisterAccessEvent;

    let positive = r#"
use {omega}/language/core/hardware/assembly.omg as assembly;

machine read_port16(port: u16) -> u16 reaches |assembly|::PortIo {
    mutable v: u16 = 0u16;
    read(@write v, port);
    v
    asm machine read(dst: @write u16, port: u16) { inw $dst, port; ret; }
}
asm machine write_port16(port: u16, val: u16) reaches |assembly|::PortIo { outw port, val; ret; }
machine read_port32(port: u16) -> u32 reaches |assembly|::PortIo {
    mutable v: u32 = 0u32;
    read(@write v, port);
    v
    asm machine read(dst: @write u32, port: u16) { inl $dst, port; ret; }
}
asm machine write_port32(port: u16, val: u32) reaches |assembly|::PortIo { outl port, val; ret; }
machine read_tsc() -> u64 reaches none {
    mutable t: u64 = 0u64;
    read(@write t);
    t
    asm machine read(dst: @write u64) { rdtsc $dst; ret; }
}
machine ok() reaches none {}
machine fail() reaches none crashes? Trap { crash Trap; }
public machine main() reaches none crashes? Trap {
    let t1: u64 = read_tsc();
    let t2: u64 = read_tsc();
    transition t1 > 0u64 && t2 >= t1 { true -> ok(), false -> fail() }
}
"#;
    let scratch = stage_source(positive);
    let artifact = emit_and_decode_psi(scratch.path(), "linux_x86_64", "main.omg", "port_tsc.psi");
    assert!(has_register_access_event(&artifact, |event| matches!(
        event,
        RegisterAccessEvent::PortRead16 { .. }
    )));
    assert!(has_register_access_event(&artifact, |event| matches!(
        event,
        RegisterAccessEvent::PortWrite16 { .. }
    )));
    assert!(has_register_access_event(&artifact, |event| matches!(
        event,
        RegisterAccessEvent::PortRead32 { .. }
    )));
    assert!(has_register_access_event(&artifact, |event| matches!(
        event,
        RegisterAccessEvent::PortWrite32 { .. }
    )));
    assert!(has_register_access_event(&artifact, |event| matches!(
        event,
        RegisterAccessEvent::TimeStampCounterRead
    )));

    // Build and execute native x86-64 binary verifying rdtsc returns monotonic non-zero ticks.
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let output_directory = scratch.path().join("out");
        project::assert_omega_succeeds(
            scratch.path(),
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                output_directory.to_str().unwrap(),
                "main.omg",
            ],
        );
        project::assert_executable_exit(
            &output_directory.join("omega-program"),
            0,
            "native rdtsc binary",
        );
    }

    // Negative 1 & 2: inw and outl without PortIo must refuse.
    for rejected_source in [
        "use {omega}/language/core/hardware/assembly.omg as assembly;\nmachine bad_inw(port: u16) -> u16 reaches none { mutable v: u16 = 0u16; read(@write v, port); v asm machine read(dst: @write u16, port: u16) { inw $dst, port; ret; } }\npublic machine main() {}\n",
        "use {omega}/language/core/hardware/assembly.omg as assembly;\nasm machine bad_outl(port: u16, val: u32) reaches none { outl port, val; ret; }\npublic machine main() {}\n",
    ] {
        assert_x86_check_refused(rejected_source, &[]);
    }
}

#[test]
fn implicit_closing_brace_completes_checked_asm_machines_and_rejects_fallthrough() {
    let result_register = if cfg!(target_arch = "aarch64") {
        "w0"
    } else {
        "eax"
    };

    // 1. Straight-line scalar-returning asm machine omitting `ret;`.
    let straight_line = r#"
asm machine answer() -> u32 {
    mov eax, 42;
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
    .replace("eax", result_register);
    observations::assert_silent_return(|| stage_source(&straight_line), &["main.omg"]);

    // 2. Straight-line unit-returning asm machine omitting `ret;` (native build + execution).
    let straight_line_unit = r#"
asm machine noop_unit() {
    nop;
}

public machine main() {
    noop_unit();
}
"#;
    let _unit_image =
        build_linux_x86_64_image(stage_source(straight_line_unit).path(), &["main.omg"]);

    // 3. Multi-block asm machine whose terminal leaf block omits `ret;`.
    let multi_block_leaf = r#"
asm machine answer() -> u32 {
    mov eax, 42;
    transition -> finish;

    asm machine finish requires eax == 42u32 {
    }
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
    .replace("eax", result_register);
    observations::assert_silent_return(|| stage_source(&multi_block_leaf), &["main.omg"]);

    // 4. Negative: a block declaring nested local continuations must NOT fall through implicitly.
    let missing_transition = r#"
asm machine bad_fallthrough() -> u32 {
    mov eax, 42;

    asm machine finish requires eax == 42u32 {
        ret;
    }
}

public machine main() {
    let _v: u32 = bad_fallthrough();
}
"#;
    assert_x86_check_refused(missing_transition, &[]);

    // 5. Unit-returning `nop;` asm machine also runs identically in Psi and native.
    observations::assert_silent_return(|| stage_source(straight_line_unit), &["main.omg"]);
}

#[test]
fn verbatim_preserves_nop_out_of_line_and_inlined_while_semantic_elides_nop() {
    let result_register = if cfg!(target_arch = "aarch64") {
        "w0"
    } else {
        "eax"
    };

    // 1. Ordinary semantic asm machine with `nop; nop; mov eax, 42;` elides the dead `nop;`
    //    instructions in native code (verified out-of-line with inlining disabled).
    let semantic_nop_x86 = r#"
asm machine answer() -> u32 {
    nop;
    nop;
    mov eax, 42;
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let semantic_scratch = project::stage(
        "semantic-nop-no-inline",
        &[
            ("build.omg", NO_INLINING_BUILD),
            ("main.omg", semantic_nop_x86),
        ],
    );
    assert_immediate_return_image(
        semantic_scratch.path(),
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
        &[42],
    );

    // 2. Verbatim asm machine with `nop; nop; mov eax, 42;` (both omitting `ret;` and with `ret;`)
    //    emits literal [0x90, 0x90] before `mov eax, 42; ret` when called out-of-line.
    for trailing_ret in ["", "\n    ret;"] {
        let verbatim_x86 = format!(
            r#"
asm machine answer() -> u32
    verbatim
{{
    nop;
    nop;
    mov eax, 42;{trailing_ret}
}}

public machine main() crashes? Trap {{
    match answer() == 42u32 {{ true -> done(), false -> bad() }};
    machine done() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
        );
        let verbatim_scratch = project::stage(
            "verbatim-nop-no-inline",
            &[
                ("build.omg", NO_INLINING_BUILD),
                ("main.omg", &verbatim_x86),
            ],
        );
        let image = build_linux_x86_64_image(
            verbatim_scratch.path(),
            &[
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        );
        let has_verbatim_called_body = image.windows(5).enumerate().any(|(offset, call)| {
            if call[0] != 0xe8 {
                return false;
            }
            let displacement = i32::from_le_bytes(call[1..].try_into().unwrap());
            let Some(start) = (offset + 5).checked_add_signed(displacement as isize) else {
                return false;
            };
            let Some(callee) = image.get(start..) else {
                return false;
            };
            callee
                .strip_prefix(&[0x90, 0x90])
                .and_then(|rest| after_write_to_eax(rest, 42))
                .is_some_and(|tail| tail.first() == Some(&0xc3))
        });
        assert!(
            has_verbatim_called_body,
            "verbatim asm machine must emit literal [0x90, 0x90] before mov eax, 42; ret (trailing_ret={trailing_ret:?})"
        );
    }

    // 3. Verbatim is orthogonal to inlining: under SelectedAcyclicCallInlining, a normal-exit
    //    verbatim asm machine inlines into its caller while preserving literal [0x90, 0x90, 0xf3, 0x90].
    let verbatim_inlined_source = r#"
asm machine answer() -> u32
    verbatim
{
    nop;
    nop;
    pause;
    mov eax, 42;
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let inlining_build = build_manifest::hosted_application_manifest(
        "verbatim_inlined",
        "|app|::main",
        &["linux_x86_64"],
        &[],
        &["SelectedAcyclicCallInlining"],
        &[],
        "",
    );
    let inlined_scratch = project::stage(
        "verbatim-inlined",
        &[
            ("build.omg", &inlining_build),
            ("main.omg", verbatim_inlined_source),
        ],
    );
    let inlined_image = build_linux_x86_64_image(
        inlined_scratch.path(),
        &[
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let has_inlined_verbatim_nops = inlined_image
        .windows(4)
        .any(|window| window == [0x90, 0x90, 0xf3, 0x90]);
    assert!(
        has_inlined_verbatim_nops,
        "inlined verbatim asm machine must preserve literal [0x90, 0x90, 0xf3, 0x90] in the final executable"
    );
    let has_out_of_line_verbatim_call =
        inlined_image.windows(5).enumerate().any(|(offset, call)| {
            if call[0] != 0xe8 {
                return false;
            }
            let displacement = i32::from_le_bytes(call[1..].try_into().unwrap());
            let Some(start) = (offset + 5).checked_add_signed(displacement as isize) else {
                return false;
            };
            let Some(callee) = inlined_image.get(start..) else {
                return false;
            };
            callee
                .strip_prefix(&[0x90, 0x90, 0xf3, 0x90])
                .and_then(|rest| after_write_to_eax(rest, 42))
                .is_some_and(|tail| tail.first() == Some(&0xc3))
        });
    assert!(
        !has_out_of_line_verbatim_call,
        "normal-exit verbatim asm machine should inline under SelectedAcyclicCallInlining"
    );

    // 4. Negative: `verbatim` on an ordinary `machine` rejects cleanly.
    let verbatim_on_ordinary = r#"
public machine main()
    verbatim
{
}
"#;
    assert_x86_check_refused(verbatim_on_ordinary, &["verbatim"]);

    // 5. Negative: exact-control hardware entry rejects `registers` initializers and implicit `}` completion.
    let hw_with_registers = r#"
use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;

asm machine bad_syscall_regs(user_rip: u64, user_rflags: u64, user_rsp: u64)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
requires user_rip <= 140737488355327u64
requires user_rflags == 514u64
requires user_rsp <= 140737488355327u64
requires |assembly_model|::model_specific_written(3221225601u32, 5348058917240832u64)
requires |assembly_model|::model_specific_written(3221225602u32, 18446603336221196288u64)
registers eax = 0u32
{
    swapgs;
    swapgs;
    sysretq user_rip, user_rflags;
}

public machine main() {}
"#;
    assert_x86_check_refused(
        hw_with_registers,
        &["exact-control hardware entry cannot synthesize"],
    );

    let hw_with_implicit_close = r#"
use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;

asm machine bad_syscall_implicit(user_rip: u64, user_rflags: u64, user_rsp: u64)
requires user_rip <= 140737488355327u64
requires user_rflags == 514u64
requires user_rsp <= 140737488355327u64
requires |assembly_model|::model_specific_written(3221225601u32, 5348058917240832u64)
requires |assembly_model|::model_specific_written(3221225602u32, 18446603336221196288u64)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    swapgs;
    mov eax, 0;
    test eax, eax;
    jz fast_exit;
    transition -> bad_close;

    asm machine bad_close {
        swapgs;
    }

    asm machine fast_exit {
        swapgs;
        sysretq user_rip, user_rflags;
    }
}

public machine main() {}
"#;
    assert_x86_check_refused(
        hw_with_implicit_close,
        &["exact-control hardware entry rejects implicit"],
    );

    // 6. Both semantic and verbatim `nop;` bodies also run identically in Psi and native.
    observations::assert_silent_return(
        || stage_source(&semantic_nop_x86.replace("eax", result_register)),
        &["main.omg"],
    );
    let verbatim_psi_source = r#"
asm machine answer() -> u32
    verbatim
{
    nop;
    nop;
    mov eax, 42;
}

public machine main() crashes? Trap {
    match answer() == 42u32 { true -> done(), false -> bad() };
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage_source(&verbatim_psi_source.replace("eax", result_register)),
        &["main.omg"],
    );
}

// Low half inputs (3, 7) and high half inputs (5, 11) make both
// products nonzero. Their XOR is 46, distinct from all four selections.
#[test]
fn carryless_products_select_one_pair_of_halves() {
    let build = r#"
use main.omg as app;
use {omega}/language/core/hardware/x86_64.omg as chip;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "lane_product" };
    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Avx, policy: CpuFeaturePolicy::Guaranteed
    };
    builder.cpu_features.linux_x86_64[1] = CpuFeatureSetting::<|chip|::Feature>::Set {
        feature: |chip|::Feature::Pclmulqdq, policy: CpuFeaturePolicy::Guaranteed
    };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let source = r#"
asm machine multiply(
    state: @mutable [u8; 16],
    right: @[u8; 16]
) {
    pclmulqdq $state, $right, 0;
    ret;
}
machine main() crashes? Trap {
    mutable state: [u8; 16] = [3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0];
    let right: [u8; 16] = [7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0];
    multiply(@mutable state, @right);
    transition state[0] == 9u8 && state[8] == 0u8 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let stage = |source: &str, build: &str| {
        project::stage(
            "selected-product",
            &[("main.omg", source), ("build.omg", build)],
        )
    };
    // An instruction feature grants no permission to release a secret.
    // Only change the classification of the source array.
    let secret = format!("use {{omega}}/language/core/secret.omg as secret;\n{source}")
        .replace("right: @[u8; 16]", "right: @[|secret|::Secret<u8>; 16]")
        .replace("multiply(@mutable state, @right);",
                 "let classified: [|secret|::Secret<u8>; 16] = right as [|secret|::Secret<u8>; 16];\n    multiply(@mutable state, @classified);");
    let report = project::assert_omega_refused(
        stage(&secret, build).path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
        &["packed"],
    );
    assert!(!report.contains("internal compiler error"), "{report}");
    let fold = source
        .replace(
            "pclmulqdq $state, $right, 0;",
            "vclmul_step $state, $state, $right;",
        )
        .replace("9u8", "46u8");
    check_assembly_program(stage(&fold, build).path(), "linux_x86_64", "build.omg");
    for (control, expected) in [(0, 9), (1, 27), (16, 29), (17, 39), (255, 39)] {
        let program = source
            .replace("$right, 0;", &format!("$right, {control};"))
            .replace("9u8", &format!("{expected}u8"));
        check_assembly_program(stage(&program, build).path(), "linux_x86_64", "build.omg");
    }
    let verbatim = source.replace(") {\n    pclmulqdq", ") verbatim {\n    pclmulqdq");
    let (output, _) = observations::run(
        &stage(&verbatim, build),
        &["--check", "--target", "linux_x86_64"],
        &["build.omg"],
    );
    project::assert_output_refused(&output, &["verbatim", "packed"], "no exact encoding");
    for (program, settings, reason) in [
        (
            source
                .replace("state: @mutable", "state: @write")
                .replace("multiply(@mutable", "multiply(@write"),
            build.to_owned(),
            "write-only access",
        ),
        (
            source.replace("$right, 0;", "$right, 256;"),
            build.to_owned(),
            "immediate out of range",
        ),
        (
            source.replace("$right, 0;", "$right;"),
            build.to_owned(),
            "expects 3 operand",
        ),
        (
            source.replace(
                "pclmulqdq $state, $right, 0",
                "pmull $state, $state, $right",
            ),
            build.to_owned(),
            "requires aarch64",
        ),
        (
            source
                .replace("right: @[u8; 16]", "right: @[u8; 8]")
                .replace(
                    "right: [u8; 16] = [7, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0]",
                    "right: [u8; 8] = [7, 0, 0, 0, 0, 0, 0, 0]",
                ),
            build.to_owned(),
            "shared arrays of the input type",
        ),
        (
            source.to_owned(),
            build.replacen("Guaranteed", "Disabled", 1),
            "disabled CPU feature",
        ),
        (
            source.to_owned(),
            build.replace(
                "::Pclmulqdq, policy: CpuFeaturePolicy::Guaranteed",
                "::Pclmulqdq, policy: CpuFeaturePolicy::Disabled",
            ),
            "disabled CPU feature",
        ),
    ] {
        let report = project::assert_omega_refused(
            stage(&program, &settings).path(),
            &["--check", "--target", "linux_x86_64", "build.omg"],
            &[reason],
        );
        assert!(!report.contains("internal compiler error"), "{report}");
    }
    let arm = build
        .replace("x86_64", "aarch64")
        .replace("linux_aarch64", "linux_arm64")
        .replace("::Avx", "::Neon")
        .replace("::Pclmulqdq", "::Pmull");
    for (mnemonic, expected) in [("pmull", 9), ("pmull2", 39)] {
        let program = source
            .replace(
                "pclmulqdq $state, $right, 0;",
                &format!("{mnemonic} $state, $state, $right;"),
            )
            .replace("9u8", &format!("{expected}u8"));
        check_assembly_program(stage(&program, &arm).path(), "linux_arm64", "build.omg");
        let disabled = arm.replace(
            "::Pmull, policy: CpuFeaturePolicy::Guaranteed",
            "::Pmull, policy: CpuFeaturePolicy::Disabled",
        );
        project::assert_omega_refused(
            stage(&program, &disabled).path(),
            &["--check", "--target", "linux_arm64", "build.omg"],
            &["disabled CPU feature"],
        );
    }
}

// Bytes in increasing memory order. Expected values were calculated with
// independent AES-NI and SHA-NI intrinsics, including four SHA rounds with
// the Arm register layout. SHA256H2 starts from the lower state half.
#[test]
fn packed_rounds_preserve_key_order_and_implicit_inputs() {
    for (target, feature, width, instruction, expected) in [
        (
            "linux_x86_64",
            "AesNi",
            8,
            "aesenc $destination, $key",
            0x6378e4daf062fd71a50f36ffdee684acu128,
        ),
        (
            "linux_x86_64",
            "AesNi",
            8,
            "aesenclast $destination, $key",
            0x63fdae151feb2ec4ccc899fe478f3de5u128,
        ),
        (
            "linux_x86_64",
            "AesNi",
            8,
            "aesdec $destination, $key",
            0xdde602c226743f6f00073ca86ff44fbfu128,
        ),
        (
            "linux_x86_64",
            "AesNi",
            8,
            "aesdeclast $destination, $key",
            0x52c8600182e69ff99fe49e762bf4dd69u128,
        ),
        (
            "linux_arm64",
            "Aes",
            8,
            "aese $destination, $key",
            0x6353e08c0960e104cd70b751bacad0e7u128,
        ),
        (
            "linux_arm64",
            "Aes",
            8,
            "aesd $destination, $key",
            0x526047d0727ca0fc3a6c54171f969008u128,
        ),
        (
            "linux_arm64",
            "Aes",
            8,
            "aesmc $destination, $state",
            0x2277005566334411aaff88ddeebbcc99u128,
        ),
        (
            "linux_x86_64",
            "AesNi",
            8,
            "aesimc $destination, $state",
            0xaaff88ddeebbcc992277005566334411u128,
        ),
        (
            "linux_arm64",
            "Aes",
            8,
            "aesimc $destination, $state",
            0xaaff88ddeebbcc992277005566334411u128,
        ),
        (
            "linux_x86_64",
            "ShaNi",
            32,
            "sha256msg1 $destination, $key",
            0xdb2c75462c7ec61781d31bedae221580u128,
        ),
        (
            "linux_arm64",
            "Sha2",
            32,
            "sha256su0 $destination, $key",
            0xdb2c75462c7ec61781d31bedae221580u128,
        ),
        (
            "linux_x86_64",
            "ShaNi",
            32,
            "sha256msg2 $destination, $key",
            0x66d7c978299b8a3e905aec8cfef7ec1eu128,
        ),
        (
            "linux_x86_64",
            "ShaNi",
            32,
            "sha256rnds2 $destination, $key, $words",
            0x2f09bdda1313fd10c247b88183587d9bu128,
        ),
        (
            "linux_arm64",
            "Sha2",
            32,
            "sha256h $destination, $key, $words",
            0xbeaf5b8d2bc3e1fefd253ddc85bfc33fu128,
        ),
        (
            "linux_arm64",
            "Sha2",
            32,
            "sha256h2 $destination, $key, $words",
            0xd2f0b05f0483ae8a7ea55ea3b56e0300u128,
        ),
        (
            "linux_arm64",
            "Sha2",
            32,
            "sha256su1 $destination, $key, $words",
            0x4d9c1fdc9d0e0394fff850089ee8962bu128,
        ),
        (
            "linux_arm64",
            "Sha3",
            8,
            "eor3 $destination, $state, $key, $words",
            0x9082cf74d7faeca2f8c694a244536271u128,
        ),
        (
            "linux_arm64",
            "Sha3",
            8,
            "bcax $destination, $state, $key, $words",
            0x00102230445064728890a0b2c4d1e2f1u128,
        ),
        (
            "linux_arm64",
            "Sha3",
            64,
            "rax1 $destination, $state, $key",
            0x001326354c5f6a79988bbeadd4c7f2e1u128,
        ),
    ] {
        let chip = if target == "linux_x86_64" {
            "x86_64"
        } else {
            "aarch64"
        };
        let build = format!(
            r#"
use main.omg as app;
use {{omega}}/language/core/hardware/{chip}.omg as chip;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "packed_round" }};
    builder.cpu_features.{target}[0] = CpuFeatureSetting::<|chip|::Feature>::Set {{
        feature: |chip|::Feature::{feature}, policy: CpuFeaturePolicy::Guaranteed
    }};
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
        );
        let source = round_program(width, instruction, expected);
        let stage = |program: &str, settings: &str| {
            project::stage(
                "packed-round",
                &[("main.omg", program), ("build.omg", settings)],
            )
        };
        eprintln!("{target} {instruction}");
        check_assembly_program(stage(&source, &build).path(), target, "build.omg");
        let disabled = build.replace("Guaranteed", "Disabled");
        project::assert_omega_refused(
            stage(&source, &disabled).path(),
            &["--check", "--target", target, "build.omg"],
            &["disabled CPU feature"],
        );
        if instruction.starts_with("sha256rnds2 ") {
            project::assert_omega_refused(
                stage(&source.replace(", $words;", ";"), &build).path(),
                &["--check", "--target", target, "build.omg"],
                &["expects 3 operand"],
            );
        }
    }
}

fn round_program(width: usize, instruction: &str, expected: u128) -> String {
    let lanes = 128 / width;
    let carrier = format!("[u{width}; {lanes}]");
    let lane = |value: u128, index: usize| {
        (value.swap_bytes() >> (width * index)) & ((1u128 << width) - 1)
    };
    let array = |value: u128| {
        (0..lanes)
            .map(|index| format!("{}u{width}", lane(value, index)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut state = 0x00112233445566778899aabbccddeeffu128;
    let mut key = 0x000102030405060708090a0b0c0d0e0fu128;
    let words = 0x9092ef4497aa8cd27856341284838281u128;
    if instruction.starts_with("sha256h2 ") {
        std::mem::swap(&mut state, &mut key);
    }
    let mut parameters = format!("destination: @mutable {carrier}");
    let mut locals = format!("mutable output: {carrier} = [{}];", array(state));
    let mut arguments = String::from("@mutable output");
    for (name, value) in [("state", state), ("key", key), ("words", words)] {
        if instruction.contains(&format!("${name}")) {
            parameters.push_str(&format!(", {name}: @{carrier}"));
            locals.push_str(&format!(
                "\n    let {name}: {carrier} = [{}];",
                array(value)
            ));
            arguments.push_str(&format!(", @{name}"));
        }
    }
    let checks = (0..lanes)
        .map(|index| format!("output[{index}] == {}u{width}", lane(expected, index)))
        .collect::<Vec<_>>()
        .join(" && ");
    format!(
        r#"
asm machine round_step({parameters}) {{
    {instruction};
    ret;
}}
machine main() crashes? Trap {{
    {locals}
    round_step({arguments});
    transition {checks} {{ true -> ok(), false -> bad() }}
    machine ok() {{}}
    machine bad() crashes Trap {{ crash Trap; }}
}}
"#
    )
}

#[test]
fn aarch64_checked_dit_and_sb_timing_state_and_negative_controls() {
    let make_build = |policies: &[(&str, &str)], disable_all_opts: bool| -> String {
        let mut s = String::from(
            r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_asm" };
"#,
        );
        if disable_all_opts {
            s.push_str("    Optimizations::disable_all(@mutable plan.optimizations);\n");
        }
        for (idx, (feat, pol)) in policies.iter().enumerate() {
            s.push_str(&format!(
                "    plan.cpu_features.macos_arm64[{idx}] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::{feat}, policy: CpuFeaturePolicy::{pol} }};\n"
            ));
            s.push_str(&format!(
                "    plan.cpu_features.linux_arm64[{idx}] = CpuFeatureSetting::<|arm|::Feature>::Set {{ feature: |arm|::Feature::{feat}, policy: CpuFeaturePolicy::{pol} }};\n"
            ));
        }
        s.push_str("    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);\n");
        s.push_str("    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);\n");
        s.push_str("}\n");
        s
    };

    let positive_source = r#"
use {omega}/language/core/hardware/aarch64.omg as arm;

asm machine dit_mix(a: u32, b: u32) -> u32
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{
    mov w0, a;
    mov w1, b;
    mrs x9, DIT;
    msr DIT, #1;
    sb;
    eor w0, w0, w1;
    add w0, w0, #42;
    msr DIT, x9;
    ret;
}

asm machine dit_move_and_nest(a: u32, b: u32) -> u32
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{
    mov w0, a;
    mov w1, b;
    mrs x9, DIT;
    mov x10, x9;
    msr DIT, #1;
    mrs x11, DIT;
    msr DIT, #1;
    sb;
    eor w0, w0, w1;
    msr DIT, x11;
    msr DIT, x10;
    ret;
}

asm machine dit_read_only() -> u64
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
{
    mrs x0, DIT;
    ret;
}

public machine main()
    crashes? Trap
{
    let _saved: u64 = dit_read_only();
    let r1: u32 = dit_mix(0x12345678u32, 0x9abcdef0u32);
    let r2: u32 = dit_move_and_nest(0x12345678u32, 0x9abcdef0u32);
    let expected1: u32 = (0x12345678u32 ^ 0x9abcdef0u32) +% 42u32;
    let expected2: u32 = 0x12345678u32 ^ 0x9abcdef0u32;
    transition r1 == expected1 && r2 == expected2 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let contains_word =
        |bytes: &[u8], word: u32| -> bool { bytes.windows(4).any(|w| w == word.to_le_bytes()) };
    let contains_masked = |bytes: &[u8], mask: u32, expected: u32| -> bool {
        bytes.windows(4).any(|w| {
            let word = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
            (word & mask) == expected
        })
    };

    // 1. Positive controls (default opts + disable_all): Psi run + macos_arm64/linux_arm64
    //    --every-validator native build + exact DIT/SB machine words + live Apple Silicon execution.
    for disable_all in [false, true] {
        let build = make_build(&[("Dit", "Guaranteed"), ("Sb", "Guaranteed")], disable_all);
        let dir = project::stage(
            if disable_all {
                "aarch64-dit-asm-noopt"
            } else {
                "aarch64-dit-asm"
            },
            &[("main.omg", positive_source), ("build.omg", &build)],
        );
        let (run_out, _) =
            observations::run(&dir, &["run", "--target", "macos_arm64"], &["build.omg"]);
        assert!(
            run_out.status.success(),
            "Psi run failed (disable_all={disable_all}):\n{}",
            project::combined_output(&run_out)
        );
        for target in ["macos_arm64", "linux_arm64"] {
            let out_dir = format!("out_{target}");
            let (build_out, _) = observations::run(
                &dir,
                &[
                    "build",
                    "--offline",
                    "--every-validator",
                    "--target",
                    target,
                    "--build-dir",
                    &out_dir,
                ],
                &["build.omg"],
            );
            assert!(
                build_out.status.success(),
                "native build failed for `{target}` (disable_all={disable_all}):\n{}",
                project::combined_output(&build_out)
            );
            let bin = dir.path().join(&out_dir).join("dit_asm");
            let bytes = std::fs::read(&bin).unwrap();
            assert!(
                contains_masked(&bytes, 0xffff_ffe0, 0xd53b_42a0),
                "missing `mrs Xt, DIT`"
            );
            assert!(contains_word(&bytes, 0xd503_415f), "missing `msr DIT, #1`");
            assert!(contains_word(&bytes, 0xd503_30ff), "missing `sb`");
            assert!(
                contains_masked(&bytes, 0xffff_ffe0, 0xd51b_42a0),
                "missing `msr DIT, Xt`"
            );
            assert!(
                !contains_word(&bytes, 0xd503_405f),
                "must never emit `msr DIT, #0`"
            );
            #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
            if target == "macos_arm64" {
                let exec = std::process::Command::new(&bin)
                    .stdin(std::process::Stdio::null())
                    .output()
                    .expect("run native Apple Silicon checked DIT assembly binary");
                assert!(
                    exec.status.success(),
                    "native Apple Silicon checked DIT asm binary failed:\n{}",
                    project::combined_output(&exec)
                );
            }
        }
    }

    // 2. Runtime-guarded dispatch in a default Runtime build (no Guaranteed feature flags).
    let runtime_source = r#"
use {omega}/language/core/hardware/aarch64.omg as arm;

asm machine dit_mix(a: u32, b: u32) -> u32
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{
    mov w0, a;
    mov w1, b;
    mrs x9, DIT;
    msr DIT, #1;
    sb;
    eor w0, w0, w1;
    add w0, w0, #42;
    msr DIT, x9;
    ret;
}

public machine main()
    crashes? Trap
{
    let has_dit: bool8 = |arm|::cpu_supports(|arm|::Feature::Dit);
    let has_sb: bool8 = |arm|::cpu_supports(|arm|::Feature::Sb);
    let r: u32 = match has_dit && has_sb {
        true -> dit_mix(0x12345678u32, 0x9abcdef0u32),
        false -> (0x12345678u32 ^ 0x9abcdef0u32) +% 42u32
    };
    transition r == ((0x12345678u32 ^ 0x9abcdef0u32) +% 42u32) {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let runtime_build = make_build(&[], false);
    let runtime_dir = project::stage(
        "aarch64-dit-asm-runtime",
        &[("main.omg", runtime_source), ("build.omg", &runtime_build)],
    );
    let (rt_out, _) = observations::run(
        &runtime_dir,
        &[
            "build",
            "--offline",
            "--every-validator",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_rt",
        ],
        &["build.omg"],
    );
    assert!(
        rt_out.status.success(),
        "runtime-guarded DIT/SB build failed:\n{}",
        project::combined_output(&rt_out)
    );
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let rt_bin = runtime_dir.path().join("out_rt/dit_asm");
        let exec = std::process::Command::new(&rt_bin)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("run runtime-guarded DIT binary");
        assert!(exec.status.success());
    }

    // 3. Negative controls: every invalid DIT/SB sequence or missing/disabled feature must fail closed.
    let guaranteed_build = make_build(&[("Dit", "Guaranteed"), ("Sb", "Guaranteed")], false);
    let negative_cases: &[(&str, &str, &str)] = &[
        (
            "clear-imm0",
            "mrs x9, DIT; msr DIT, #1; msr DIT, #0; ret;",
            "msr DIT, #0",
        ),
        (
            "enable-without-save",
            "msr DIT, #1; msr DIT, x9; ret;",
            "live saved DIT",
        ),
        (
            "unrestored-return",
            "mrs x9, DIT; msr DIT, #1; sb; ret;",
            "unrestored DIT",
        ),
        (
            "overwritten-save",
            "mrs x9, DIT; msr DIT, #1; mov x9, 0; msr DIT, x9; ret;",
            "live saved value",
        ),
        (
            "narrow-alias-overwrite",
            "mrs x9, DIT; msr DIT, #1; mov w9, 0; msr DIT, x9; ret;",
            "live saved value",
        ),
        (
            "double-restore-via-copy",
            "mrs x9, DIT; mov x10, x9; msr DIT, #1; msr DIT, x9; msr DIT, x10; ret;",
            "without an active owned DIT interval",
        ),
        (
            "wrong-nesting-order",
            "mrs x9, DIT; msr DIT, #1; mrs x10, DIT; msr DIT, #1; msr DIT, x9; msr DIT, x10; ret;",
            "innermost DIT interval",
        ),
        (
            "missing-sb-before-alu",
            "mrs x9, DIT; msr DIT, #1; eor w0, w0, w0; msr DIT, x9; ret;",
            "before `sb` synchronization",
        ),
        ("narrow-mrs-reg", "mrs w9, DIT; ret;", "64-bit AArch64"),
        (
            "privileged-sysreg-mrs",
            "mrs x9, SCTLR_EL1; ret;",
            "only admits `DIT`",
        ),
        (
            "mismatched-join",
            r#"
            mov x0, 1;
            cmp x0, 0;
            mrs x9, DIT;
            msr DIT, #1;
            b.eq done;
            transition -> do_restore;
            asm machine do_restore {
                msr DIT, x9;
                transition -> done;
            }
            asm machine done {
                msr DIT, x9;
                ret;
            }
            "#,
            "mismatched active DIT",
        ),
    ];
    for (label, body, expected_msg) in negative_cases {
        let src = format!(
            r#"
use {{omega}}/language/core/hardware/aarch64.omg as arm;
asm machine bad_dit() -> u64
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{{
    mov x0, 0;
    {body}
}}
public machine main() {{
    _ = bad_dit();
}}
"#
        );
        let dir = project::stage(
            &format!("aarch64-dit-asm-neg-{label}"),
            &[("main.omg", &src), ("build.omg", &guaranteed_build)],
        );
        let (out, _) = observations::run(
            &dir,
            &["--check", "--target", "macos_arm64"],
            &["build.omg"],
        );
        project::assert_output_refused(&out, &[expected_msg], label);
    }

    // 4. Independent feature obligations: missing Sb guard or Disabled Dit/Sb must reject.
    for (label, build_src, src, expected) in [
        (
            "missing-sb-guard",
            make_build(&[], false),
            r#"
use {omega}/language/core/hardware/aarch64.omg as arm;
asm machine bad_sb()
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
{
    mrs x9, DIT;
    msr DIT, #1;
    sb;
    msr DIT, x9;
    ret;
}
public machine main() {
    match |arm|::cpu_supports(|arm|::Feature::Dit) {
        true -> bad_sb(),
        false -> {}
    };
}
"#,
            "Trap",
        ),
        (
            "disabled-dit",
            make_build(&[("Dit", "Disabled"), ("Sb", "Guaranteed")], false),
            positive_source,
            "disabled CPU feature",
        ),
        (
            "disabled-sb",
            make_build(&[("Dit", "Guaranteed"), ("Sb", "Disabled")], false),
            positive_source,
            "disabled CPU feature",
        ),
    ] {
        let dir = project::stage(
            &format!("aarch64-dit-asm-feat-{label}"),
            &[("main.omg", src), ("build.omg", &build_src)],
        );
        let (out, _) = observations::run(
            &dir,
            &["--check", "--target", "macos_arm64"],
            &["build.omg"],
        );
        project::assert_output_refused(&out, &[expected], label);
    }
}

#[test]
fn cross_target_cpu_supports_prunes_foreign_crypto_asm_and_supports_secret_ternary() {
    let source = r#"
use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/hardware/aarch64.omg as arm;
use {omega}/language/core/secret.omg as secret;

asm machine aes_x86(state: @mutable [u8; 16], key: @[u8; 16])
    requires |x86|::cpu_supports(|x86|::Feature::AesNi)
{
    aesenc $state, key;
    ret;
}

asm machine aes_arm(state: @mutable [u8; 16], key: @[u8; 16])
    requires |arm|::cpu_supports(|arm|::Feature::Aes)
{
    aese $state, key;
    ret;
}

asm machine sha_x86_secret(
    state: @mutable [|secret|::Secret<u32>; 4],
    abef: @[|secret|::Secret<u32>; 4],
    words: @[|secret|::Secret<u32>; 4]
)
    requires |x86|::cpu_supports(|x86|::Feature::ShaNi)
{
    sha256rnds2 $state, abef, words;
    ret;
}

asm machine sha_arm_secret(
    state: @mutable [|secret|::Secret<u32>; 4],
    efgh: @[|secret|::Secret<u32>; 4],
    words: @[|secret|::Secret<u32>; 4]
)
    requires |arm|::cpu_supports(|arm|::Feature::Sha2)
{
    sha256h $state, efgh, words;
    ret;
}

public machine main()
    crashes? Trap
{
    let state: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    let key: [u8; 16] = [
        1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8,
        1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8, 1u8
    ];
    match |x86|::cpu_supports(|x86|::Feature::AesNi) {
        true -> aes_x86(@mutable state, @key),
        false -> match |arm|::cpu_supports(|arm|::Feature::Aes) {
            true -> aes_arm(@mutable state, @key),
            false -> {}
        }
    };

    let s: [|secret|::Secret<u32>; 4] = [
        0x6a09e667u32 as |secret|::Secret<u32>,
        0xbb67ae85u32 as |secret|::Secret<u32>,
        0x3c6ef372u32 as |secret|::Secret<u32>,
        0xa54ff53au32 as |secret|::Secret<u32>
    ];
    let b: [|secret|::Secret<u32>; 4] = [
        0x510e527fu32 as |secret|::Secret<u32>,
        0x9b05688cu32 as |secret|::Secret<u32>,
        0x1f83d9abu32 as |secret|::Secret<u32>,
        0x5be0cd19u32 as |secret|::Secret<u32>
    ];
    let w: [|secret|::Secret<u32>; 4] = [
        0x428a2f98u32 as |secret|::Secret<u32>,
        0x71374491u32 as |secret|::Secret<u32>,
        0xb5c0fbcfu32 as |secret|::Secret<u32>,
        0xe9b5dba5u32 as |secret|::Secret<u32>
    ];
    match |x86|::cpu_supports(|x86|::Feature::ShaNi) {
        true -> sha_x86_secret(@mutable s, @b, @w),
        false -> match |arm|::cpu_supports(|arm|::Feature::Sha2) {
            true -> sha_arm_secret(@mutable s, @b, @w),
            false -> {}
        }
    };
}
"#;
    let build = r#"
use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "cross_crypto" };
    plan.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed };
    plan.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed };
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Dit, policy: CpuFeaturePolicy::Guaranteed };
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set { feature: |arm|::Feature::Sb, policy: CpuFeaturePolicy::Guaranteed };
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
}
"#;
    let dir = project::stage(
        "cross-target-cpu-supports-pruning",
        &[("main.omg", source), ("build.omg", build)],
    );
    for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
        let out_dir = format!("out_{target}");
        let (out, _) = observations::run(
            &dir,
            &[
                "build",
                "--offline",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                &out_dir,
            ],
            &["build.omg"],
        );
        assert!(
            out.status.success(),
            "cross-target build for {target} failed:\n{}",
            project::combined_output(&out)
        );
    }
    let (psi_out, _) = observations::run(&dir, &["run", "--target", "macos_arm64"], &["build.omg"]);
    assert!(
        psi_out.status.success(),
        "Psi execution of cross-target crypto dispatch failed:\n{}",
        project::combined_output(&psi_out)
    );
}

#[test]
fn aarch64_verbatim_dit_exact_bytes_and_initially_on_dit_preservation() {
    let build = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_verbatim" };
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    plan.cpu_features.linux_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    plan.cpu_features.linux_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
}
"#;

    // 1. Positive: `verbatim` AArch64 asm machine with authored DIT+SB+nop preserves
    //    its exact machine words under `--every-validator`, and nested DIT
    //    restores an already-ON caller `PSTATE.DIT = 1 << 24` in the interpreter.
    let positive_source = r#"use {omega}/language/core/hardware/aarch64.omg as arm;

asm machine verbatim_dit_barrier()
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
    verbatim
{
    mrs x9, DIT;
    msr DIT, #1;
    sb;
    nop;
    msr DIT, x9;
    ret;
}

asm machine nested_dit_preserves_caller_on() -> u64
    requires |arm|::cpu_supports(|arm|::Feature::Dit)
    requires |arm|::cpu_supports(|arm|::Feature::Sb)
{
    mrs x9, DIT;
    msr DIT, #1;
    sb;
    mrs x10, DIT;
    msr DIT, #1;
    sb;
    msr DIT, x10;
    mrs x0, DIT;
    msr DIT, x9;
    ret;
}

public machine main()
    crashes? Trap
{
    verbatim_dit_barrier();
    let inner_dit: u64 = nested_dit_preserves_caller_on();
    transition inner_dit == 16777216u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;

    let dir = project::stage(
        "aarch64-verbatim-dit-positive",
        &[("main.omg", positive_source), ("build.omg", build)],
    );
    let (psi_out, _) = observations::run(&dir, &["run", "--target", "macos_arm64"], &["build.omg"]);
    assert!(
        psi_out.status.success(),
        "Psi execution of verbatim DIT + nested initially-ON DIT failed:\n{}",
        project::combined_output(&psi_out)
    );
    for target in ["macos_arm64", "linux_arm64"] {
        let out_dir = format!("out_{target}");
        let (build_out, _) = observations::run(
            &dir,
            &[
                "build",
                "--offline",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                &out_dir,
            ],
            &["build.omg"],
        );
        assert!(
            build_out.status.success(),
            "verbatim DIT build failed for `{target}`:\n{}",
            project::combined_output(&build_out)
        );
        let bytes = std::fs::read(dir.path().join(&out_dir).join("dit_verbatim")).unwrap();
        let has_verbatim_sequence = bytes.windows(24).any(|window| {
            let w0 = u32::from_le_bytes(window[0..4].try_into().unwrap());
            let w1 = u32::from_le_bytes(window[4..8].try_into().unwrap());
            let w2 = u32::from_le_bytes(window[8..12].try_into().unwrap());
            let w3 = u32::from_le_bytes(window[12..16].try_into().unwrap());
            let w4 = u32::from_le_bytes(window[16..20].try_into().unwrap());
            let w5 = u32::from_le_bytes(window[20..24].try_into().unwrap());
            let rt = w0 & 0x1f;
            (w0 & 0xffff_ffe0) == 0xd53b_42a0
                && w1 == 0xd503_415f
                && w2 == 0xd503_30ff
                && w3 == 0xd503_201f
                && w4 == (0xd51b_42a0 | rt)
                && w5 == 0xd65f_03c0
        });
        assert!(
            has_verbatim_sequence,
            "expected exact contiguous 24-byte verbatim DIT+SB+nop+restore+ret sequence in `{target}` binary"
        );
    }

    // 2. Non-exact-control `verbatim` secret AArch64 asm machine:
    //    Per `wiki/spec/language/assembly.md#verbatim-assembly`, a legal
    //    surrounding compiler prologue/epilogue may establish DIT around the
    //    untouched verbatim body when `Dit` + `Sb` are guaranteed, while
    //    `Dit = Disabled` must fail closed.
    let verbatim_secret_source = r#"use {omega}/language/core/secret.omg as secret;

asm machine verbatim_secret_nop(
    a: |secret|::Secret<u32>
)
    verbatim
{
    nop;
    ret;
}

public machine main()
{
    verbatim_secret_nop(1u32 as |secret|::Secret<u32>);
}
"#;
    let disabled_dit_build = r#"use {omega}/language/core/hardware/aarch64.omg as arm;
use main.omg as app;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "dit_verbatim_neg" };
    plan.cpu_features.macos_arm64[0] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Dit,
        policy: CpuFeaturePolicy::Disabled,
    };
    plan.cpu_features.macos_arm64[1] = CpuFeatureSetting::<|arm|::Feature>::Set {
        feature: |arm|::Feature::Sb,
        policy: CpuFeaturePolicy::Guaranteed,
    };
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
}
"#;
    let neg_dir = project::stage(
        "aarch64-verbatim-dit-disabled-secret",
        &[
            ("main.omg", verbatim_secret_source),
            ("build.omg", disabled_dit_build),
        ],
    );
    let (neg_out, _) = observations::run(
        &neg_dir,
        &[
            "build",
            "--offline",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out_neg",
        ],
        &["build.omg"],
    );
    let neg_text = project::combined_output(&neg_out);
    assert!(
        !neg_out.status.success(),
        "verbatim secret AArch64 asm machine with Dit=Disabled must fail closed:\n{neg_text}"
    );
    assert!(
        neg_text.contains("Feature::Dit") || neg_text.contains("DIT"),
        "expected verbatim secret AArch64 asm machine with Dit=Disabled to fail on DIT policy, got:\n{neg_text}"
    );
}
