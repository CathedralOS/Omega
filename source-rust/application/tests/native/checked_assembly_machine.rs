// We test checked `asm machine` blocks across x86-64 and AArch64: register
// initialization and local-edge contracts, zero-overhead adjacent emission,
// port I/O and software-interrupt authority, modeled Psi system registers, and
// zero-prologue hardware entry images.
#[path = "../support/observations.rs"]
mod observations;
use observations::project;
use platform_custody::temporary_directory::TemporaryDirectory;

fn stage_source(source: &str) -> TemporaryDirectory {
    project::stage("checked-assembly", &[("main.omg", source)])
}

fn check_x86_source(source: &str) -> (std::process::Output, String) {
    observations::run(
        &stage_source(source),
        &["--check", "--target", "linux_x86_64"],
        &["main.omg"],
    )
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
    let wrong = ANSWER.replace("mov eax, 42", "mov eax, 41");
    let (status, report) = check_x86_source(&wrong);
    assert!(!status.status.success(), "{report}");
    assert!(
        report.contains("entry requirement of assembly block") && report.contains("finish"),
        "{report}"
    );
}

#[test]
fn a_working_register_has_no_default_incoming_value() {
    let unreadable = ANSWER.replace("mov eax, 42", "mov eax, ecx");
    let (status, report) = check_x86_source(&unreadable);
    assert!(!status.status.success(), "{report}");
    assert!(report.contains("reads a register before"), "{report}");
}

#[test]
fn moves_can_only_read_registers_initialized_in_the_same_machine() {
    let source = "asm machine main() { mov eax, 37; mov ecx, eax; ret; }";
    let (status, report) = check_x86_source(source);
    assert!(status.status.success(), "{report}");
    for moves in [
        "mov ecx, eax",
        "mov eax, 37; ret; } asm machine other() { mov ecx, eax",
    ] {
        let (status, report) =
            check_x86_source(&source.replace("mov eax, 37; mov ecx, eax", moves));
        assert!(!status.status.success(), "{report}");
        assert!(report.contains("reads a register before"), "{report}");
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
    let (status, report) = check_x86_source(SPECIALIZED);
    assert!(status.status.success(), "{report}");
    let (status, report) = check_x86_source(&SPECIALIZED.replace("mov eax, 9", "mov eax, 11"));
    assert!(!status.status.success(), "{report}");
    assert!(
        report.contains("ensures") && report.contains("specialized"),
        "{report}"
    );
}

#[test]
fn the_artifact_retains_the_local_edge_and_its_discharged_precondition() {
    use terminal_psi::AssemblyExitConstraint::{Adjacent, ScalarReturn};

    let scratch = stage_source(ANSWER);
    let output = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            "answer.psi",
            "--target",
            "linux_x86_64",
            "main.omg",
        ],
    );
    assert!(output.status.success(), "{output:?}");
    let bytes = std::fs::read(scratch.path().join("answer.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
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

#[test]
fn an_adjacent_edge_emits_no_jump_or_register_setup() {
    let scratch = stage_source(ANSWER);
    assert_immediate_return_image(scratch.path(), &["main.omg"], &[42]);
}

#[test]
fn selecting_call_inlining_preserves_the_checked_assembly_call_and_return() {
    let build = r#"
use main.omg as app;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "assembly_return" };
    Optimizations::enable(@mutable plan.optimizations, Optimization::SelectedAcyclicCallInlining);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "inlined-checked-assembly",
        &[("build.omg", build), ("main.omg", ANSWER)],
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

fn assert_immediate_return_image(directory: &std::path::Path, inputs: &[&str], expected: &[u32]) {
    let mut options = vec!["build", "--target", "linux_x86_64", "--build-dir", "image"];
    options.extend_from_slice(inputs);
    let output = project::omega(directory, &options);
    assert!(output.status.success(), "{output:?}");
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let executable = report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .expect("published native executable");
    let image = std::fs::read(directory.join(executable)).unwrap();
    // Follow a direct CALL in the image. Its destination begins with the
    // authored immediate write and the very next byte starts RET. A branch or
    // register copy at `finish` breaks this assertion even if main still exits 0.
    let called_bodies = image.windows(5).enumerate().filter_map(|(offset, call)| {
        if call[0] != 0xe8 {
            return None;
        }
        let displacement = i32::from_le_bytes(call[1..].try_into().unwrap());
        let start = (offset + 5).checked_add_signed(displacement as isize)?;
        image.get(start..)
    });
    assert!(
        called_bodies.into_iter().any(|callee| {
            expected
                .iter()
                .try_fold(callee, |remaining, &value| {
                    after_write_to_eax(remaining, value)
                })
                .is_some_and(|tail| tail.first() == Some(&0xc3))
        }),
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
    let scratch = stage_source(&source);
    assert_immediate_return_image(scratch.path(), &["main.omg"], &[1, 42]);
    observations::assert_silent_return(|| stage_source(&source), &["main.omg"]);
    let missing_intermediate = source.replace("mov eax, 1;", "mov eax, 2;");
    let (output, report) = check_x86_source(&missing_intermediate);
    assert!(
        !output.status.success()
            && report.contains("entry requirement of assembly block")
            && report.contains("finish"),
        "{report}"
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
    target: &str,
) -> (TemporaryDirectory, std::process::Output, String) {
    let project = stage_source(source);
    let (output, report) = observations::run(
        &project,
        &[
            "psi",
            "inspect",
            "--machine",
            "acknowledge",
            "--target",
            target,
            "--output",
            "ports.psi",
        ],
        &["main.omg"],
    );
    (project, output, report)
}

#[test]
fn port_writes_retain_their_operands_and_require_an_x86_environment() {
    use std::sync::Arc;
    use terminal_interpreter::{
        TerminalProgram, TerminalRuntimeSupplyRequest, terminal_target_context,
    };

    let (project, output, report) = inspect_port_writes(PORT_WRITES, "uefi_x86_64");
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

    let bytes = std::fs::read(project.path().join("ports.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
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
    let program = TerminalProgram::admit(&authorized);
    for (name, compatible) in [("uefi_x86_64", true), ("linux_arm64", false)] {
        let target = terminal_target_context(authorized.artifact().view(), name);
        let supplies = program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                target_machines: Some(&target),
                target_layouts: None,
                native_code_layouts: None,
                memory_ordering: None,
                x86_flags: None,
            })
            .unwrap();
        let requirements = program.execution_requirements(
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
    let (_, status, report) =
        inspect_port_writes(&PORT_WRITES.replace("0x31u8", "0x31u16"), "uefi_x86_64");
    assert!(
        !status.status.success()
            && report.contains("scalar carrier `u16`")
            && report.contains("context requires `u8`"),
        "{report}"
    );
}

#[test]
fn a_port_write_infers_its_service_when_the_ceiling_is_omitted() {
    let source = PORT_WRITES.replace(" reaches |assembly|::PortIo", "");
    let (_, output, report) = inspect_port_writes(&source, "uefi_x86_64");
    assert!(output.status.success(), "{report}");
    assert!(report.contains("kind=PortWrite "), "{report}");
}

#[test]
fn an_unrelated_service_cannot_authorize_a_port_write() {
    let source = PORT_WRITES
        .replace(
            "use {omega}/language/core/hardware/assembly.omg;",
            "use {omega}/language/core/hardware/assembly.omg;\npublic boundary trait Other {}",
        )
        .replace("reaches |assembly|::PortIo", "reaches Other");
    let (_, output, report) = inspect_port_writes(&source, "uefi_x86_64");
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "assembly operation reaches PortIo outside this machine's authored service ceiling"
        ) && !report.contains("defect of the checker"),
        "{report}"
    );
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
    let (_, result, report) = inspect_port_writes(source, "uefi_x86_64");
    assert!(
        !result.status.success() && report.contains("register before"),
        "{report}"
    );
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
    let (_, refused, report) = inspect_port_writes(&source.replace("ebx", "eax"), "uefi_x86_64");
    assert!(
        !refused.status.success() && report.contains("register before"),
        "{report}"
    );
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
    let (run, report) = observations::run(
        &stage_source(positive),
        &["run", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    assert!(run.status.success() && run.stdout.is_empty(), "{report}");

    let uninitialized = positive.replace("mov eax, seed;\n    ", "");
    let (refused, refused_report) = check_x86_source(&uninitialized);
    assert!(
        !refused.status.success()
            && refused_report.contains("initialized register on its incoming edge"),
        "{refused_report}"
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
    let (run, report) = observations::run(
        &stage_source(positive),
        &["run", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    assert!(run.status.success() && run.stdout.is_empty(), "{report}");

    let wrong_edge = positive.replace("transition -> done;", "transition -> missing;");
    let (bad_edge, bad_edge_report) = check_x86_source(&wrong_edge);
    assert!(
        !bad_edge.status.success()
            && bad_edge_report.contains("assembly transition requires an adjacent visible block"),
        "{bad_edge_report}"
    );

    let wrong_fact = positive.replace("requires $output == SEVEN", "requires $output == 9");
    let (bad_fact, bad_fact_report) = check_x86_source(&wrong_fact);
    assert!(
        !bad_fact.status.success()
            && bad_fact_report.contains("entry requirement of assembly block")
            && bad_fact_report.contains("done"),
        "{bad_fact_report}"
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
    let (run, report) = observations::run(
        &stage_source(drain),
        &["run", "--target", "linux_x86_64"],
        &["main.omg"],
    );
    assert!(run.status.success() && run.stdout.is_empty(), "{report}");

    // Both forms of transition must reach the next physical block. A real
    // jump may skip a block, but a synthesized trampoline would change the code.
    for (before, after) in [
        ("transition -> check;", "transition -> done;"),
        ("transition -> step;", "transition -> done;"),
    ] {
        let (output, report) = check_x86_source(&drain.replace(before, after));
        assert!(
            !output.status.success()
                && report.contains("assembly transition requires an adjacent visible block"),
            "{report}"
        );
    }
    for (before, after, reason) in [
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
    ] {
        let (output, report) = check_x86_source(&drain.replace(before, after));
        assert!(
            !output.status.success() && report.contains(reason),
            "{report}"
        );
    }

    // Negative twin 1: conditional branch without explicit adjacent `transition -> next;`.
    let missing_not_taken = drain.replace("transition -> step;", "");
    let (bad_term, bad_term_report) = check_x86_source(&missing_not_taken);
    assert!(
        !bad_term.status.success() && bad_term_report.contains("complete explicit terminator"),
        "{bad_term_report}"
    );

    // Negative twin 2: false block `ensures` guarantee on a nested `asm machine`.
    let bad_ensures = drain.replace("ensures eax == 42u32", "ensures eax == 99u32");
    let (bad_ensures_output, bad_ensures_report) = check_x86_source(&bad_ensures);
    assert!(
        !bad_ensures_output.status.success() && bad_ensures_report.contains("add_them"),
        "{bad_ensures_report}"
    );

    // Negative twin 3: duplicate register in `registers` clause.
    let duplicate_register =
        drain.replace("registers eax = a, edx = b", "registers eax = a, eax = b");
    let (duplicate_output, duplicate_report) = check_x86_source(&duplicate_register);
    assert!(
        !duplicate_output.status.success()
            && duplicate_report.contains("binds `eax` more than once"),
        "{duplicate_report}"
    );

    // Negative twin 4: `registers` clause on a nested `asm machine` block.
    let nested_register = drain.replace(
        "asm machine check {",
        "asm machine check registers eax = 1 {",
    );
    let (nested_output, nested_report) = check_x86_source(&nested_register);
    assert!(
        !nested_output.status.success()
            && nested_report.contains("only permitted on an independently entered `asm machine`"),
        "{nested_report}"
    );
}

#[test]
fn asm_machine_conditional_branch_executes_natively_and_in_psi() {
    let source = if cfg!(target_arch = "aarch64") {
        r#"
asm machine countdown(seed: u32) -> u32
requires seed == 2u32
ensures result == 0u32
terminates?
registers w0 = seed
{
    transition -> loop_head;

    asm machine loop_head
    requires w0 > 0u32
    {
        subs w0, w0, 1;
        b.eq done;
        transition -> repeat;

        asm machine repeat
        requires w0 > 0u32
        {
            b loop_head;
        }
    }

    asm machine done
    requires w0 == 0u32
    ensures w0 == 0u32
    {
        ret;
    }
}

public machine main() terminates? crashes? Trap {
    match countdown(2u32) == 0u32 { true -> ok(), false -> bad() };
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
    } else {
        r#"
asm machine countdown(seed: u32) -> u32
requires seed == 2u32
ensures result == 0u32
terminates?
registers eax = seed
{
    transition -> loop_head;

    asm machine loop_head
    requires eax > 0u32
    {
        sub eax, 1;
        jz done;
        transition -> repeat;

        asm machine repeat
        requires eax > 0u32
        {
            jmp loop_head;
        }
    }

    asm machine done
    requires eax == 0u32
    ensures eax == 0u32
    {
        ret;
    }
}

public machine main() terminates? crashes? Trap {
    match countdown(2u32) == 0u32 { true -> ok(), false -> bad() };
    machine ok() {}
    machine bad() crashes Trap { crash Trap; }
}
"#
    };
    observations::assert_silent_return(|| stage_source(source), &["main.omg"]);
}

#[test]
fn interpreted_system_registers_and_gdt_require_and_update_supplied_psi_model() {
    use std::sync::Arc;
    use terminal_interpreter::{
        TerminalDescriptorTableState, TerminalExecutionStatus, TerminalInstantiation,
        TerminalInterpretError, TerminalProcessorStateEnvironment, TerminalProgram,
        TerminalRuntimeSupplyRequest, TerminalX86FlagsEnvironment, terminal_target_context,
    };
    use terminal_psi::{ControlRegister, RegisterOperation, SystemRegister};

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
    let directory = stage_source(x86_source);
    let (output, report) = observations::run(
        &directory,
        &[
            "psi",
            "inspect",
            "--machine",
            "exercise",
            "--target",
            "uefi_x86_64",
            "--output",
            "x86.psi",
        ],
        &["main.omg"],
    );
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(directory.path().join("x86.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    let authorized = psi_authorization::authorize_terminal_artifact(
        Arc::new(artifact),
        Some(&psi_authorization::HostProducerTrust::accept(
            "test compiler",
        )),
    )
    .unwrap();
    let program = TerminalProgram::admit(&authorized);
    let target = terminal_target_context(authorized.artifact().view(), "uefi_x86_64");
    let base_supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: Some(&target),
            target_layouts: None,
            native_code_layouts: None,
            memory_ordering: None,
            x86_flags: Some(TerminalX86FlagsEnvironment::new(0x202).unwrap()),
        })
        .unwrap();

    // Without a supplied processor model, preflight must reject explicitly.
    let missing = program.execution_requirements(
        terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&base_supplies),
    );
    assert!(
        matches!(
            missing,
            Err(TerminalInterpretError::UnsupportedCapability(
                terminal_interpreter::TerminalUnsupportedCapability::RegisterAccess {
                    operation: RegisterOperation::SystemRead(SystemRegister::Control(
                        ControlRegister::Cr0
                    ))
                }
            ))
        ),
        "{missing:?}"
    );

    // With the supplied x86-64 processor model, Psi executes end-to-end and
    // updates the live modeled state.
    let model = TerminalProcessorStateEnvironment::x86_64()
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
    let supplied = base_supplies.with_processor_state(model).unwrap();
    program
        .execution_requirements(
            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&supplied),
        )
        .unwrap();
    let mut instance = program
        .instantiate(TerminalInstantiation {
            installation: Some(&supplied),
            ..TerminalInstantiation::default()
        })
        .unwrap();
    let mut meter = terminal_work::WorkMeter::with_budget(10_000);
    let outcome = instance.invoke(&mut meter).unwrap();
    assert!(
        matches!(outcome, TerminalExecutionStatus::Complete(_)),
        "{outcome:?}"
    );
    assert_eq!(instance.x86_flags().unwrap().snapshot(), 0x002);
    assert_eq!(
        instance
            .processor_state()
            .unwrap()
            .descriptor_tables()
            .unwrap()
            .gdtr_base,
        0x0000_0000_0010_0000
    );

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
    let arm_directory = stage_source(arm_source);
    let (arm_output, arm_report) = observations::run(
        &arm_directory,
        &[
            "psi",
            "inspect",
            "--machine",
            "exercise",
            "--target",
            "linux_arm64",
            "--output",
            "arm.psi",
        ],
        &["main.omg"],
    );
    assert!(arm_output.status.success(), "{arm_report}");
    let arm_bytes = std::fs::read(arm_directory.path().join("arm.psi")).unwrap();
    let arm_artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&arm_bytes).unwrap();
    let arm_auth = psi_authorization::authorize_terminal_artifact(
        Arc::new(arm_artifact),
        Some(&psi_authorization::HostProducerTrust::accept(
            "test compiler",
        )),
    )
    .unwrap();
    let arm_program = TerminalProgram::admit(&arm_auth);
    let arm_target = terminal_target_context(arm_auth.artifact().view(), "linux_arm64");
    let arm_base = arm_program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: Some(&arm_target),
            target_layouts: None,
            native_code_layouts: None,
            memory_ordering: None,
            x86_flags: None,
        })
        .unwrap();
    assert!(matches!(
        arm_program.execution_requirements(
            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&arm_base),
        ),
        Err(TerminalInterpretError::UnsupportedCapability(
            terminal_interpreter::TerminalUnsupportedCapability::RegisterAccess {
                operation: RegisterOperation::SystemRead(SystemRegister::SctlrEl1)
            }
        ))
    ));
    let arm_model = TerminalProcessorStateEnvironment::aarch64()
        .with_system_register(SystemRegister::SctlrEl1, 42u64)
        .unwrap()
        .with_system_register(SystemRegister::EsrEl1, 99u64)
        .unwrap();
    let arm_supplied = arm_base.with_processor_state(arm_model).unwrap();
    arm_program
        .execution_requirements(
            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&arm_supplied),
        )
        .unwrap();
    let mut arm_instance = arm_program
        .instantiate(TerminalInstantiation {
            installation: Some(&arm_supplied),
            ..TerminalInstantiation::default()
        })
        .unwrap();
    let arm_outcome = arm_instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(10_000))
        .unwrap();
    assert!(
        matches!(arm_outcome, TerminalExecutionStatus::Complete(_)),
        "{arm_outcome:?}"
    );
    assert_eq!(
        arm_instance
            .processor_state()
            .unwrap()
            .system_register(SystemRegister::SctlrEl1),
        Some(77u64)
    );
}

#[test]
fn exact_control_hardware_entry_emits_zero_prologue_x86_64_image() {
    use terminal_psi::{AssemblyExitConstraint, AssemblyHardwareEntry};

    let build = r#"use main.omg as app;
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
        &[("build.omg", build), ("main.omg", main_source)],
    );

    // 1. Emit canonical Terminal Psi and confirm the hardware-entry exit constraint survives round-trip.
    let psi_emission = project::omega(
        scratch.path(),
        &[
            "--target",
            "uefi_x86_64",
            "--emit-psi",
            "stub.psi",
            "build.omg",
        ],
    );
    assert!(
        psi_emission.status.success(),
        "emit-psi failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_emission.stdout),
        String::from_utf8_lossy(&psi_emission.stderr),
    );
    let psi_bytes = std::fs::read(scratch.path().join("stub.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap();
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

    // 2. Build the native x86-64 PE32+ image through all 15 native stages (zero-prologue validation + independent preservation replay).
    let native_build = project::omega(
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
    assert!(
        native_build.status.success(),
        "uefi_x86_64 native build failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&native_build.stdout),
        String::from_utf8_lossy(&native_build.stderr),
    );
    let image = std::fs::read(scratch.path().join("out/syscall_stub_efi.exe")).unwrap();
    // Emitted machine code must contain `swapgs; swapgs` (`0f 01 f8 0f 01 f8`) and `sysretq` (`48 0f 07`).
    assert!(
        image
            .windows(6)
            .any(|instruction_bytes| instruction_bytes == [0x0f, 0x01, 0xf8, 0x0f, 0x01, 0xf8]),
        "native x86-64 image must contain paired `swapgs` bytes"
    );
    assert!(
        image
            .windows(3)
            .any(|instruction_bytes| instruction_bytes == [0x48, 0x0f, 0x07]),
        "native x86-64 image must contain `sysretq` (`48 0f 07`) bytes"
    );

    // 3. Negative twin: omitting the exit `swapgs` before `sysretq` must refuse.
    let bad_scratch = project::stage(
        "exact-control-hardware-entry-bad-gs",
        &[
            ("build.omg", build),
            (
                "main.omg",
                &main_source.replace("swapgs;\n    swapgs;", "swapgs;"),
            ),
        ],
    );
    let missing_swapgs_check = project::omega(
        bad_scratch.path(),
        &["--check", "--target", "uefi_x86_64", "build.omg"],
    );
    assert!(
        !missing_swapgs_check.status.success(),
        "SYSCALL entry forgetting exit swapgs must refuse:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&missing_swapgs_check.stdout),
        String::from_utf8_lossy(&missing_swapgs_check.stderr),
    );
}

#[test]
fn software_interrupt_requires_constant_u8_vector_and_dual_authority() {
    use terminal_psi::{OperationKind, RegisterAccessEvent};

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
    let psi_emission = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            "int48.psi",
            "--target",
            "linux_x86_64",
            "main.omg",
        ],
    );
    assert!(
        psi_emission.status.success(),
        "emit-psi for int 48 failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_emission.stdout),
        String::from_utf8_lossy(&psi_emission.stderr),
    );
    let psi_bytes = std::fs::read(scratch.path().join("int48.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap();
    assert!(
        artifact.view().module().machines.iter().any(|machine| {
            machine.blocks.iter().any(|block| {
                block.operations.iter().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::RegisterAccess {
                            event: RegisterAccessEvent::SoftwareInterrupt { vector: 48 },
                            ..
                        }
                    )
                })
            })
        }),
        "published Terminal Psi must carry RegisterAccessEvent::SoftwareInterrupt {{ vector: 48 }}"
    );

    // Negative 1: missing InterruptControl reach must refuse.
    let without_interrupt_control = positive.replace(
        "|assembly|::MachineControl + |assembly|::InterruptControl",
        "|assembly|::MachineControl",
    );
    let (status, report) = check_x86_source(&without_interrupt_control);
    assert!(
        !status.status.success(),
        "missing InterruptControl must refuse:\n{report}"
    );

    // Negative 2: missing MachineControl reach must refuse.
    let without_machine_control = positive.replace(
        "|assembly|::MachineControl + |assembly|::InterruptControl",
        "|assembly|::InterruptControl",
    );
    let (status, report) = check_x86_source(&without_machine_control);
    assert!(
        !status.status.success(),
        "missing MachineControl must refuse:\n{report}"
    );

    // Negative 3: out-of-range vector 256 must refuse.
    let out_of_range_vector = positive.replace("int 48", "int 256");
    let (status, report) = check_x86_source(&out_of_range_vector);
    assert!(!status.status.success(), "int 256 must refuse:\n{report}");

    // Negative 4: non-constant variable vector must refuse.
    let runtime_vector = positive.replace("int 48", "int v");
    let (status, report) = check_x86_source(&runtime_vector);
    assert!(
        !status.status.success(),
        "non-constant int v must refuse:\n{report}"
    );
}

#[test]
fn port_io_16_32_and_rdtsc_enforce_authority_and_execute_natively() {
    use terminal_psi::{OperationKind, RegisterAccessEvent};

    let positive = r#"
use {omega}/language/core/hardware/assembly.omg as assembly;

machine read_port16(port: u16) -> u16 reaches |assembly|::PortIo {
    mutable v: u16 = 0u16;
    read(@write v, port);
    v
    asm machine read(dst: @write u16, port: u16) {
        inw $dst, port;
        ret;
    }
}

asm machine write_port16(port: u16, val: u16) reaches |assembly|::PortIo {
    outw port, val;
    ret;
}

machine read_port32(port: u16) -> u32 reaches |assembly|::PortIo {
    mutable v: u32 = 0u32;
    read(@write v, port);
    v
    asm machine read(dst: @write u32, port: u16) {
        inl $dst, port;
        ret;
    }
}

asm machine write_port32(port: u16, val: u32) reaches |assembly|::PortIo {
    outl port, val;
    ret;
}

machine read_tsc() -> u64 reaches none {
    mutable t: u64 = 0u64;
    read(@write t);
    t
    asm machine read(dst: @write u64) {
        rdtsc $dst;
        ret;
    }
}

machine ok() reaches none {}

machine fail() reaches none crashes? Trap {
    crash Trap;
}

public machine main() reaches none crashes? Trap {
    let t1: u64 = read_tsc();
    let t2: u64 = read_tsc();
    transition t1 > 0u64 && t2 >= t1 {
        true -> ok(),
        false -> fail()
    }
}
"#;
    let scratch = stage_source(positive);
    let psi_emission = project::omega(
        scratch.path(),
        &[
            "--emit-psi",
            "port_tsc.psi",
            "--target",
            "linux_x86_64",
            "main.omg",
        ],
    );
    assert!(
        psi_emission.status.success(),
        "emit-psi for 16/32-bit port I/O and rdtsc failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_emission.stdout),
        String::from_utf8_lossy(&psi_emission.stderr),
    );
    let psi_bytes = std::fs::read(scratch.path().join("port_tsc.psi")).unwrap();
    let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(&psi_bytes).unwrap();
    let has_event = |matches_event: &dyn Fn(&RegisterAccessEvent) -> bool| {
        artifact.view().module().machines.iter().any(|machine| {
            machine.blocks.iter().any(|block| {
                block.operations.iter().any(|operation| {
                    matches!(
                        &operation.kind,
                        OperationKind::RegisterAccess { event, .. } if matches_event(event)
                    )
                })
            })
        })
    };
    assert!(has_event(&|event| matches!(
        event,
        RegisterAccessEvent::PortRead16 { .. }
    )));
    assert!(has_event(&|event| matches!(
        event,
        RegisterAccessEvent::PortWrite16 { .. }
    )));
    assert!(has_event(&|event| matches!(
        event,
        RegisterAccessEvent::PortRead32 { .. }
    )));
    assert!(has_event(&|event| matches!(
        event,
        RegisterAccessEvent::PortWrite32 { .. }
    )));
    assert!(has_event(&|event| matches!(
        event,
        RegisterAccessEvent::TimeStampCounterRead
    )));

    // Build and execute native x86-64 binary verifying rdtsc returns monotonic non-zero ticks.
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let output_directory = scratch.path().join("out");
        let native_build = project::omega(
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
        assert!(
            native_build.status.success(),
            "native build for rdtsc failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&native_build.stdout),
            String::from_utf8_lossy(&native_build.stderr),
        );
        let executable = output_directory.join("omega-program");
        let run = std::process::Command::new(&executable).output().unwrap();
        assert!(
            run.status.success(),
            "native rdtsc binary failed: status={:?} stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
    }

    // Negative 1: inw without PortIo must refuse.
    let no_port_inw = r#"
use {omega}/language/core/hardware/assembly.omg as assembly;

machine bad_inw(port: u16) -> u16 reaches none {
    mutable v: u16 = 0u16;
    read(@write v, port);
    v
    asm machine read(dst: @write u16, port: u16) {
        inw $dst, port;
        ret;
    }
}

public machine main() {}
"#;
    let (status, report) = check_x86_source(no_port_inw);
    assert!(
        !status.status.success(),
        "inw without PortIo must refuse:\n{report}"
    );

    // Negative 2: outl without PortIo must refuse.
    let no_port_outl = r#"
use {omega}/language/core/hardware/assembly.omg as assembly;

asm machine bad_outl(port: u16, val: u32) reaches none {
    outl port, val;
    ret;
}

public machine main() {}
"#;
    let (status, report) = check_x86_source(no_port_outl);
    assert!(
        !status.status.success(),
        "outl without PortIo must refuse:\n{report}"
    );
}
