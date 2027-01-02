//! Adversarial red-team test suite for the independent native PCC verifier.
//!
//! Proves fail-closed rejection across every required tamper class—even when
//! the attacker recomputes BOTH outer BLAKE3 hashes (`text_digest` and the
//! trailing `PSINWIT\0` commitment) after tampering:
//!   1. Flipping a register operand in emitted machine bytes (dest, src, unsaved callee-saved),
//!   2. Deleting a bounds/overflow trap or shifting its offset by 1 byte (x86_64 & aarch64),
//!   3. Swapping `PSINWIT\0` rows (`OpSpan`, `HomeEntry`, `ObligationEntry`) between two functions,
//!   4. Corrupting a callee-saved restore, stack-pointer adjustment, or stack probe (x86_64 & aarch64),
//!   5. Injecting stray inter-function bytes, unknown opcodes, mid-instruction branches,
//!      forged Section 6 / `PSIOEVD\0` certificates, or mismatched `.psi` identities.

#![forbid(unsafe_code)]

use native_pcc_verifier::{
    FunctionWitnessDescriptor, HomeEntry, HomeKind, NativePccError, ObligationEntry,
    ObligationKind, OpSpan, WitnessAbi, WitnessArchitecture, WitnessBuilder,
    recompute_witness_outer_hashes, verify_native_body, verify_native_body_from_psi_bytes,
};
use native_pcc_witness::{
    HOME_FLAG_ENTRY_PARAM, HOME_FLAG_OP_RESULT, OBLIGATION_FLAG_DOMINATING_BRANCH,
    OP_SPAN_FLAG_BODY_OP, OP_SPAN_FLAG_CONTROL, OP_SPAN_FLAG_EPILOGUE, OP_SPAN_FLAG_PROLOGUE,
    OP_SPAN_FLAG_RETURN, OP_SPAN_FLAG_TRAP,
};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, EvidenceIdentity, IntegerSign, IntegerType, MachineId,
    ObligationId, OperationId, Proposition, ScalarType, ValueId,
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
    TerminalMachine, TerminalMachineResult, TerminalModule, Terminator, TrappingIntegerOperation,
    ValueDeclaration,
};
use terminal_wire::proof_ledger::{MachineKey, ProofIndex, ProofLedger};
use terminal_wire::{ObligationEvidenceSeal, build_identity_optimization_execution_record};

fn scalar_i64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

fn value_decl(id: u64) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: scalar_i64(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    }
}

fn truth_envelope(evidence_id: u64) -> ProofEvidenceEnvelope {
    ProofEvidenceEnvelope {
        identity: EvidenceIdentity::new(evidence_id).unwrap(),
        proof_system_marker: ProofSystemMarker::CURRENT,
        proof: ProofNode {
            conclusion: Proposition::Truth,
            rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
        },
    }
}

fn two_machine_module() -> TerminalModule {
    // Machine 1:
    //   param v1 (rdi), param v2 (rsi)
    //   op 1: v3 = ExactIntegerAdd(v1, v2, obligation 1)
    //   op 2: v4 = TrappingInteger::Add(v3, v2)   (requires hardware trap!)
    //   return v4
    let m1_id = MachineId::new(1).unwrap();
    let b1 = BlockId::new(1).unwrap();
    let v1 = ValueId::new(1).unwrap();
    let v2 = ValueId::new(2).unwrap();
    let v3 = ValueId::new(3).unwrap();
    let v4 = ValueId::new(4).unwrap();
    let obl1 = ObligationId::new(1).unwrap();

    let mut m1_contract = MachineContract::empty(ContractId::new(1).unwrap());
    m1_contract.parameters = vec![value_decl(1), value_decl(2)];
    m1_contract.parameter_order = vec![BoundaryParameterKind::Scalar; 2];
    m1_contract.result = TerminalMachineResult::Scalar(value_decl(4));
    let machine1 = TerminalMachine {
        call_formations: Default::default(),
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        id: m1_id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: b1,
        blocks: vec![Block {
            id: b1,
            parameters: Vec::new().into(),
            erased_scalar_formals: Default::default(),
            erased_proof_formals: Default::default(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(value_decl(3)),
                    OperationKind::ExactIntegerAdd {
                        left: v1,
                        right: v2,
                        obligation: obl1,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(value_decl(4)),
                    OperationKind::TrappingInteger {
                        operation: TrappingIntegerOperation::Add {
                            left: v3,
                            right: v2,
                        },
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: v4,
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        }]
        .into(),
        contract: m1_contract,
    };

    // Machine 2 (distinct operation/value/obligation IDs to test cross-function row swaps):
    //   param v10 (rdi), param v11 (rsi)
    //   op 10: v12 = ExactIntegerSubtract(v10, v11, obligation 20)
    //   return v12
    let m2_id = MachineId::new(2).unwrap();
    let v10 = ValueId::new(10).unwrap();
    let v11 = ValueId::new(11).unwrap();
    let v12 = ValueId::new(12).unwrap();
    let obl20 = ObligationId::new(20).unwrap();

    let mut m2_contract = MachineContract::empty(ContractId::new(2).unwrap());
    m2_contract.parameters = vec![value_decl(10), value_decl(11)];
    m2_contract.parameter_order = vec![BoundaryParameterKind::Scalar; 2];
    m2_contract.result = TerminalMachineResult::Scalar(value_decl(12));
    let machine2 = TerminalMachine {
        call_formations: Default::default(),
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        id: m2_id,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: b1,
        blocks: vec![Block {
            id: b1,
            parameters: Vec::new().into(),
            erased_scalar_formals: Default::default(),
            erased_proof_formals: Default::default(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(10).unwrap(),
                OperationResult::Scalar(value_decl(12)),
                OperationKind::ExactIntegerSubtract {
                    left: v10,
                    right: v11,
                    obligation: obl20,
                },
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(2).unwrap(),
                value: v12,
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        }]
        .into(),
        contract: m2_contract,
    };

    let mut module = TerminalModule::for_entry(m1_id);
    module.machines = vec![machine1, machine2];
    module
}

fn build_two_machine_artifact(attach_section6_cert: bool) -> CanonicalTerminalArtifact {
    let module = two_machine_module();
    let optimization = build_identity_optimization_execution_record(&module)
        .expect("identity optimization execution record");
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None)
        .expect("canonical fixture artifact must encode");

    if !attach_section6_cert {
        return artifact;
    }

    let [m1_id, m2_id] = [1, 2].map(|id| MachineId::new(id).unwrap());
    let [obl1, obl20] = [1, 20].map(|id| ObligationId::new(id).unwrap());
    let seal1 = ObligationEvidenceSeal::seal(
        m1_id,
        obl1,
        &Proposition::Truth,
        &[],
        &[],
        &truth_envelope(1),
    )
    .expect("seal 1");
    let seal2 = ObligationEvidenceSeal::seal(
        m2_id,
        obl20,
        &Proposition::Truth,
        &[],
        &[],
        &truth_envelope(2),
    )
    .expect("seal 2");

    let ledger = ProofLedger::new(
        ProofIndex {
            compiler_binary_identity: [0x11; 32],
            declarations_digest: [0x22; 32],
            source_digest: [0u8; 32],
            machines: vec![
                MachineKey {
                    abi_hash: [0x33; 32],
                    content_sha256: [0x44; 32],
                    identity_hash: [0u8; 32],
                },
                MachineKey {
                    abi_hash: [0x55; 32],
                    content_sha256: [0x66; 32],
                    identity_hash: [0u8; 32],
                },
            ],
            abi_rev: vec![Vec::new(), Vec::new()],
            body_rev: vec![Vec::new(), Vec::new()],
        },
        vec![vec![seal1], vec![seal2]],
    );
    let with_ledger = artifact.with_proof_ledger(ledger);
    let psi_bytes = with_ledger.to_bytes();
    let decoded = CanonicalTerminalArtifact::from_bytes(&psi_bytes)
        .expect("Section 6 PSIALN artifact must round-trip canonically");
    assert!(
        decoded.proof_ledger().is_some(),
        "decoded Section 6 artifact must carry ProofLedger"
    );
    decoded
}

struct X86Fixture {
    artifact: CanonicalTerminalArtifact,
    text: Vec<u8>,
    witness: Vec<u8>,
    fn1_add_offset: usize,
    fn1_trap_offset: usize,
    fn1_epilogue_add_rsp_offset: usize,
    fn1_epilogue_pop_rbx_offset: usize,
    fn1_prologue_sub_rsp_offset: usize,
    fn2_section_offset: usize,
}

fn build_valid_x86_fixture(attach_section6_cert: bool) -> X86Fixture {
    let artifact = build_two_machine_artifact(attach_section6_cert);
    let identity = artifact.view().identity();

    // Function 1 (SysV AMD64):
    //   [0..1]   53                push rbx                  (prologue: sp -8, saves rbx)
    //   [1..5]   48 83 ec 20       sub rsp, 32               (prologue: sp -32, total -40)
    //   [5..8]   48 89 fb          mov rbx, rdi              (op 1 part 1: reads rdi)
    //   [8..11]  48 01 f3          add rbx, rsi              (op 1 part 2: reads rbx+rsi, writes rbx -> v3)
    //   [11..14] 48 89 d8          mov rax, rbx              (op 2 part 1: reads rbx, writes rax)
    //   [14..17] 48 01 f0          add rax, rsi              (op 2 part 2: reads rax+rsi, writes rax -> v4)
    //   [17..19] 71 02             jno +2                    (op 2 part 3: branch over trap)
    //   [19..21] 0f 0b             ud2                       (op 2 trap at offset 19!)
    //   [21..25] 48 83 c4 20       add rsp, 32               (epilogue: sp +32)
    //   [25..26] 5b                pop rbx                   (epilogue: sp +8, restores rbx)
    //   [26..27] c3                ret                       (return)
    let fn1_bytes: Vec<u8> = vec![
        0x53, 0x48, 0x83, 0xec, 0x20, // prologue (5 bytes)
        0x48, 0x89, 0xfb, 0x48, 0x01, 0xf3, // op 1 (6 bytes, offsets 5..11)
        0x48, 0x89, 0xd8, 0x48, 0x01, 0xf0, 0x71, 0x02, 0x0f,
        0x0b, // op 2 (10 bytes, offsets 11..21)
        0x48, 0x83, 0xc4, 0x20, 0x5b, // epilogue (5 bytes, offsets 21..26)
        0xc3, // ret (1 byte, offset 26..27)
    ];

    // 5-byte canonical NOP padding to align Function 2 to offset 32:
    let pad_bytes: Vec<u8> = vec![0x0f, 0x1f, 0x44, 0x00, 0x00];

    // Function 2 (SysV AMD64, frameless leaf):
    //   [0..3]  48 89 f8           mov rax, rdi              (op 10 part 1)
    //   [3..6]  48 29 f0           sub rax, rsi              (op 10 part 2 -> v12)
    //   [6..7]  c3                 ret
    let fn2_bytes: Vec<u8> = vec![0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3];

    let mut text = Vec::new();
    text.extend_from_slice(&fn1_bytes);
    text.extend_from_slice(&pad_bytes);
    let fn2_section_offset = text.len();
    assert_eq!(fn2_section_offset, 32);
    text.extend_from_slice(&fn2_bytes);

    let obl_kind = if attach_section6_cert {
        ObligationKind::PsiSection6Certificate
    } else {
        ObligationKind::CheckedPsiStaticDischarge
    };
    let cert_idx = if attach_section6_cert { 0 } else { u32::MAX };

    let mut builder = WitnessBuilder::new(
        WitnessArchitecture::X86_64,
        WitnessAbi::SystemVAmd64,
        identity.vocabulary_marker.get(),
        *identity.program_fingerprint.as_bytes(),
    )
    .unwrap();

    builder
        .push_function(
            FunctionWitnessDescriptor {
                machine_id: 1,
                section_offset: 0,
                code_byte_count: fn1_bytes.len() as u32,
                prologue_len: 5,
                epilogue_count: 1,
                committed_frame_bytes: 40,
                red_zone_bytes: 0,
                stack_probe_touches: 0,
                callee_saved_gpr_mask: 1 << 3, // rbx
                callee_saved_vec_mask: 0,
                function_flags: 0,
            },
            &[
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 0,
                    code_len: 5,
                    flags: OP_SPAN_FLAG_PROLOGUE,
                },
                OpSpan {
                    psi_op_id: 1,
                    code_offset: 5,
                    code_len: 6,
                    flags: OP_SPAN_FLAG_BODY_OP,
                },
                OpSpan {
                    psi_op_id: 2,
                    code_offset: 11,
                    code_len: 10,
                    flags: OP_SPAN_FLAG_BODY_OP | OP_SPAN_FLAG_TRAP,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 21,
                    code_len: 5,
                    flags: OP_SPAN_FLAG_EPILOGUE,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 26,
                    code_len: 1,
                    flags: OP_SPAN_FLAG_RETURN,
                },
            ],
            &[
                HomeEntry {
                    psi_value_id: 1,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 7, // rdi
                    live_start: 5,
                    live_end: 11,
                },
                HomeEntry {
                    psi_value_id: 2,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 6, // rsi
                    live_start: 5,
                    live_end: 21,
                },
                HomeEntry {
                    psi_value_id: 3,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 3, // rbx
                    live_start: 5,
                    live_end: 21,
                },
                HomeEntry {
                    psi_value_id: 4,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0, // rax
                    live_start: 11,
                    live_end: 27,
                },
            ],
            &[
                ObligationEntry {
                    obligation_id: 1,
                    kind: obl_kind,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: cert_idx,
                    psi_op_id: 1,
                },
                ObligationEntry {
                    obligation_id: 0,
                    kind: ObligationKind::HardwareTrap,
                    flags: OBLIGATION_FLAG_DOMINATING_BRANCH,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 19,
                    psi_op_id: 2,
                },
            ],
        )
        .unwrap();

    builder
        .push_function(
            FunctionWitnessDescriptor {
                machine_id: 2,
                section_offset: fn2_section_offset as u32,
                code_byte_count: fn2_bytes.len() as u32,
                prologue_len: 0,
                epilogue_count: 0,
                committed_frame_bytes: 0,
                red_zone_bytes: 0,
                stack_probe_touches: 0,
                callee_saved_gpr_mask: 0,
                callee_saved_vec_mask: 0,
                function_flags: 0,
            },
            &[
                OpSpan {
                    psi_op_id: 10,
                    code_offset: 0,
                    code_len: 6,
                    flags: OP_SPAN_FLAG_BODY_OP,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 6,
                    code_len: 1,
                    flags: OP_SPAN_FLAG_RETURN,
                },
            ],
            &[
                HomeEntry {
                    psi_value_id: 10,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 7, // rdi
                    live_start: 0,
                    live_end: 6,
                },
                HomeEntry {
                    psi_value_id: 11,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 6, // rsi
                    live_start: 0,
                    live_end: 6,
                },
                HomeEntry {
                    psi_value_id: 12,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0, // rax
                    live_start: 0,
                    live_end: 7,
                },
            ],
            &[ObligationEntry {
                obligation_id: 20,
                kind: obl_kind,
                flags: 0,
                owner_machine_id: 0,
                cert_or_trap_offset: cert_idx,
                psi_op_id: 10,
            }],
        )
        .unwrap();

    let witness = builder.finish(&text).unwrap();
    X86Fixture {
        artifact,
        text,
        witness,
        fn1_add_offset: 8,
        fn1_trap_offset: 19,
        fn1_epilogue_add_rsp_offset: 21,
        fn1_epilogue_pop_rbx_offset: 25,
        fn1_prologue_sub_rsp_offset: 1,
        fn2_section_offset,
    }
}

#[test]
fn baseline_valid_x86_64_with_section6_certificates_and_traps_passes() {
    let fixture = build_valid_x86_fixture(true);
    let report = verify_native_body(&fixture.artifact, &fixture.text, &fixture.witness)
        .expect("untampered fixture must pass native PCC verification");
    assert_eq!(report.verified_functions, 2);
    assert_eq!(report.verified_certificates, 2);
    assert_eq!(report.verified_traps, 1);
    assert_eq!(report.verified_homes, 7);
}

#[test]
fn saved_psi_requires_section_six_even_for_static_discharge_and_traps() {
    let fixture = build_valid_x86_fixture(false);
    let certified = build_two_machine_artifact(true).to_bytes();
    let minimal = fixture.artifact.to_bytes();
    assert!(certified.starts_with(&minimal));
    let verify =
        |bytes: &[u8]| verify_native_body_from_psi_bytes(bytes, &fixture.text, &fixture.witness);
    let report = verify(&certified).unwrap();
    assert_eq!(report.verified_certificates, 0);
    assert_eq!(report.verified_traps, 1);
    assert_eq!(verify(&minimal), Err(NativePccError::MissingProofLedger));
    let decoded = CanonicalTerminalArtifact::from_bytes(&minimal).unwrap();
    assert_eq!(
        verify_native_body(&decoded, &fixture.text, &fixture.witness),
        Err(NativePccError::MissingProofLedger),
    );
}

#[test]
fn win64_private_tail_jump_requires_the_call_operation_for_argument_homes() {
    use native_pcc_verifier::{PsiVerificationIndex, verify_native_body_with_index};
    use native_pcc_witness::OP_SPAN_FLAG_TAIL_CALL;

    let mut module = two_machine_module();
    let callee = module.machines[1].id;
    let caller = &mut module.machines[0];
    let arguments = caller
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect();
    caller.blocks[0].operations[1].kind = OperationKind::Call {
        callee,
        arguments,
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        requirement_obligations: vec![].into(),
        crash_continuations: vec![].into(),
    };
    let optimization = build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    let identity = artifact.view().identity();
    let index = PsiVerificationIndex::from_admitted_program(
        &artifact,
        artifact
            .semantic_module()
            .machines
            .iter()
            .map(|machine| machine.id),
    )
    .unwrap();
    // jmp callee (unchanged RDI, RSI) then the callee's subtraction and return.
    let text = [0xe9, 0, 0, 0, 0, 0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3];
    let descriptor = FunctionWitnessDescriptor {
        machine_id: 1,
        section_offset: 0,
        code_byte_count: 5,
        prologue_len: 0,
        epilogue_count: 0,
        committed_frame_bytes: 0,
        red_zone_bytes: 0,
        stack_probe_touches: 0,
        callee_saved_gpr_mask: 0,
        callee_saved_vec_mask: 0,
        function_flags: 0,
    };
    let homes = [(1, 7), (2, 6)].map(|(psi_value_id, reg_or_slot)| HomeEntry {
        psi_value_id,
        home_kind: HomeKind::Gpr,
        home_flags: HOME_FLAG_ENTRY_PARAM,
        reg_or_slot,
        live_start: 0,
        live_end: 5,
    });
    let verify = |psi_op_id| {
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::MicrosoftX64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        let span = |psi_op_id, code_offset, code_len, flags| OpSpan {
            psi_op_id,
            code_offset,
            code_len,
            flags,
        };
        builder
            .push_function(
                descriptor,
                &[span(
                    psi_op_id,
                    0,
                    5,
                    OP_SPAN_FLAG_BODY_OP | OP_SPAN_FLAG_TAIL_CALL,
                )],
                &homes,
                &[],
            )
            .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 5,
                    code_byte_count: 7,
                    ..descriptor
                },
                &[
                    span(10, 0, 6, OP_SPAN_FLAG_BODY_OP),
                    span(0, 6, 1, OP_SPAN_FLAG_RETURN),
                ],
                &[],
                &[],
            )
            .unwrap();
        verify_native_body_with_index(&index, &text, &builder.finish(&text).unwrap())
    };
    assert_eq!(verify(2).unwrap().verified_homes, 2);
    assert!(matches!(
        verify(1),
        Err(NativePccError::HomeAgreementViolation {
            machine_id: 1,
            psi_op_id: 1,
            offset: 0,
            ..
        })
    ));
}

#[test]
fn win64_vzeroupper_preserves_callee_saved_xmm_while_vzeroall_fails_closed() {
    let fixture = build_valid_x86_fixture(true);
    let psi_index =
        native_pcc_verifier::PsiVerificationIndex::from_artifact(&fixture.artifact).unwrap();
    let identity = psi_index.identity();

    let run = |vex_bytes: [u8; 3]| {
        // vzeroupper / vzeroall (3B), mov eax, 0 (5B), ret (1B) => 9B
        let mut text = Vec::new();
        text.extend_from_slice(&vex_bytes);
        text.extend_from_slice(&[0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3]);

        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::MicrosoftX64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        let descriptor = FunctionWitnessDescriptor {
            machine_id: 1,
            section_offset: 0,
            code_byte_count: text.len() as u32,
            prologue_len: 0,
            committed_frame_bytes: 0,
            red_zone_bytes: 0,
            stack_probe_touches: 0,
            epilogue_count: 0,
            function_flags: 0,
            callee_saved_gpr_mask: 0,
            callee_saved_vec_mask: 0,
        };
        builder
            .push_function(
                descriptor,
                &[
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 0,
                        code_len: 8,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 8,
                        code_len: 1,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[],
                &[],
            )
            .unwrap();
        let witness = builder.finish(&text).unwrap();
        native_pcc_verifier::verify_native_body_with_index(&psi_index, &text, &witness)
    };

    assert!(
        run([0xc5, 0xf8, 0x77]).is_ok(),
        "vzeroupper preserves XMM6..15"
    );
    assert!(matches!(
        run([0xc5, 0xfc, 0x77]),
        Err(NativePccError::CalleeSavedRegisterClobbered {
            machine_id: 1,
            offset: 0,
            register: 6,
            is_vector: true,
        })
    ));
}

#[test]
fn red_team_register_operand_flip_rejected_even_after_outer_rehash() {
    let fixture = build_valid_x86_fixture(true);

    // 1a. Flip destination register in `mov rbx, rdi; add rbx, rsi` -> write `rcx` instead of `rbx`!
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        // Change `48 89 fb` (mov rbx, rdi) -> `48 89 f9` (mov rcx, rdi) and
        // `48 01 f3` (add rbx, rsi) -> `48 01 f1` (add rcx, rsi) so rbx (v3's home) is never written!
        text[5..8].copy_from_slice(&[0x48, 0x89, 0xf9]);
        text[fixture.fn1_add_offset..fixture.fn1_add_offset + 3]
            .copy_from_slice(&[0x48, 0x01, 0xf1]);
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::HomeAgreementViolation { .. }),
            "expected HomeAgreementViolation on destination reg flip, got {err:?}"
        );
    }

    // 1b. Flip source register in `add rax, rsi` (`48 01 f0`) -> `add rax, rdx` (`48 01 d0`),
    // dropping the read of `v2`'s HomeMap register (`rsi`).
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[14..17].copy_from_slice(&[0x48, 0x01, 0xd0]);
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::HomeAgreementViolation { .. }),
            "expected HomeAgreementViolation on source reg flip, got {err:?}"
        );
    }

    // 1c. Flip register operand in fn2 to clobber unsaved callee-saved `rbp` (`48 89 fd`: mov rbp, rdi).
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn2_section_offset..fixture.fn2_section_offset + 3]
            .copy_from_slice(&[0x48, 0x89, 0xfd]);
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered { register: 5, .. }
            ),
            "expected CalleeSavedRegisterClobbered(rbp), got {err:?}"
        );
    }
}

#[test]
fn red_team_trap_deleted_or_shifted_by_1_byte_rejected_even_after_rehash() {
    let fixture = build_valid_x86_fixture(true);

    // 2a. Delete `ud2` (overwrite with `90 90` NOPs) and recompute outer hashes.
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn1_trap_offset] = 0x90;
        text[fixture.fn1_trap_offset + 1] = 0x90;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationTrapMissingOrMisaligned { .. }
            ),
            "expected ObligationTrapMissingOrMisaligned when ud2 deleted, got {err:?}"
        );
    }

    // 2b. Shift trap offset in PSINWIT\0 ObligationMap by +1 byte and recompute outer hashes.
    {
        let mut witness = fixture.witness.clone();
        let view = native_pcc_witness::WitnessView::parse(&witness).unwrap();
        // Function 1 obligation #1 is the HardwareTrap; its cert_or_trap_offset is at row offset +12.
        let trap_row_offset =
            view.obligations_table_offset() + native_pcc_witness::OBLIGATION_ENTRY_BYTES;
        let offset_field = trap_row_offset + 12;
        assert_eq!(
            u32::from_le_bytes(witness[offset_field..offset_field + 4].try_into().unwrap()),
            19
        );
        witness[offset_field..offset_field + 4].copy_from_slice(&20u32.to_le_bytes());
        recompute_witness_outer_hashes(&mut witness, &fixture.text).unwrap();
        let err = verify_native_body(&fixture.artifact, &fixture.text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationTrapMissingOrMisaligned { .. }
            ),
            "expected ObligationTrapMissingOrMisaligned on +1 byte shift, got {err:?}"
        );
    }

    // 2c. Delete BOTH the `ud2` instruction (replace with `90 90`) AND omit the HardwareTrap
    // row from ObligationMap completely, then recompute outer hashes -> STILL REJECTED because
    // `.psi` independently declares op 2 as TrappingInteger!
    {
        let mut fn1_only_text = fixture.text[..27].to_vec();
        fn1_only_text[fixture.fn1_trap_offset] = 0x90;
        fn1_only_text[fixture.fn1_trap_offset + 1] = 0x90;
        let identity = fixture.artifact.view().identity();
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 1,
                    section_offset: 0,
                    code_byte_count: 27,
                    prologue_len: 5,
                    epilogue_count: 1,
                    committed_frame_bytes: 40,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 1 << 3,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 0,
                        code_len: 5,
                        flags: OP_SPAN_FLAG_PROLOGUE,
                    },
                    OpSpan {
                        psi_op_id: 1,
                        code_offset: 5,
                        code_len: 6,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 2,
                        code_offset: 11,
                        code_len: 10,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 21,
                        code_len: 5,
                        flags: OP_SPAN_FLAG_EPILOGUE,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 26,
                        code_len: 1,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[
                    HomeEntry {
                        psi_value_id: 1,
                        home_kind: HomeKind::Gpr,
                        home_flags: HOME_FLAG_ENTRY_PARAM,
                        reg_or_slot: 7,
                        live_start: 5,
                        live_end: 11,
                    },
                    HomeEntry {
                        psi_value_id: 2,
                        home_kind: HomeKind::Gpr,
                        home_flags: HOME_FLAG_ENTRY_PARAM,
                        reg_or_slot: 6,
                        live_start: 5,
                        live_end: 21,
                    },
                    HomeEntry {
                        psi_value_id: 3,
                        home_kind: HomeKind::Gpr,
                        home_flags: HOME_FLAG_OP_RESULT,
                        reg_or_slot: 3,
                        live_start: 5,
                        live_end: 21,
                    },
                    HomeEntry {
                        psi_value_id: 4,
                        home_kind: HomeKind::Gpr,
                        home_flags: HOME_FLAG_OP_RESULT,
                        reg_or_slot: 0,
                        live_start: 11,
                        live_end: 27,
                    },
                ],
                &[ObligationEntry {
                    obligation_id: 1,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 1,
                }],
            )
            .unwrap();
        let witness = builder.finish(&fn1_only_text).unwrap();
        let err = verify_native_body(&fixture.artifact, &fn1_only_text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::UnbackedPsiObligation { psi_op_id: 2, .. }
            ),
            "expected UnbackedPsiObligation when trapping op omits trap entry, got {err:?}"
        );
    }
}

#[test]
fn red_team_swap_psnwit_rows_between_two_functions_rejected_even_after_rehash() {
    let fixture = build_valid_x86_fixture(true);
    let view = native_pcc_witness::WitnessView::parse(&fixture.witness).unwrap();

    // 3a. Swap an OpSpan row between Function 1 (op 1) and Function 2 (op 10).
    {
        let mut witness = fixture.witness.clone();
        let op_base = view.op_spans_table_offset();
        let row_bytes = native_pcc_witness::OP_SPAN_BYTES;
        let fn1_op1 = op_base + row_bytes; // span index 1
        let fn2_op10 = op_base + 5 * row_bytes; // span index 5 (fn2's first span)
        let copy_a = witness[fn1_op1..fn1_op1 + row_bytes].to_vec();
        let copy_b = witness[fn2_op10..fn2_op10 + row_bytes].to_vec();
        witness[fn1_op1..fn1_op1 + row_bytes].copy_from_slice(&copy_b);
        witness[fn2_op10..fn2_op10 + row_bytes].copy_from_slice(&copy_a);
        recompute_witness_outer_hashes(&mut witness, &fixture.text).unwrap();
        let err = verify_native_body(&fixture.artifact, &fixture.text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::UncoveredOrOverlappingSpan { .. }
                    | NativePccError::UnknownPsiOperation { .. }
            ),
            "expected rejection on swapped OpSpan rows, got {err:?}"
        );
    }

    // 3b. Swap a HomeEntry row between Function 1 (value 1) and Function 2 (value 10).
    {
        let mut witness = fixture.witness.clone();
        let home_base = view.homes_table_offset();
        let row_bytes = native_pcc_witness::HOME_ENTRY_BYTES;
        let fn1_home0 = home_base;
        let fn2_home0 = home_base + 4 * row_bytes;
        let copy_a = witness[fn1_home0..fn1_home0 + row_bytes].to_vec();
        let copy_b = witness[fn2_home0..fn2_home0 + row_bytes].to_vec();
        witness[fn1_home0..fn1_home0 + row_bytes].copy_from_slice(&copy_b);
        witness[fn2_home0..fn2_home0 + row_bytes].copy_from_slice(&copy_a);
        recompute_witness_outer_hashes(&mut witness, &fixture.text).unwrap();
        let err = verify_native_body(&fixture.artifact, &fixture.text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::UnknownPsiValue { .. }),
            "expected UnknownPsiValue on swapped HomeEntry rows, got {err:?}"
        );
    }

    // 3c. Swap an ObligationEntry row between Function 1 (obl 1) and Function 2 (obl 20).
    {
        let mut witness = fixture.witness.clone();
        let obl_base = view.obligations_table_offset();
        let row_bytes = native_pcc_witness::OBLIGATION_ENTRY_BYTES;
        let fn1_obl0 = obl_base;
        let fn2_obl0 = obl_base + 2 * row_bytes;
        let copy_a = witness[fn1_obl0..fn1_obl0 + row_bytes].to_vec();
        let copy_b = witness[fn2_obl0..fn2_obl0 + row_bytes].to_vec();
        witness[fn1_obl0..fn1_obl0 + row_bytes].copy_from_slice(&copy_b);
        witness[fn2_obl0..fn2_obl0 + row_bytes].copy_from_slice(&copy_a);
        recompute_witness_outer_hashes(&mut witness, &fixture.text).unwrap();
        let err = verify_native_body(&fixture.artifact, &fixture.text, &witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationCertificateMissingOrInvalid { .. }
                    | NativePccError::ObligationUnknownInPsi { .. }
                    | NativePccError::UnbackedPsiObligation { .. }
            ),
            "expected rejection on swapped ObligationEntry rows, got {err:?}"
        );
    }
}

#[test]
fn red_team_corrupted_callee_saved_restore_and_stack_adjust_rejected_after_rehash() {
    let fixture = build_valid_x86_fixture(true);

    // 4a. Corrupt epilogue `pop rbx` (`5b`) -> `pop rbp` (`5d`) and recompute outer hashes.
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn1_epilogue_pop_rbx_offset] = 0x5d;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::CalleeSavedRestoreMismatch { .. }),
            "expected CalleeSavedRestoreMismatch on corrupted pop, got {err:?}"
        );
    }

    // 4b. Corrupt epilogue `add rsp, 32` (`48 83 c4 20`) -> `add rsp, 24` (`48 83 c4 18`) and rehash.
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn1_epilogue_add_rsp_offset + 3] = 0x18;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::StackPointerUnbalanced { .. }),
            "expected StackPointerUnbalanced on corrupted epilogue add rsp, got {err:?}"
        );
    }

    // 4c. Corrupt prologue `sub rsp, 32` (`48 83 ec 20`) -> `sub rsp, 16` (`48 83 ec 10`) and rehash.
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn1_prologue_sub_rsp_offset + 3] = 0x10;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::StackPointerUnbalanced { .. }),
            "expected StackPointerUnbalanced on corrupted prologue sub rsp, got {err:?}"
        );
    }
}

#[test]
fn software_interrupt_requires_its_vector_once_across_split_spans() {
    let mut module = two_machine_module();
    let mut identities = module.identities.into_builder();
    let service = semantic_vocabulary::ServiceId::new(1).unwrap();
    module
        .interfaces
        .services
        .push(terminal_psi::ServiceDeclaration {
            id: service,
            identity: identities.intern("omega::assembly::InterruptControl"),
            parents: vec![],
        });
    module.identities = identities.build();
    module.machines[0].published_service_ceiling.push(service);
    let block = &mut module.machines[0].blocks[0];
    block.operations[1].result = OperationResult::Unit;
    if let Terminator::Return { value, .. } = &mut block.terminator {
        *value = ValueId::new(3).unwrap();
    }
    module.machines[0].blocks[0].operations[1].kind = OperationKind::RegisterAccess {
        service: Some(service),
        event: terminal_psi::RegisterAccessEvent::SoftwareInterrupt { vector: 48 },
    };
    let optimization = build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    let identity = artifact.view().identity();
    let verify = |bytes: [u8; 4]| {
        let mut text = vec![0x90];
        text.extend(bytes);
        text.extend([0xc3, 0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3]);
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        let descriptor = FunctionWitnessDescriptor {
            machine_id: 1,
            section_offset: 0,
            code_byte_count: 6,
            prologue_len: 0,
            epilogue_count: 0,
            committed_frame_bytes: 0,
            red_zone_bytes: 0,
            stack_probe_touches: 0,
            callee_saved_gpr_mask: 0,
            callee_saved_vec_mask: 0,
            function_flags: 0,
        };
        let span = |psi_op_id, code_offset, code_len, flags| OpSpan {
            psi_op_id,
            code_offset,
            code_len,
            flags,
        };
        builder
            .push_function(
                descriptor,
                &[
                    span(2, 0, 1, OP_SPAN_FLAG_BODY_OP),
                    span(2, 1, 2, OP_SPAN_FLAG_BODY_OP),
                    span(2, 3, 2, OP_SPAN_FLAG_BODY_OP),
                    span(0, 5, 1, OP_SPAN_FLAG_RETURN),
                ],
                &[],
                &[],
            )
            .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 6,
                    code_byte_count: 7,
                    ..descriptor
                },
                &[
                    span(10, 0, 6, OP_SPAN_FLAG_BODY_OP),
                    span(0, 6, 1, OP_SPAN_FLAG_RETURN),
                ],
                &[],
                &[],
            )
            .unwrap();
        verify_native_body(&artifact, &text, &builder.finish(&text).unwrap())
    };
    verify([0xcd, 48, 0x90, 0x90]).unwrap();
    for bad in [[0xcd, 49, 0x90, 0x90], [0x90; 4], [0xcd, 48, 0xcd, 48]] {
        assert!(matches!(
            verify(bad),
            Err(NativePccError::SoftwareInterruptMismatch { .. })
        ));
    }
}

#[test]
fn reject_unrequested_software_interrupt_and_far_return_after_rehash() {
    let fixture = build_valid_x86_fixture(true);
    for vector in 0..=u8::MAX {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[5..8].copy_from_slice(&[0xcd, vector, 0x90]);
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        assert!(
            matches!(verify_native_body(&fixture.artifact, &text, &witness),
            Err(NativePccError::SoftwareInterruptMismatch { expected: None, actual: Some(actual), .. }) if actual == vector)
        );
    }
    let mut text = fixture.text.clone();
    let mut witness = fixture.witness.clone();
    text[5..8].copy_from_slice(&[0x48, 0xcb, 0x90]);
    recompute_witness_outer_hashes(&mut witness, &text).unwrap();
    assert!(matches!(
        verify_native_body(&fixture.artifact, &text, &witness),
        Err(NativePccError::X86DecodeFailed { offset: 5, .. })
    ));
}

#[test]
fn red_team_outer_rehash_still_rejects_stray_padding_unknown_opcode_mid_branch_and_bad_cert() {
    let fixture = build_valid_x86_fixture(true);

    // 5a. Stray non-NOP byte in inter-function padding (replace NOP padding byte with `ud2` or `ret`).
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[27..32].copy_from_slice(&[0xc3, 0x90, 0x90, 0x90, 0x90]);
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::NonNopInterFunctionPadding { .. }),
            "expected NonNopInterFunctionPadding, got {err:?}"
        );
    }

    // 5b. Unknown/invalid x86_64 opcode (`0x06`, invalid in 64-bit mode) inside function body.
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[fixture.fn2_section_offset] = 0x06;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::X86DecodeFailed { .. }),
            "expected X86DecodeFailed on invalid opcode 0x06, got {err:?}"
        );
    }

    // 5c. Retarget conditional branch `jno +2` (`71 02`) to `jno +1` (`71 01`, mid-instruction inside `ud2`)!
    {
        let mut text = fixture.text.clone();
        let mut witness = fixture.witness.clone();
        text[18] = 0x01;
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::InvalidBranchTarget { .. }),
            "expected InvalidBranchTarget on mid-instruction jump, got {err:?}"
        );
    }

    // 5d. Claim `PsiSection6Certificate` on an artifact WITHOUT Section 6 certificates.
    {
        let uncertified_artifact = build_two_machine_artifact(false);
        let err =
            verify_native_body(&uncertified_artifact, &fixture.text, &fixture.witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationCertificateMissingOrInvalid { .. }
            ),
            "expected ObligationCertificateMissingOrInvalid without Section 6 ledger, got {err:?}"
        );
    }

    // 5e. Tampered `PSIOEVD\0` seal fingerprint inside artifact fails closed even with valid witness.
    {
        let base_artifact = build_two_machine_artifact(false);
        let m1_id = MachineId::new(1).unwrap();
        let obl1 = ObligationId::new(1).unwrap();
        let mut bad_seal = ObligationEvidenceSeal::seal(
            m1_id,
            obl1,
            &Proposition::Truth,
            &[],
            &[],
            &truth_envelope(9),
        )
        .unwrap();
        bad_seal.fingerprint[0] ^= 0xff;
        let bad_ledger = ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: [0x11; 32],
                declarations_digest: [0x22; 32],
                source_digest: [0u8; 32],
                machines: vec![
                    MachineKey {
                        abi_hash: [0x33; 32],
                        content_sha256: [0x44; 32],
                        identity_hash: [0u8; 32],
                    },
                    MachineKey {
                        abi_hash: [0x55; 32],
                        content_sha256: [0x66; 32],
                        identity_hash: [0u8; 32],
                    },
                ],
                abi_rev: vec![Vec::new(), Vec::new()],
                body_rev: vec![Vec::new(), Vec::new()],
            },
            vec![vec![bad_seal], Vec::new()],
        );
        let tampered_artifact = base_artifact.with_proof_ledger(bad_ledger);
        let err =
            verify_native_body(&tampered_artifact, &fixture.text, &fixture.witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationCertificateMissingOrInvalid { .. }
            ),
            "expected ObligationCertificateMissingOrInvalid on tampered seal, got {err:?}"
        );
    }

    // 5f. Standalone wire entry point `verify_native_body_from_psi_bytes` passes on clean bytes
    // and rejects a 1-bit flip inside the `.psi` envelope (even inside Section 6 `PSIALN\0\0`).
    {
        let clean_psi_bytes = fixture.artifact.to_bytes();
        let report =
            verify_native_body_from_psi_bytes(&clean_psi_bytes, &fixture.text, &fixture.witness)
                .expect("clean .psi wire bytes must verify");
        assert_eq!(report.verified_functions, 2);

        let mut corrupted_psi_bytes = clean_psi_bytes;
        let last_index = corrupted_psi_bytes.len() - 1;
        corrupted_psi_bytes[last_index] ^= 0x01;
        let err = verify_native_body_from_psi_bytes(
            &corrupted_psi_bytes,
            &fixture.text,
            &fixture.witness,
        )
        .unwrap_err();
        assert!(
            matches!(err, NativePccError::ArtifactDecode),
            "expected ArtifactDecode on tampered .psi Section 6 commitment, got {err:?}"
        );
    }

    // 5g. Stray non-NOP instruction appended after the last function (even after outer rehash)
    // must be rejected so unmapped executable bytes can never hide at the end of `.text`.
    {
        let mut text = fixture.text.clone();
        text.push(0xc3); // stray `ret` after function 2
        let mut witness = fixture.witness.clone();
        recompute_witness_outer_hashes(&mut witness, &text).unwrap();
        let err = verify_native_body(&fixture.artifact, &text, &witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::NonNopInterFunctionPadding { .. }),
            "expected NonNopInterFunctionPadding on trailing stray byte, got {err:?}"
        );
    }
}

#[test]
fn red_team_aarch64_frame_trap_and_callee_saved_tampering_rejected() {
    let artifact = build_two_machine_artifact(true);
    let identity = artifact.view().identity();

    // AArch64 valid function 1:
    //   [0..4]   d100_83ff  sub sp, sp, #32          (prologue)
    //   [4..8]   a900_53f3  stp x19, x20, [sp, #0]   (prologue saves x19, x20)
    //   [8..12]  8b01_0013  add x19, x0, x1          (op 1)
    //   [12..16] ab01_0260  adds x0, x19, x1         (op 2)
    //   [16..20] 5400_0047  b.vc +8                  (op 2 branch over brk)
    //   [20..24] d420_0000  brk #0                   (op 2 trap at offset 20)
    //   [24..28] a940_53f3  ldp x19, x20, [sp, #0]   (epilogue restores x19, x20)
    //   [28..32] 9100_83ff  add sp, sp, #32          (epilogue)
    //   [32..36] d65f_03c0  ret                      (return)
    let words: [u32; 9] = [
        0xd100_83ff,
        0xa900_53f3,
        0x8b01_0013,
        0xab01_0260,
        0x5400_0047,
        0xd420_0000,
        0xa940_53f3,
        0x9100_83ff,
        0xd65f_03c0,
    ];
    let mut text = Vec::with_capacity(words.len() * 4);
    for word in words {
        text.extend_from_slice(&word.to_le_bytes());
    }

    let mut builder = WitnessBuilder::new(
        WitnessArchitecture::Aarch64,
        WitnessAbi::Aapcs64,
        identity.vocabulary_marker.get(),
        *identity.program_fingerprint.as_bytes(),
    )
    .unwrap();
    builder
        .push_function(
            FunctionWitnessDescriptor {
                machine_id: 1,
                section_offset: 0,
                code_byte_count: text.len() as u32,
                prologue_len: 8,
                epilogue_count: 1,
                committed_frame_bytes: 32,
                red_zone_bytes: 0,
                stack_probe_touches: 0,
                callee_saved_gpr_mask: (1 << 19) | (1 << 20),
                callee_saved_vec_mask: 0,
                function_flags: 0,
            },
            &[
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 0,
                    code_len: 8,
                    flags: OP_SPAN_FLAG_PROLOGUE,
                },
                OpSpan {
                    psi_op_id: 1,
                    code_offset: 8,
                    code_len: 4,
                    flags: OP_SPAN_FLAG_BODY_OP,
                },
                OpSpan {
                    psi_op_id: 2,
                    code_offset: 12,
                    code_len: 12,
                    flags: OP_SPAN_FLAG_BODY_OP | OP_SPAN_FLAG_TRAP,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 24,
                    code_len: 8,
                    flags: OP_SPAN_FLAG_EPILOGUE,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 32,
                    code_len: 4,
                    flags: OP_SPAN_FLAG_RETURN,
                },
            ],
            &[
                HomeEntry {
                    psi_value_id: 1,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 0,
                    live_start: 8,
                    live_end: 12,
                },
                HomeEntry {
                    psi_value_id: 2,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_ENTRY_PARAM,
                    reg_or_slot: 1,
                    live_start: 8,
                    live_end: 24,
                },
                HomeEntry {
                    psi_value_id: 3,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 19,
                    live_start: 8,
                    live_end: 24,
                },
                HomeEntry {
                    psi_value_id: 4,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0,
                    live_start: 12,
                    live_end: 36,
                },
            ],
            &[
                ObligationEntry {
                    obligation_id: 1,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 1,
                },
                ObligationEntry {
                    obligation_id: 0,
                    kind: ObligationKind::HardwareTrap,
                    flags: OBLIGATION_FLAG_DOMINATING_BRANCH,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 20,
                    psi_op_id: 2,
                },
            ],
        )
        .unwrap();
    let witness = builder.finish(&text).unwrap();

    // Baseline AArch64 must pass.
    let report = verify_native_body(&artifact, &text, &witness)
        .expect("untampered AArch64 fixture must pass");
    assert_eq!(report.verified_functions, 1);
    assert_eq!(report.verified_traps, 1);
    assert_eq!(report.verified_certificates, 1);

    // Tamper AArch64 trap (`brk #0` -> `nop`) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[20..24].copy_from_slice(&0xd503_201fu32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::ObligationTrapMissingOrMisaligned { .. }
            ),
            "expected AArch64 trap rejection, got {err:?}"
        );
    }

    // Tamper AArch64 epilogue `ldp x19, x20` -> `ldp x19, x21` + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[24..28].copy_from_slice(&0xa940_57f3u32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::CalleeSavedRestoreMismatch { .. }),
            "expected AArch64 CalleeSavedRestoreMismatch, got {err:?}"
        );
    }

    // Tamper AArch64 epilogue `add sp, sp, #32` -> `add sp, sp, #16` + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[28..32].copy_from_slice(&0x9100_43ffu32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(err, NativePccError::StackPointerUnbalanced { .. }),
            "expected AArch64 StackPointerUnbalanced, got {err:?}"
        );
    }
    let _ = OP_SPAN_FLAG_CONTROL;
}

#[test]
fn red_team_balanced_intra_span_sp_transit_enforced_fail_closed() {
    let artifact = build_two_machine_artifact(true);

    // Machine 2 with balanced intra-span `pushfq; pop rax` (`9c 58`) AND `push rax; popfq` (`50 9d`)
    // inside committed-frame OpSpans (`red_zone_bytes == 0`):
    //   0..1: push rbx (53)
    //   1..5: sub rsp, 16 (48 83 ec 10)  => prologue_len = 5, committed_frame = 24
    //   5..7: pushfq; pop rax (9c 58)    => balanced -8 + 8 = 0
    //   7..9: push rax; popfq (50 9d)    => balanced -8 + 8 = 0
    //   9..12: mov rax, rdi (48 89 f8)   => op 10 result v12 in rax
    //   12..17: add rsp, 16; pop rbx (48 83 c4 10 5b)
    //   17..18: ret (c3)
    let text: Vec<u8> = vec![
        0x53, 0x48, 0x83, 0xec, 0x10, // prologue
        0x9c, 0x58, // pushfq; pop rax
        0x50, 0x9d, // push rax; popfq
        0x48, 0x89, 0xf8, // mov rax, rdi
        0x48, 0x83, 0xc4, 0x10, 0x5b, // epilogue
        0xc3, // ret
    ];

    let build_m2_witness = |spans: &[OpSpan], red_zone_bytes: u16, code: &[u8]| -> Vec<u8> {
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            artifact.view().identity().vocabulary_marker.get(),
            *artifact.view().identity().program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: code.len() as u32,
                    prologue_len: 5,
                    epilogue_count: 1,
                    committed_frame_bytes: 24,
                    red_zone_bytes,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 1 << 3,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                spans,
                &[HomeEntry {
                    psi_value_id: 12,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0,
                    live_start: 9,
                    live_end: 18,
                }],
                &[ObligationEntry {
                    obligation_id: 20,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 10,
                }],
            )
            .unwrap();
        builder.finish(code).unwrap()
    };

    let valid_spans = [
        OpSpan {
            psi_op_id: 0,
            code_offset: 0,
            code_len: 5,
            flags: OP_SPAN_FLAG_PROLOGUE,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 5,
            code_len: 2,
            flags: OP_SPAN_FLAG_CONTROL,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 7,
            code_len: 2,
            flags: OP_SPAN_FLAG_CONTROL,
        },
        OpSpan {
            psi_op_id: 10,
            code_offset: 9,
            code_len: 3,
            flags: OP_SPAN_FLAG_BODY_OP,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 12,
            code_len: 5,
            flags: OP_SPAN_FLAG_EPILOGUE,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 17,
            code_len: 1,
            flags: OP_SPAN_FLAG_RETURN,
        },
    ];

    // Baseline: balanced `pushfq; pop rax` and `push rax; popfq` inside committed-frame OpSpans PASS.
    let valid_witness = build_m2_witness(&valid_spans, 0, &text);
    verify_native_body(&artifact, &text, &valid_witness)
        .expect("balanced intra-span pushfq/pop and push/popfq must verify");

    // Attack 1: Replace `pop rax` with `nop` (leaving net SP delta -8) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[6] = 0x90;
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::StackPointerUnbalanced {
                    machine_id: 2,
                    expected_delta: 0,
                    actual_delta: -8,
                    ..
                }
            ),
            "expected StackPointerUnbalanced(-8) for missing pop, got {err:?}"
        );
    }

    // Attack 2: Reverse order to `pop rax; pushfq` (SP rises +8 above frame before push) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[5] = 0x58;
        bad_text[6] = 0x9c;
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::StackPointerUnbalanced {
                    machine_id: 2,
                    expected_delta: 0,
                    actual_delta: 8,
                    ..
                }
            ),
            "expected StackPointerUnbalanced(+8) for pop-before-push, got {err:?}"
        );
    }

    // Attack 3: Split `pushfq` and `pop rax` across two separate OpSpans -> MUST REJECT.
    {
        let split_spans = [
            OpSpan {
                psi_op_id: 0,
                code_offset: 0,
                code_len: 5,
                flags: OP_SPAN_FLAG_PROLOGUE,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 5,
                code_len: 1,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 6,
                code_len: 1,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 7,
                code_len: 2,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            OpSpan {
                psi_op_id: 10,
                code_offset: 9,
                code_len: 3,
                flags: OP_SPAN_FLAG_BODY_OP,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 12,
                code_len: 5,
                flags: OP_SPAN_FLAG_EPILOGUE,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 17,
                code_len: 1,
                flags: OP_SPAN_FLAG_RETURN,
            },
        ];
        let split_witness = build_m2_witness(&split_spans, 0, &text);
        let err = verify_native_body(&artifact, &text, &split_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::StackPointerUnbalanced {
                    machine_id: 2,
                    expected_delta: 0,
                    actual_delta: -8,
                    ..
                }
            ),
            "expected StackPointerUnbalanced(-8) when pushfq/pop split across spans, got {err:?}"
        );
    }

    // Attack 4: Declare non-zero red-zone residence alongside `pushfq; pop` -> MUST REJECT.
    {
        let rz_witness = build_m2_witness(&valid_spans, 16, &text);
        let err = verify_native_body(&artifact, &text, &rz_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::StackPointerUnbalanced {
                    machine_id: 2,
                    expected_delta: 0,
                    actual_delta: -8,
                    ..
                }
            ),
            "expected StackPointerUnbalanced(-8) for temporary SP transit in red-zone function, got {err:?}"
        );
    }
}

#[test]
fn regression_large_spans_exceeding_64kib_verify_and_reject_tamper_on_arm64_and_x86_64() {
    let artifact = build_two_machine_artifact(true);

    // 1. AArch64 function with a single body span >= 65,536 bytes (exact Stage 2 ARM64
    //    `68792 - 3256 = 65536` wrap scenario) followed by a 4-byte `ret`.
    {
        let mut text = Vec::with_capacity(65_544);
        // 0..4: sub x0, x0, x1 (`cb010000`) -> op 10
        text.extend_from_slice(&0xcb01_0000u32.to_le_bytes());
        // 4..65540: 16,384 AArch64 `nop` words (`d503201f`) = exact 65,536-byte span!
        for _ in 0..16_384 {
            text.extend_from_slice(&0xd503_201fu32.to_le_bytes());
        }
        // 65540..65544: ret (`d65f03c0`)
        text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        assert_eq!(text.len(), 65_544);

        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            artifact.view().identity().vocabulary_marker.get(),
            *artifact.view().identity().program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: text.len() as u32,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 10,
                        code_offset: 0,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 4,
                        code_len: 65_536,
                        flags: OP_SPAN_FLAG_CONTROL,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 65_540,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[HomeEntry {
                    psi_value_id: 12,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0,
                    live_start: 0,
                    live_end: text.len() as u32,
                }],
                &[ObligationEntry {
                    obligation_id: 20,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 10,
                }],
            )
            .unwrap();
        let witness = builder.finish(&text).unwrap();
        let report = verify_native_body(&artifact, &text, &witness)
            .expect("65,536-byte AArch64 span must verify cleanly");
        assert_eq!(report.verified_instructions, 16_386);

        // Corrupt an instruction at the end of the 65,536-byte span (offset 65,536) with
        // an invalid AArch64 word `0x0000_0000` + rehash -> MUST REJECT fail-closed!
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[65_536..65_540].copy_from_slice(&0u32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::Aarch64DecodeFailed {
                    machine_id: 2,
                    offset: 65_536,
                    ..
                }
            ),
            "expected Aarch64DecodeFailed at offset 65536, got {err:?}"
        );
    }

    // 2. x86_64 function with a 65,540-byte single body OpSpan (> u16::MAX) + `ret`.
    {
        let mut text = Vec::with_capacity(65_544);
        // 0..3: mov rax, rdi (`48 89 f8`) -> op 10 result v12 in rax
        text.extend_from_slice(&[0x48, 0x89, 0xf8]);
        // 3..65543: 65,540 single-byte `nop` (`0x90`)
        text.resize(65_543, 0x90);
        // 65543..65544: ret (`0xc3`)
        text.push(0xc3);

        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            artifact.view().identity().vocabulary_marker.get(),
            *artifact.view().identity().program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: text.len() as u32,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 10,
                        code_offset: 0,
                        code_len: 3,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 3,
                        code_len: 65_540,
                        flags: OP_SPAN_FLAG_CONTROL,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 65_543,
                        code_len: 1,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[HomeEntry {
                    psi_value_id: 12,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0,
                    live_start: 0,
                    live_end: text.len() as u32,
                }],
                &[ObligationEntry {
                    obligation_id: 20,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 10,
                }],
            )
            .unwrap();
        let witness = builder.finish(&text).unwrap();
        let report = verify_native_body(&artifact, &text, &witness)
            .expect("65,540-byte x86_64 span must verify cleanly");
        assert_eq!(report.verified_instructions, 65_542);

        // Corrupt byte 65,540 to invalid x86-64 opcode `0x06` + rehash -> MUST REJECT!
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[65_540] = 0x06;
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::X86DecodeFailed {
                    machine_id: 2,
                    offset: 65_540,
                    ..
                }
            ),
            "expected X86DecodeFailed at offset 65540, got {err:?}"
        );
    }
}

#[test]
fn regression_inlined_callee_obligation_verifies_and_rejects_misattribution() {
    let artifact = build_two_machine_artifact(true);
    let identity = artifact.view().identity();
    // Machine 1 owns obligation 1; Machine 2 owns obligation 20.
    let text: Vec<u8> = vec![
        0x48, 0x01, 0xf7, // 0..3: add rdi, rsi
        0x48, 0x89, 0xf8, // 3..6: mov rax, rdi
        0xc3, // 6..7: ret
    ];

    let build_witness = |obligations: &[ObligationEntry]| {
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 1,
                    section_offset: 0,
                    code_byte_count: text.len() as u32,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 1,
                        code_offset: 0,
                        code_len: 6,
                        flags: OP_SPAN_FLAG_BODY_OP,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 6,
                        code_len: 1,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[],
                obligations,
            )
            .unwrap();
        builder.finish(&text).unwrap()
    };

    // Valid: caller's own obligation 1 (`owner_machine_id = 0`) plus inlined callee's
    // obligation 20 (`owner_machine_id = 2`, `OBLIGATION_FLAG_INLINED`).
    let good_witness = build_witness(&[
        ObligationEntry {
            obligation_id: 1,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: 0,
            owner_machine_id: 0,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 1,
        },
        ObligationEntry {
            obligation_id: 20,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: native_pcc_witness::OBLIGATION_FLAG_INLINED,
            owner_machine_id: 2,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 0,
        },
    ]);
    let report = verify_native_body(&artifact, &text, &good_witness)
        .expect("caller + inlined callee obligations must verify cleanly");
    assert_eq!(report.verified_obligations, 2);

    // Tamper 1 (reproducing the Stage 2 misattribution bug): attributing caller's
    // obligation 1 to inlined callee machine 2 must fail closed.
    let misattributed = build_witness(&[ObligationEntry {
        obligation_id: 1,
        kind: ObligationKind::CheckedPsiStaticDischarge,
        flags: native_pcc_witness::OBLIGATION_FLAG_INLINED,
        owner_machine_id: 2,
        cert_or_trap_offset: u32::MAX,
        psi_op_id: 0,
    }]);
    assert!(matches!(
        verify_native_body(&artifact, &text, &misattributed).unwrap_err(),
        NativePccError::ObligationUnknownInPsi {
            machine_id: 1,
            owner_machine_id: 2,
            obligation_id: 1,
        }
    ));

    // Tamper 2: referencing inlined callee obligation 20 without OBLIGATION_FLAG_INLINED
    // must fail closed even when obligation 20 exists in machine 2.
    let missing_flag = build_witness(&[
        ObligationEntry {
            obligation_id: 1,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: 0,
            owner_machine_id: 0,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 1,
        },
        ObligationEntry {
            obligation_id: 20,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: 0,
            owner_machine_id: 2,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 0,
        },
    ]);
    assert!(matches!(
        verify_native_body(&artifact, &text, &missing_flag).unwrap_err(),
        NativePccError::ObligationUnknownInPsi {
            machine_id: 1,
            owner_machine_id: 2,
            obligation_id: 20,
        }
    ));

    // Tamper 3: inlined callee obligation ID absent from callee's `.psi` must fail closed.
    let forged_inlined = build_witness(&[
        ObligationEntry {
            obligation_id: 1,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: 0,
            owner_machine_id: 0,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 1,
        },
        ObligationEntry {
            obligation_id: 99,
            kind: ObligationKind::CheckedPsiStaticDischarge,
            flags: native_pcc_witness::OBLIGATION_FLAG_INLINED,
            owner_machine_id: 2,
            cert_or_trap_offset: u32::MAX,
            psi_op_id: 0,
        },
    ]);
    assert!(matches!(
        verify_native_body(&artifact, &text, &forged_inlined).unwrap_err(),
        NativePccError::ObligationUnknownInPsi {
            machine_id: 1,
            owner_machine_id: 2,
            obligation_id: 99,
        }
    ));
}

#[test]
fn regression_aarch64_large_probe_prologue_above_64kib_and_cpu_probe_stub() {
    let artifact = build_two_machine_artifact(true);
    let identity = artifact.view().identity();

    // Part A: 128 MiB Darwin ARM64 frame with 8,192 x 16 KiB stack probes:
    // prologue length = 8,192 * 8 = 65,536 bytes (exact u16 overflow boundary!).
    {
        const PROBE_TOUCHES: u32 = 8_192;
        const FRAME_BYTES: u32 = PROBE_TOUCHES * 16_384; // 134,217,728 (128 MiB)
        const SUB_SP_16K: u32 = 0xd140_13ff; // sub sp, sp, #4, lsl #12 (16 KiB)
        const LDR_XZR_SP: u32 = 0xf940_03ff; // ldr xzr, [sp]
        const ADD_SP_MAX_SHIFT: u32 = 0x917f_ffff; // add sp, sp, #4095, lsl #12 (16,773,120)
        const ADD_SP_REM_SHIFT: u32 = 0x9140_23ff; // add sp, sp, #8, lsl #12 (32,768)
        const RET_WORD: u32 = 0xd65f_03c0;

        let mut text = Vec::with_capacity((PROBE_TOUCHES as usize) * 8 + 44);
        for _ in 0..PROBE_TOUCHES {
            text.extend_from_slice(&SUB_SP_16K.to_le_bytes());
            text.extend_from_slice(&LDR_XZR_SP.to_le_bytes());
        }
        let prologue_len = text.len() as u32;
        assert_eq!(prologue_len, 65_536);

        // Epilogue releases exact 134,217,728 = 8 * 16,773,120 + 32,768 bytes.
        let epi_offset = text.len() as u32;
        for _ in 0..8 {
            text.extend_from_slice(&ADD_SP_MAX_SHIFT.to_le_bytes());
        }
        text.extend_from_slice(&ADD_SP_REM_SHIFT.to_le_bytes());
        let epi_len = (text.len() as u32) - epi_offset;
        let ret_offset = text.len() as u32;
        text.extend_from_slice(&RET_WORD.to_le_bytes());

        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: text.len() as u32,
                    prologue_len,
                    epilogue_count: 1,
                    committed_frame_bytes: FRAME_BYTES,
                    red_zone_bytes: 0,
                    stack_probe_touches: PROBE_TOUCHES,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 0,
                        code_len: prologue_len,
                        flags: OP_SPAN_FLAG_PROLOGUE,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: epi_offset,
                        code_len: epi_len,
                        flags: OP_SPAN_FLAG_EPILOGUE,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: ret_offset,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[],
                &[],
            )
            .unwrap();
        let witness = builder.finish(&text).unwrap();
        let report = verify_native_body(&artifact, &text, &witness)
            .expect("65,536-byte AArch64 stack-probe prologue must verify cleanly");
        assert_eq!(report.verified_functions, 1);

        // Tamper: drop one stack probe touch inside the >=64 KiB prologue + rehash -> MUST REJECT!
        let mut bad_text = text.clone();
        let mut bad_witness = witness.clone();
        bad_text[65_532..65_536].copy_from_slice(&0xd503_201fu32.to_le_bytes()); // nop
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        assert!(matches!(
            verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err(),
            NativePccError::StackProbeMissing {
                machine_id: 2,
                required_touches: PROBE_TOUCHES,
                observed_touches: 8_191,
            }
        ));
    }

    // Part B: AArch64 Mach-O hosted CpuFeatureProbe stub (`hw.optional.arm.FEAT_SVE`)
    // with balanced `-688`/`+688` stack frame, `bl` at +144, `b +end`, and trailing literal pool.
    {
        const PROBE_BYTES: usize = 352;
        const NAME_OFFSET: usize = 320;
        const FRAME: u32 = 688;
        let pair = |base: u32, first: u32, second: u32, offset: u32| {
            base | (offset << 15) | (second << 10) | (31 << 5) | first
        };
        let mut words: Vec<u32> = vec![0xd100_03ff | (FRAME << 10)];
        for first in (0..18).step_by(2) {
            words.push(pair(0xa900_0000, first, first + 1, first));
        }
        words.push(0xd53b_4209); // mrs x9, nzcv
        words.push(pair(0xa900_0000, 30, 9, 18)); // stp x30, x9, [sp, #144]
        for first in (0..32).step_by(2) {
            words.push(pair(0xad00_0000, first, first + 1, 10 + first));
        }
        words.push(0x1000_0000 | ((NAME_OFFSET as u32 / 4 - words.len() as u32) << 5));
        words.extend([
            0x9100_03e1 | (672 << 10),
            0x9100_03e2 | (680 << 10),
            0xd280_0089,
            0xf900_0049,
            0xf900_003f,
            0xd280_0003,
            0xd280_0004,
        ]);
        words.resize(36, 0xd503_201f); // NOPs to PROBE_CALL_OFFSET = 144
        words.push(0x9400_0000); // bl <imported probe>
        words.extend([
            0x7100_001f,
            0xb940_03e9 | (168 << 10),
            0x1a9f_0120,
            0x7100_001f,
            0x1a9f_07e0,
        ]);
        words.push(0xf900_03e0 | (84 << 10));
        for first in (0..32).step_by(2) {
            words.push(pair(0xad40_0000, first, first + 1, 10 + first));
        }
        words.push(pair(0xa940_0000, 30, 9, 18)); // ldp x30, x9, [sp, #144]
        words.push(0xd51b_4209); // msr nzcv, x9
        for first in (0..18).step_by(2) {
            words.push(pair(0xa940_0000, first, first + 1, first));
        }
        words.push(0xf940_03e0 | (84 << 10)); // ldr x0, [sp, #672]
        words.push(0x9100_03ff | (FRAME << 10)); // add sp, sp, #688
        words.push(0x1400_0000 | ((PROBE_BYTES as u32) / 4 - words.len() as u32));
        let branch_end = words.len() * 4;

        let mut text: Vec<u8> = words.into_iter().flat_map(u32::to_le_bytes).collect();
        text.resize(PROBE_BYTES, 0);
        let key = b"hw.optional.arm.FEAT_SVE";
        text[NAME_OFFSET..NAME_OFFSET + key.len()].copy_from_slice(key);
        // Trailing nop (skipped) + ret so we can also test branching into the data pool.
        let ret_offset = text.len() as u32;
        text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret

        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: text.len() as u32,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 0,
                        code_len: PROBE_BYTES as u32,
                        flags: OP_SPAN_FLAG_CONTROL,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: ret_offset,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[],
                &[],
            )
            .unwrap();
        let witness = builder.finish(&text).unwrap();
        verify_native_body(&artifact, &text, &witness)
            .expect("hosted AArch64 Mach-O CpuFeatureProbe stub must verify cleanly");

        for suffix in [
            "LSE", "FP16", "RDM", "CRC32", "AES", "SHA256", "I8MM", "CSSC", "DIT", "SB",
        ] {
            let mut probe = text.clone();
            let mut proof = witness.clone();
            let key = format!("hw.optional.arm.FEAT_{suffix}");
            probe[NAME_OFFSET..PROBE_BYTES].fill(0);
            probe[NAME_OFFSET..NAME_OFFSET + key.len()].copy_from_slice(key.as_bytes());
            recompute_witness_outer_hashes(&mut proof, &probe).unwrap();
            verify_native_body(&artifact, &probe, &proof)
                .expect("documented Darwin CPU feature keys must verify");
        }

        // A feature without a Windows ID must skip the reserved relocation
        // slot and return false. The whole span is ordinary executable code.
        let mut unavailable = 0xd503_201fu32.to_le_bytes().repeat(PROBE_BYTES / 4);
        unavailable[..4].copy_from_slice(&0x5280_000cu32.to_le_bytes()); // mov w12,#0
        unavailable[4..8].copy_from_slice(&0x1400_0057u32.to_le_bytes()); // b +348
        unavailable[144..148].copy_from_slice(&0x9400_0000u32.to_le_bytes());
        unavailable.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
        let mut proof = witness.clone();
        recompute_witness_outer_hashes(&mut proof, &unavailable).unwrap();
        verify_native_body(&artifact, &unavailable, &proof)
            .expect("constant false AArch64 probe must verify");

        // Tamper 1: corrupt literal pool string + rehash -> MUST REJECT!
        let mut bad_pool_text = text.clone();
        let mut bad_pool_witness = witness.clone();
        bad_pool_text[NAME_OFFSET] = b'X';
        recompute_witness_outer_hashes(&mut bad_pool_witness, &bad_pool_text).unwrap();
        assert!(matches!(
            verify_native_body(&artifact, &bad_pool_text, &bad_pool_witness).unwrap_err(),
            NativePccError::Aarch64DecodeFailed { machine_id: 2, .. }
        ));

        // Tamper 2: inject executable gadget into zero padding after `b +end` + rehash -> MUST REJECT!
        let mut bad_pad_text = text.clone();
        let mut bad_pad_witness = witness.clone();
        bad_pad_text[branch_end..branch_end + 4].copy_from_slice(&0xd503_201fu32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_pad_witness, &bad_pad_text).unwrap();
        assert!(matches!(
            verify_native_body(&artifact, &bad_pad_text, &bad_pad_witness).unwrap_err(),
            NativePccError::Aarch64DecodeFailed { machine_id: 2, .. }
        ));

        // Tamper 3: remove `add sp, sp, #688` inside stub + rehash -> MUST REJECT!
        let mut bad_sp_text = text.clone();
        let mut bad_sp_witness = witness.clone();
        bad_sp_text[branch_end - 8..branch_end - 4].copy_from_slice(&0xd503_201fu32.to_le_bytes());
        recompute_witness_outer_hashes(&mut bad_sp_witness, &bad_sp_text).unwrap();
        assert!(matches!(
            verify_native_body(&artifact, &bad_sp_text, &bad_sp_witness).unwrap_err(),
            NativePccError::Aarch64DecodeFailed { machine_id: 2, .. }
        ));

        // Tamper 4: branch from body into the unreachable literal pool `[branch_end..352)` -> MUST REJECT!
        let mut bad_branch_text = text.clone();
        // Insert a `b -36` at `ret_offset` (offset 352 -> target 316, inside [branch_end..352))
        // followed by `ret` at offset 356.
        let target_delta_words = ((branch_end as i32) - (ret_offset as i32)) / 4;
        let b_into_pool = 0x1400_0000u32 | ((target_delta_words as u32) & 0x03ff_ffff);
        bad_branch_text.splice(
            ret_offset as usize..ret_offset as usize,
            b_into_pool.to_le_bytes(),
        );
        let mut bad_branch_builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            identity.vocabulary_marker.get(),
            *identity.program_fingerprint.as_bytes(),
        )
        .unwrap();
        bad_branch_builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: bad_branch_text.len() as u32,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: 0,
                        code_len: PROBE_BYTES as u32,
                        flags: OP_SPAN_FLAG_CONTROL,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: ret_offset,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_CONTROL,
                    },
                    OpSpan {
                        psi_op_id: 0,
                        code_offset: ret_offset + 4,
                        code_len: 4,
                        flags: OP_SPAN_FLAG_RETURN,
                    },
                ],
                &[],
                &[],
            )
            .unwrap();
        let bad_branch_witness = bad_branch_builder.finish(&bad_branch_text).unwrap();
        assert!(matches!(
            verify_native_body(&artifact, &bad_branch_text, &bad_branch_witness).unwrap_err(),
            NativePccError::InvalidBranchTarget {
                machine_id: 2,
                offset: 352,
                ..
            }
        ));
    }
}

#[test]
fn red_team_x86_intra_span_temp_callee_save_cpu_probe_verified_and_fail_closed() {
    let artifact = build_two_machine_artifact(true);

    // Self-contained x86-64 `CpuFeatureProbe` (leaf 7 with forward failure branch,
    // exact byte shape emitted by `isa-x86_64/cpu_features.rs` for `Bmi1`/`Avx2`) inside
    // a leaf function that does NOT save `rbx` in its prologue (`callee_saved_gpr_mask = 0`):
    //   0..4:   sub rsp, 8                      (48 83 ec 08)       prologue
    //   4..7:   mov r11, rbx                    (49 89 db)          save rbx -> r11
    //   7..12:  mov eax, 0                      (b8 00 00 00 00)
    //   12..17: mov ecx, 0                      (b9 00 00 00 00)
    //   17..19: cpuid                           (0f a2)             clobbers eax,ebx,ecx,edx
    //   19..22: cmp eax, 7                      (83 f8 07)
    //   22..24: jb +24 -> offset 48             (72 18)             forward branch to xor eax,eax
    //   24..29: mov eax, 7                      (b8 07 00 00 00)
    //   29..34: mov ecx, 0                      (b9 00 00 00 00)
    //   34..36: cpuid                           (0f a2)
    //   36..40: bt ebx, 3                       (0f ba e3 03)
    //   40..43: setc al                         (0f 92 c0)
    //   43..46: movzx eax, al                   (0f b6 c0)
    //   46..48: jmp +2 -> offset 50             (eb 02)             forward branch to mov rbx,r11
    //   48..50: xor eax, eax                    (31 c0)             false path
    //   50..53: mov rbx, r11                    (4c 89 db)          restore rbx <- r11
    //   53..55: mov eax, eax                    (89 c0)             write result to rax (op 10)
    //   55..59: add rsp, 8                      (48 83 c4 08)       epilogue
    //   59..60: ret                             (c3)
    let text: Vec<u8> = vec![
        0x48, 0x83, 0xec, 0x08, // 0..4   prologue
        0x49, 0x89, 0xdb, // 4..7   mov r11, rbx
        0xb8, 0x00, 0x00, 0x00, 0x00, // 7..12  mov eax, 0
        0xb9, 0x00, 0x00, 0x00, 0x00, // 12..17 mov ecx, 0
        0x0f, 0xa2, // 17..19 cpuid
        0x83, 0xf8, 0x07, // 19..22 cmp eax, 7
        0x72, 0x18, // 22..24 jb +24 (-> 48)
        0xb8, 0x07, 0x00, 0x00, 0x00, // 24..29 mov eax, 7
        0xb9, 0x00, 0x00, 0x00, 0x00, // 29..34 mov ecx, 0
        0x0f, 0xa2, // 34..36 cpuid
        0x0f, 0xba, 0xe3, 0x03, // 36..40 bt ebx, 3
        0x0f, 0x92, 0xc0, // 40..43 setc al
        0x0f, 0xb6, 0xc0, // 43..46 movzx eax, al
        0xeb, 0x02, // 46..48 jmp +2 (-> 50)
        0x31, 0xc0, // 48..50 xor eax, eax
        0x4c, 0x89, 0xdb, // 50..53 mov rbx, r11
        0x89, 0xc0, // 53..55 mov eax, eax
        0x48, 0x83, 0xc4, 0x08, // 55..59 epilogue
        0xc3, // 59..60 ret
    ];

    let build_probe_witness = |spans: &[OpSpan], code: &[u8]| -> Vec<u8> {
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            artifact.view().identity().vocabulary_marker.get(),
            *artifact.view().identity().program_fingerprint.as_bytes(),
        )
        .unwrap();
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 2,
                    section_offset: 0,
                    code_byte_count: code.len() as u32,
                    prologue_len: 4,
                    epilogue_count: 1,
                    committed_frame_bytes: 8,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                spans,
                &[HomeEntry {
                    psi_value_id: 12,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 0,
                    live_start: 4,
                    live_end: code.len() as u32,
                }],
                &[ObligationEntry {
                    obligation_id: 20,
                    kind: ObligationKind::PsiSection6Certificate,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: 10,
                }],
            )
            .unwrap();
        builder.finish(code).unwrap()
    };

    let valid_spans = [
        OpSpan {
            psi_op_id: 0,
            code_offset: 0,
            code_len: 4,
            flags: OP_SPAN_FLAG_PROLOGUE,
        },
        OpSpan {
            psi_op_id: 10,
            code_offset: 4,
            code_len: 51,
            flags: OP_SPAN_FLAG_BODY_OP,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 55,
            code_len: 4,
            flags: OP_SPAN_FLAG_EPILOGUE,
        },
        OpSpan {
            psi_op_id: 0,
            code_offset: 59,
            code_len: 1,
            flags: OP_SPAN_FLAG_RETURN,
        },
    ];

    // Baseline: self-contained `mov r11, rbx; ... cpuid ...; mov rbx, r11` probe PASSES.
    let valid_witness = build_probe_witness(&valid_spans, &text);
    verify_native_body(&artifact, &text, &valid_witness)
        .expect("register-transparent x86 CpuFeatureProbe OpSpan must verify");

    // Attack 1: Delete `mov rbx, r11` (replace with 3x `nop`) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[50..53].copy_from_slice(&[0x90, 0x90, 0x90]);
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered {
                    machine_id: 2,
                    register: 3,
                    is_vector: false,
                    ..
                }
            ),
            "expected CalleeSavedRegisterClobbered(rbx) on deleted restore, got {err:?}"
        );
    }

    // Attack 2: Clobber holding register `r11` (`xor r11d, r11d` = `45 31 db`) in place of
    // `cmp eax, 7` (`83 f8 07`) while `rbx` is dirty + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[19..22].copy_from_slice(&[0x45, 0x31, 0xdb]);
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered {
                    machine_id: 2,
                    register: 3,
                    is_vector: false,
                    ..
                }
            ),
            "expected CalleeSavedRegisterClobbered(rbx) on clobbered hold reg r11, got {err:?}"
        );
    }

    // Attack 3: Downgrade `mov rbx, r11` (`4c 89 db`) to 32-bit `mov ebx, r11d` (`44 89 db`,
    // zeroing upper 32 bits of rbx) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[50] = 0x44;
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered {
                    machine_id: 2,
                    register: 3,
                    is_vector: false,
                    ..
                }
            ),
            "expected CalleeSavedRegisterClobbered(rbx) on 32-bit restore truncation, got {err:?}"
        );
    }

    // Attack 4: Redirect `jmp +2` (offset 46 -> 50) to `jmp +5` (offset 46 -> 53, skipping
    // over `mov rbx, r11`!) + rehash -> MUST REJECT.
    {
        let mut bad_text = text.clone();
        let mut bad_witness = valid_witness.clone();
        bad_text[47] = 0x05;
        recompute_witness_outer_hashes(&mut bad_witness, &bad_text).unwrap();
        let err = verify_native_body(&artifact, &bad_text, &bad_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered {
                    machine_id: 2,
                    register: 3,
                    is_vector: false,
                    ..
                }
            ),
            "expected CalleeSavedRegisterClobbered(rbx) when branch bypasses restore, got {err:?}"
        );
    }

    // Attack 5: Split save+cpuid and `mov rbx, r11` across two different OpSpans -> MUST REJECT.
    {
        let split_spans = [
            OpSpan {
                psi_op_id: 0,
                code_offset: 0,
                code_len: 4,
                flags: OP_SPAN_FLAG_PROLOGUE,
            },
            OpSpan {
                psi_op_id: 10,
                code_offset: 4,
                code_len: 46,
                flags: OP_SPAN_FLAG_BODY_OP,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 50,
                code_len: 5,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 55,
                code_len: 4,
                flags: OP_SPAN_FLAG_EPILOGUE,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 59,
                code_len: 1,
                flags: OP_SPAN_FLAG_RETURN,
            },
        ];
        let split_witness = build_probe_witness(&split_spans, &text);
        let err = verify_native_body(&artifact, &text, &split_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::CalleeSavedRegisterClobbered {
                    machine_id: 2,
                    register: 3,
                    is_vector: false,
                    ..
                }
            ),
            "expected CalleeSavedRegisterClobbered(rbx) across split OpSpans, got {err:?}"
        );
    }

    // Attack 6: External branch from an earlier span jumps directly into the probe interio
    // (offset 19 `cpuid`, bypassing `mov r11, rbx` at offset 6) -> MUST REJECT.
    {
        let mut ext_text = Vec::new();
        ext_text.extend_from_slice(&[0x48, 0x83, 0xec, 0x08]); // 0..4 prologue
        ext_text.extend_from_slice(&[0x74, 0x0d]); // 4..6 je +13 (-> 19 = cpuid!)
        ext_text.extend_from_slice(&text[4..]); // 6..62 probe + epilogue + ret
        let ext_spans = [
            OpSpan {
                psi_op_id: 0,
                code_offset: 0,
                code_len: 4,
                flags: OP_SPAN_FLAG_PROLOGUE,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 4,
                code_len: 2,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            OpSpan {
                psi_op_id: 10,
                code_offset: 6,
                code_len: 51,
                flags: OP_SPAN_FLAG_BODY_OP,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 57,
                code_len: 4,
                flags: OP_SPAN_FLAG_EPILOGUE,
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 61,
                code_len: 1,
                flags: OP_SPAN_FLAG_RETURN,
            },
        ];
        let ext_witness = build_probe_witness(&ext_spans, &ext_text);
        let err = verify_native_body(&artifact, &ext_text, &ext_witness).unwrap_err();
        assert!(
            matches!(
                err,
                NativePccError::InvalidBranchTarget {
                    machine_id: 2,
                    offset: 4,
                    target_offset: 19,
                }
            ),
            "expected InvalidBranchTarget for external jump bypassing entry save, got {err:?}"
        );
    }

    // Split immediately after saving RBX. Even though the first span exits
    // clean, the next span cannot rely on its backup for the first CPUID.
    {
        let separated = [
            valid_spans[0],
            OpSpan {
                code_len: 3,
                ..valid_spans[1]
            },
            OpSpan {
                psi_op_id: 0,
                code_offset: 7,
                code_len: 48,
                flags: OP_SPAN_FLAG_CONTROL,
            },
            valid_spans[2],
            valid_spans[3],
        ];
        let witness = build_probe_witness(&separated, &text);
        assert!(matches!(
            verify_native_body(&artifact, &text, &witness),
            Err(NativePccError::CalleeSavedRegisterClobbered {
                machine_id: 2,
                offset: 17,
                register: 3,
                is_vector: false,
            })
        ));
    }

    // Overwrite the holding register before RBX is dirty. The backup must
    // already be invalid when the first CPUID tries to clobber RBX.
    {
        let mut overwritten = text.clone();
        overwritten[7..12].copy_from_slice(&[0x45, 0x31, 0xdb, 0x90, 0x90]); // xor r11d, r11d; nop; nop
        let witness = build_probe_witness(&valid_spans, &overwritten);
        assert!(matches!(
            verify_native_body(&artifact, &overwritten, &witness),
            Err(NativePccError::CalleeSavedRegisterClobbered {
                machine_id: 2,
                offset: 17,
                register: 3,
                is_vector: false,
            })
        ));
    }
}

#[test]
fn missing_trap_row_and_broken_commitments_have_distinct_refusals() {
    use native_pcc_witness::{
        FUNCTION_HEADER_BYTES, HEADER_BYTES, OBLIGATION_ENTRY_BYTES, WitnessCodecError,
    };
    let mut fixture = build_valid_x86_fixture(true);
    let verify = |text: &[u8], witness: &[u8]| {
        verify_native_body(&fixture.artifact, text, witness).unwrap_err()
    };
    fixture.text[0] ^= 1;
    assert_eq!(
        verify(&fixture.text, &fixture.witness),
        NativePccError::TextDigestMismatch
    );
    fixture.text[0] ^= 1;
    let witness = &mut fixture.witness;
    let trap = native_pcc_verifier::WitnessView::parse(witness)
        .unwrap()
        .obligations_table_offset()
        + OBLIGATION_ENTRY_BYTES;
    witness[trap] ^= 1;
    assert_eq!(
        verify(&fixture.text, witness),
        NativePccError::WitnessCodec(WitnessCodecError::CommitmentMismatch)
    );

    // Excise just the trap and repair every count, offset and digest.
    witness.drain(trap..trap + OBLIGATION_ENTRY_BYTES);
    witness[HEADER_BYTES - 4..HEADER_BYTES].copy_from_slice(&2u32.to_le_bytes());
    let second = HEADER_BYTES + FUNCTION_HEADER_BYTES;
    witness[second - 4..second].copy_from_slice(&1u32.to_le_bytes());
    witness[second + 60..second + 64].copy_from_slice(&1u32.to_le_bytes());
    recompute_witness_outer_hashes(witness, &fixture.text).unwrap();
    assert_eq!(
        verify(&fixture.text, witness),
        NativePccError::UnbackedPsiObligation {
            machine_id: 1,
            psi_op_id: 2,
            obligation_id: 0
        }
    );
}

#[test]
fn parallel_batches_preserve_every_machine_summary() {
    use native_pcc_verifier::{ParallelExecutor, PsiVerificationIndex};
    struct FourWorkers;
    impl ParallelExecutor for FourWorkers {
        fn workers(&self) -> usize {
            4
        }
        fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
            &self,
            items: &mut [Item],
            run: Run,
        ) {
            std::thread::scope(|scope| {
                for (index, item) in items.iter_mut().enumerate() {
                    let run = &run;
                    scope.spawn(move || run(index, item));
                }
            });
        }
    }
    let mut module = two_machine_module();
    for index in 2..67 {
        let mut machine = module.machines[index % 2].clone();
        machine.id = MachineId::new(index as u64 + 1).unwrap();
        machine.contract.id = ContractId::new(index as u64 + 1).unwrap();
        module.machines.push(machine);
    }
    let optimization = build_identity_optimization_execution_record(&module).unwrap();
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
    let serial = PsiVerificationIndex::from_artifact(&artifact).unwrap();
    let parallel = PsiVerificationIndex::from_artifact_with(&artifact, &FourWorkers).unwrap();
    for machine in &artifact.semantic_module().machines {
        let expected = native_pcc_verifier::psi_extract::PsiMachineSummary::extract(machine);
        assert_eq!(serial.machine(machine.id), Some(&expected));
        assert_eq!(parallel.machine(machine.id), Some(&expected));
    }
}

#[test]
fn aarch64_dit_prologue_epilogue_verifies_and_rejects_tampering() {
    use native_pcc_witness::{
        OP_SPAN_FLAG_EPILOGUE, OP_SPAN_FLAG_PROLOGUE, OP_SPAN_FLAG_RETURN, OpSpan,
    };

    let artifact = build_two_machine_artifact(true);
    let identity = artifact.view().identity();
    let mut text = Vec::new();
    // Machine 2: AArch64 DIT prologue (24 bytes) + body nop (4 bytes) + epilogue (16 bytes) + ret (4 bytes)
    let m2_start = text.len() as u32;
    let m2_words: [u32; 12] = [
        // Prologue: sub sp, #16; str x30, [sp]; mrs x9, DIT; str x9, [sp, #8]; msr DIT, #1; sb
        0xd100_43ff,
        0xf900_03fe,
        0xd53b_42a9,
        0xf900_07e9,
        0xd503_415f,
        0xd503_30ff,
        // Body: nop
        0xd503_201f,
        // Epilogue: ldr x9, [sp, #8]; msr DIT, x9; ldr x30, [sp]; add sp, #16
        0xf940_07e9,
        0xd51b_42a9,
        0xf940_03fe,
        0x9100_43ff,
        // Return: ret
        0xd65f_03c0,
    ];
    for word in m2_words {
        text.extend_from_slice(&word.to_le_bytes());
    }

    let mut builder = WitnessBuilder::new(
        WitnessArchitecture::Aarch64,
        WitnessAbi::DarwinAapcs64,
        identity.vocabulary_marker.get(),
        *identity.program_fingerprint.as_bytes(),
    )
    .unwrap();
    builder
        .push_function(
            FunctionWitnessDescriptor {
                machine_id: 2,
                section_offset: m2_start,
                code_byte_count: (m2_words.len() * 4) as u32,
                committed_frame_bytes: 16,
                red_zone_bytes: 0,
                prologue_len: 24,
                epilogue_count: 1,
                callee_saved_gpr_mask: 1u32 << 30,
                callee_saved_vec_mask: 0,
                stack_probe_touches: 0,
                function_flags: 0,
            },
            &[
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 0,
                    code_len: 24,
                    flags: OP_SPAN_FLAG_PROLOGUE,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 24,
                    code_len: 4,
                    flags: 0,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 28,
                    code_len: 16,
                    flags: OP_SPAN_FLAG_EPILOGUE,
                },
                OpSpan {
                    psi_op_id: 0,
                    code_offset: 44,
                    code_len: 4,
                    flags: OP_SPAN_FLAG_RETURN,
                },
            ],
            &[],
            &[],
        )
        .unwrap();
    let witness = builder.finish(&text).unwrap();
    verify_native_body(&artifact, &text, &witness)
        .expect("valid AArch64 DIT prologue/epilogue must verify cleanly");

    // Tamper 1: replace `sb` (word index 5 in m2) with `nop` -> MUST REJECT!
    let mut missing_sb = text.clone();
    let sb_pos = (m2_start as usize) + 5 * 4;
    missing_sb[sb_pos..sb_pos + 4].copy_from_slice(&0xd503_201fu32.to_le_bytes());
    let mut w1 = witness.clone();
    recompute_witness_outer_hashes(&mut w1, &missing_sb).unwrap();
    assert!(matches!(
        verify_native_body(&artifact, &missing_sb, &w1).unwrap_err(),
        NativePccError::PrologueInvariantViolation { machine_id: 2, .. }
    ));

    // Tamper 2: replace `msr DIT, x9` (word index 8 in m2) with `msr DIT, #0` -> MUST REJECT!
    let mut clear_imm0 = text.clone();
    let restore_pos = (m2_start as usize) + 8 * 4;
    clear_imm0[restore_pos..restore_pos + 4].copy_from_slice(&0xd503_405fu32.to_le_bytes());
    let mut w2 = witness.clone();
    recompute_witness_outer_hashes(&mut w2, &clear_imm0).unwrap();
    assert!(matches!(
        verify_native_body(&artifact, &clear_imm0, &w2).unwrap_err(),
        NativePccError::EpilogueInvariantViolation { machine_id: 2, .. }
    ));

    // Tamper 3: replace `msr DIT, x9` with `nop` (missing restore!) -> MUST REJECT!
    let mut missing_restore = text.clone();
    missing_restore[restore_pos..restore_pos + 4].copy_from_slice(&0xd503_201fu32.to_le_bytes());
    let mut w3 = witness.clone();
    recompute_witness_outer_hashes(&mut w3, &missing_restore).unwrap();
    assert!(matches!(
        verify_native_body(&artifact, &missing_restore, &w3).unwrap_err(),
        NativePccError::EpilogueInvariantViolation { machine_id: 2, .. }
    ));

    // Tamper 4: inject `msr DIT, #0` inside body span of machine 2 (offset 24) -> MUST REJECT!
    let mut body_clear = text.clone();
    let body_pos = (m2_start as usize) + 6 * 4;
    body_clear[body_pos..body_pos + 4].copy_from_slice(&0xd503_405fu32.to_le_bytes());
    let mut w4 = witness.clone();
    recompute_witness_outer_hashes(&mut w4, &body_clear).unwrap();
    assert!(matches!(
        verify_native_body(&artifact, &body_clear, &w4).unwrap_err(),
        NativePccError::Aarch64DecodeFailed {
            machine_id: 2,
            offset: 24,
            ..
        }
    ));
}
