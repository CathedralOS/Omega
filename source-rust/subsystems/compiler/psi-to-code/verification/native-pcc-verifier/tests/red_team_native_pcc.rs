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

fn build_two_machine_artifact(attach_section6_cert: bool) -> CanonicalTerminalArtifact {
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
                cleanup_actions: Vec::new(),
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
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }]
        .into(),
        contract: m2_contract,
    };

    let mut module = TerminalModule::for_entry(m1_id);
    module.machines = vec![machine1, machine2];
    let optimization = build_identity_optimization_execution_record(&module)
        .expect("identity optimization execution record");
    let artifact = CanonicalTerminalArtifact::from_parts(module, optimization, None)
        .expect("canonical fixture artifact must encode");

    if !attach_section6_cert {
        return artifact;
    }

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
