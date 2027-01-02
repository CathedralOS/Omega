//! Single-pass `O(instructions)` independent native PCC verifier.
//!
//! Consumes ONLY:
//!   1. `CanonicalTerminalArtifact` (checked `.psi` + Section 6 `PSIALN\0\0` / `PSIOEVD\0`),
//!   2. Emitted native `.text` bytes, and
//!   3. Flat POD `PSINWIT\0` witness bytes.
//!
//! Fails closed on any tampering, unknown opcode, stray byte, ABI/frame violation,
//! value-home disagreement, or missing/shifted obligation backing.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use crate::aarch64_decode::{
    Aarch64DecodeError, Aarch64InsnKind, DecodedAarch64Insn, decode_aarch64_word,
};
use crate::psi_extract::{FullContextExit, PsiMachineSummary, PsiVerificationIndex};
use crate::x86_64_decode::{
    DecodedX86Insn, X86_REG_R8, X86_REG_R9, X86_REG_R10, X86_REG_R11, X86_REG_R12, X86_REG_R13,
    X86_REG_R14, X86_REG_R15, X86_REG_RAX, X86_REG_RBP, X86_REG_RBX, X86_REG_RCX, X86_REG_RDI,
    X86_REG_RDX, X86_REG_RSI, X86_REG_RSP, X86DecodeError, X86InsnKind, decode_x86_64_instruction,
    gpr_bit, vec_bit,
};
use native_pcc_witness::{
    FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH, FUNCTION_FLAG_CHECKED_ASSEMBLY,
    FUNCTION_FLAG_CONTAINS_CALL, FUNCTION_FLAG_VERBATIM_ASSEMBLY, FunctionWitnessHeader,
    HOME_FLAG_OP_RESULT, HomeEntry, HomeKind, OBLIGATION_FLAG_DOMINATING_BRANCH,
    OBLIGATION_FLAG_INLINED, OP_SPAN_FLAG_EPILOGUE, OP_SPAN_FLAG_PROLOGUE, OP_SPAN_FLAG_RETURN,
    OP_SPAN_FLAG_TAIL_CALL, ObligationEntry, ObligationKind, ParallelExecutor, SerialExecutor,
    WitnessAbi, WitnessArchitecture, WitnessCodecError, WitnessView, compute_text_digest_with,
};
use semantic_vocabulary::{MachineId, ObligationId};

// movzx r10d,dx; push r10; lea r10,[rip+4]; push r10; retfq.
// One boundary prevents branches into the two-word frame construction.
// The continuation is exactly the next byte and consumes both words.
const CODE_RELOAD: [u8; 17] = [
    0x44, 0x0f, 0xb7, 0xd2, 0x41, 0x52, 0x4c, 0x8d, 0x15, 4, 0, 0, 0, 0x41, 0x52, 0x48, 0xcb,
];
use terminal_codec::CanonicalTerminalArtifact;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerificationReport {
    pub architecture: WitnessArchitecture,
    pub abi: WitnessAbi,
    pub verified_functions: u64,
    pub verified_instructions: u64,
    pub verified_op_spans: u64,
    pub verified_homes: u64,
    pub verified_obligations: u64,
    pub verified_traps: u64,
    pub verified_certificates: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativePccError {
    WitnessCodec(WitnessCodecError),
    ArtifactDecode,
    MissingProofLedger,
    PsiIdentityMismatch,
    TextDigestMismatch,
    EmptyFunctionTable,
    InvalidFunctionBounds {
        machine_id: u64,
        offset: u32,
        byte_count: u32,
        text_len: usize,
    },
    OverlappingFunctions {
        previous_machine_id: u64,
        next_machine_id: u64,
    },
    NonNopInterFunctionPadding {
        offset: usize,
        byte: u8,
    },
    DuplicateMachineWitness {
        machine_id: u64,
    },
    UnknownMachineInPsi {
        machine_id: u64,
    },
    X86DecodeFailed {
        machine_id: u64,
        offset: u32,
        error: X86DecodeError,
    },
    CodeReloadMismatch {
        machine_id: u64,
        offset: u32,
    },
    SoftwareInterruptMismatch {
        machine_id: u64,
        offset: u32,
        psi_op_id: u32,
        expected: Option<u8>,
        actual: Option<u8>,
    },
    Aarch64DecodeFailed {
        machine_id: u64,
        offset: u32,
        error: Aarch64DecodeError,
    },
    UncoveredOrOverlappingSpan {
        machine_id: u64,
        expected_offset: u32,
        span_offset: u32,
        span_len: u32,
    },
    SpanInstructionBoundaryMismatch {
        machine_id: u64,
        span_offset: u32,
        span_len: u32,
        decoded_end: u32,
    },
    PrologueInvariantViolation {
        machine_id: u64,
        detail: &'static str,
    },
    EpilogueInvariantViolation {
        machine_id: u64,
        offset: u32,
        detail: &'static str,
    },
    StackPointerUnbalanced {
        machine_id: u64,
        offset: u32,
        expected_delta: i64,
        actual_delta: i64,
    },
    CalleeSavedRegisterClobbered {
        machine_id: u64,
        offset: u32,
        register: u8,
        is_vector: bool,
    },
    CalleeSavedRestoreMismatch {
        machine_id: u64,
        offset: u32,
        expected_gpr_mask: u32,
        actual_gpr_mask: u32,
        expected_vec_mask: u32,
        actual_vec_mask: u32,
    },
    RedZoneViolation {
        machine_id: u64,
        offset: u32,
        detail: &'static str,
    },
    StackProbeMissing {
        machine_id: u64,
        required_touches: u32,
        observed_touches: u32,
    },
    InvalidBranchTarget {
        machine_id: u64,
        offset: u32,
        target_offset: i64,
    },
    UnknownPsiOperation {
        machine_id: u64,
        psi_op_id: u32,
    },
    UnknownPsiValue {
        machine_id: u64,
        psi_value_id: u32,
    },
    InvalidHomeRange {
        machine_id: u64,
        psi_value_id: u32,
        live_start: u32,
        live_end: u32,
        code_len: u32,
    },
    InvalidHomeRegister {
        machine_id: u64,
        psi_value_id: u32,
        home_kind: HomeKind,
        reg_or_slot: u16,
    },
    HomeAgreementViolation {
        machine_id: u64,
        psi_op_id: u32,
        offset: u32,
        detail: &'static str,
    },
    ObligationUnknownInPsi {
        machine_id: u64,
        owner_machine_id: u64,
        obligation_id: u32,
    },
    ObligationCertificateMissingOrInvalid {
        machine_id: u64,
        owner_machine_id: u64,
        obligation_id: u32,
        cert_index: u32,
    },
    ObligationTrapMissingOrMisaligned {
        machine_id: u64,
        obligation_id: u32,
        trap_offset: u32,
        detail: &'static str,
    },
    UnbackedPsiObligation {
        machine_id: u64,
        psi_op_id: u32,
        obligation_id: u32,
    },
    FallThroughFunctionEnd {
        machine_id: u64,
        offset: u32,
    },
    VerbatimAssemblyViolation {
        machine_id: u64,
        expected_nops: u32,
        observed_nops: u32,
        detail: &'static str,
    },
}

impl std::fmt::Display for NativePccError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if matches!(self, Self::MissingProofLedger) {
            return formatter.write_str(
                "native PCC verification of saved Psi requires Section 6 proof certificates",
            );
        }
        write!(formatter, "native PCC verification rejected code: {self:?}")
    }
}

impl std::error::Error for NativePccError {}

impl From<WitnessCodecError> for NativePccError {
    fn from(error: WitnessCodecError) -> Self {
        Self::WitnessCodec(error)
    }
}

/// Standalone TCB entry point taking raw `.psi` envelope bytes, raw emitted
/// `.text` bytes, and raw `PSINWIT\0` witness bytes.
pub fn verify_native_body_from_psi_bytes(
    psi_bytes: &[u8],
    text_bytes: &[u8],
    witness_bytes: &[u8],
) -> Result<VerificationReport, NativePccError> {
    let artifact = CanonicalTerminalArtifact::from_bytes(psi_bytes)
        .map_err(|_| NativePccError::ArtifactDecode)?;
    verify_native_body(&artifact, text_bytes, witness_bytes)
}

/// Verifies emitted native `.text` bytes + flat POD `PSINWIT\0` witness against
/// a checked `CanonicalTerminalArtifact` in a single `O(instructions)` pass.
pub fn verify_native_body(
    artifact: &CanonicalTerminalArtifact,
    text_bytes: &[u8],
    witness_bytes: &[u8],
) -> Result<VerificationReport, NativePccError> {
    let index = PsiVerificationIndex::from_artifact(artifact)?;
    verify_native_body_with_index(&index, text_bytes, witness_bytes)
}

/// Verifies emitted native `.text` bytes + flat POD `PSINWIT\0` witness against
/// a pre-extracted `PsiVerificationIndex` in a single `O(instructions)` pass.
pub fn verify_native_body_with_index(
    psi_index: &PsiVerificationIndex,
    text_bytes: &[u8],
    witness_bytes: &[u8],
) -> Result<VerificationReport, NativePccError> {
    verify_native_body_with_index_with(psi_index, text_bytes, witness_bytes, &SerialExecutor)
}

/// Parallel equivalent of [`verify_native_body_with_index`] dispatching outer
/// BLAKE3 hashing and per-function decoding/verification onto the caller's
/// existing worker pool via `ParallelExecutor`, preserving exact lowest-index
/// deterministic error reporting.
pub fn verify_native_body_with_index_with<Executor: ParallelExecutor>(
    psi_index: &PsiVerificationIndex,
    text_bytes: &[u8],
    witness_bytes: &[u8],
    executor: &Executor,
) -> Result<VerificationReport, NativePccError> {
    let view = WitnessView::parse_with(witness_bytes, executor)?;
    let header = view.header();

    let artifact_identity = psi_index.identity();
    if header.psi_vocabulary_marker != artifact_identity.vocabulary_marker.get()
        || header.psi_fingerprint != *artifact_identity.program_fingerprint.as_bytes()
    {
        return Err(NativePccError::PsiIdentityMismatch);
    }

    let computed_text_digest = compute_text_digest_with(text_bytes, executor);
    if header.text_digest != computed_text_digest {
        return Err(NativePccError::TextDigestMismatch);
    }

    if header.function_count == 0 {
        return Err(NativePccError::EmptyFunctionTable);
    }

    let mut seen_machines = Vec::with_capacity(view.function_count());
    let mut function_ranges = Vec::with_capacity(view.function_count());
    for function_index in 0..view.function_count() {
        let function = view.function(function_index)?;
        let start = function.section_offset as usize;
        let len = function.code_byte_count as usize;
        let end = start
            .checked_add(len)
            .ok_or(NativePccError::InvalidFunctionBounds {
                machine_id: function.machine_id,
                offset: function.section_offset,
                byte_count: function.code_byte_count,
                text_len: text_bytes.len(),
            })?;
        if len == 0 || end > text_bytes.len() {
            return Err(NativePccError::InvalidFunctionBounds {
                machine_id: function.machine_id,
                offset: function.section_offset,
                byte_count: function.code_byte_count,
                text_len: text_bytes.len(),
            });
        }
        seen_machines.push(function.machine_id);
        function_ranges.push((start, end, function.machine_id));
    }

    // Reject duplicate machine witnesses.
    seen_machines.sort_unstable();
    for pair in seen_machines.windows(2) {
        if pair[0] == pair[1] {
            return Err(NativePccError::DuplicateMachineWitness {
                machine_id: pair[0],
            });
        }
    }

    // Reject overlapping functions and non-NOP padding before, between, or after functions.
    function_ranges.sort_unstable_by_key(|entry| entry.0);
    if let Some(&(first_start, _, _)) = function_ranges.first()
        && first_start > 0
    {
        verify_inter_function_padding(header.architecture, &text_bytes[..first_start], 0)?;
    }
    for pair in function_ranges.windows(2) {
        let (first_start, first_end, first_machine) = pair[0];
        let (second_start, _second_end, second_machine) = pair[1];
        if second_start < first_end {
            return Err(NativePccError::OverlappingFunctions {
                previous_machine_id: first_machine,
                next_machine_id: second_machine,
            });
        }
        if second_start > first_end {
            verify_inter_function_padding(
                header.architecture,
                &text_bytes[first_end..second_start],
                first_end,
            )?;
        }
        let _ = first_start;
    }
    if let Some(&(_, last_end, _)) = function_ranges.last()
        && last_end < text_bytes.len()
    {
        verify_inter_function_padding(header.architecture, &text_bytes[last_end..], last_end)?;
    }

    let empty_report = || VerificationReport {
        architecture: header.architecture,
        abi: header.abi,
        verified_functions: 0,
        verified_instructions: 0,
        verified_op_spans: 0,
        verified_homes: 0,
        verified_obligations: 0,
        verified_traps: 0,
        verified_certificates: 0,
    };

    let verify_one = |function_index: usize,
                      scratch: &mut PccVerifyScratch,
                      report: &mut VerificationReport|
     -> Result<(), NativePccError> {
        let function = view.function(function_index)?;
        let machine_id =
            MachineId::new(function.machine_id).ok_or(NativePccError::UnknownMachineInPsi {
                machine_id: function.machine_id,
            })?;
        let psi_summary =
            psi_index
                .machine(machine_id)
                .ok_or(NativePccError::UnknownMachineInPsi {
                    machine_id: function.machine_id,
                })?;

        let start = function.section_offset as usize;
        let end = start + function.code_byte_count as usize;
        let code_bytes = &text_bytes[start..end];

        match header.architecture {
            WitnessArchitecture::X86_64 => {
                verify_x86_64_function(
                    &view,
                    &function,
                    header.abi,
                    code_bytes,
                    machine_id,
                    psi_summary,
                    psi_index,
                    scratch,
                    report,
                )?;
            }
            WitnessArchitecture::Aarch64 => {
                verify_aarch64_function(
                    &view,
                    &function,
                    header.abi,
                    code_bytes,
                    machine_id,
                    psi_summary,
                    psi_index,
                    scratch,
                    report,
                )?;
            }
        }
        report.verified_functions += 1;
        Ok(())
    };

    let function_count = view.function_count();
    let effective_workers = executor.workers().clamp(1, function_count.max(1));
    if effective_workers <= 1 || function_count < 16 {
        let mut scratch = PccVerifyScratch::default();
        let mut report = empty_report();
        for function_index in 0..function_count {
            verify_one(function_index, &mut scratch, &mut report)?;
        }
        return Ok(report);
    }

    // Balance functions across workers by code byte length (greedy LPT),
    // then sort each worker's indices ascending so any error reports the
    // exact earliest failing function index deterministically.
    let mut ranked: Vec<(u32, usize)> = Vec::with_capacity(function_count);
    for function_index in 0..function_count {
        let function = view.function(function_index)?;
        ranked.push((function.code_byte_count, function_index));
    }
    ranked.sort_unstable_by(|left, right| right.0.cmp(&left.0).then_with(|| left.1.cmp(&right.1)));
    let mut worker_loads = vec![0u64; effective_workers];
    let mut jobs: Vec<(
        Vec<usize>,
        Result<VerificationReport, (usize, NativePccError)>,
    )> = (0..effective_workers)
        .map(|_| {
            (
                Vec::with_capacity(function_count / effective_workers + 1),
                Ok(empty_report()),
            )
        })
        .collect();
    for (byte_count, function_index) in ranked {
        let mut best_worker = 0usize;
        let mut best_load = worker_loads[0];
        for (worker_index, &load) in worker_loads.iter().enumerate().skip(1) {
            if load < best_load {
                best_load = load;
                best_worker = worker_index;
            }
        }
        worker_loads[best_worker] += u64::from(byte_count);
        jobs[best_worker].0.push(function_index);
    }
    for (bucket, _) in &mut jobs {
        bucket.sort_unstable();
    }

    executor.for_each_indexed(&mut jobs, |_, (bucket, out)| {
        let mut scratch = PccVerifyScratch::default();
        let mut local = empty_report();
        for &function_index in bucket.iter() {
            if let Err(error) = verify_one(function_index, &mut scratch, &mut local) {
                *out = Err((function_index, error));
                return;
            }
        }
        *out = Ok(local);
    });

    let mut earliest_error: Option<(usize, NativePccError)> = None;
    let mut combined = empty_report();
    for (_, outcome) in jobs {
        match outcome {
            Ok(local) => {
                combined.verified_functions += local.verified_functions;
                combined.verified_instructions += local.verified_instructions;
                combined.verified_op_spans += local.verified_op_spans;
                combined.verified_homes += local.verified_homes;
                combined.verified_obligations += local.verified_obligations;
                combined.verified_traps += local.verified_traps;
                combined.verified_certificates += local.verified_certificates;
            }
            Err((index, error)) => {
                if earliest_error
                    .as_ref()
                    .is_none_or(|(best_index, _)| index < *best_index)
                {
                    earliest_error = Some((index, error));
                }
            }
        }
    }
    if let Some((_, error)) = earliest_error {
        return Err(error);
    }
    Ok(combined)
}

fn verify_inter_function_padding(
    architecture: WitnessArchitecture,
    gap_bytes: &[u8],
    base_offset: usize,
) -> Result<(), NativePccError> {
    match architecture {
        WitnessArchitecture::X86_64 => {
            let mut cursor = 0usize;
            while cursor < gap_bytes.len() {
                let decoded = decode_x86_64_instruction(&gap_bytes[cursor..]).map_err(|_| {
                    NativePccError::NonNopInterFunctionPadding {
                        offset: base_offset + cursor,
                        byte: gap_bytes[cursor],
                    }
                })?;
                if decoded.kind != X86InsnKind::Nop {
                    return Err(NativePccError::NonNopInterFunctionPadding {
                        offset: base_offset + cursor,
                        byte: gap_bytes[cursor],
                    });
                }
                cursor += decoded.len as usize;
            }
            Ok(())
        }
        WitnessArchitecture::Aarch64 => {
            if !gap_bytes.len().is_multiple_of(4) {
                return Err(NativePccError::NonNopInterFunctionPadding {
                    offset: base_offset,
                    byte: gap_bytes[0],
                });
            }
            let mut cursor = 0usize;
            while cursor < gap_bytes.len() {
                let decoded =
                    decode_aarch64_word(&gap_bytes[cursor..cursor + 4]).map_err(|_| {
                        NativePccError::NonNopInterFunctionPadding {
                            offset: base_offset + cursor,
                            byte: gap_bytes[cursor],
                        }
                    })?;
                if decoded.kind != Aarch64InsnKind::Nop {
                    return Err(NativePccError::NonNopInterFunctionPadding {
                        offset: base_offset + cursor,
                        byte: gap_bytes[cursor],
                    });
                }
                cursor += 4;
            }
            Ok(())
        }
    }
}

fn x86_register_abi(abi: WitnessAbi, machine: &PsiMachineSummary) -> WitnessAbi {
    if abi == WitnessAbi::MicrosoftX64 && machine.direct_only {
        WitnessAbi::SystemVAmd64
    } else {
        abi
    }
}

fn x86_abi_callee_saved_gpr_mask(abi: WitnessAbi) -> u16 {
    let common = gpr_bit(X86_REG_RBX)
        | gpr_bit(X86_REG_RBP)
        | gpr_bit(X86_REG_R12)
        | gpr_bit(X86_REG_R13)
        | gpr_bit(X86_REG_R14)
        | gpr_bit(X86_REG_R15);
    match abi {
        WitnessAbi::SystemVAmd64 => common,
        WitnessAbi::MicrosoftX64 => common | gpr_bit(X86_REG_RDI) | gpr_bit(X86_REG_RSI),
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

fn x86_abi_callee_saved_vec_mask(abi: WitnessAbi) -> u32 {
    match abi {
        WitnessAbi::SystemVAmd64 => 0,
        WitnessAbi::MicrosoftX64 => {
            let mut mask = 0u32;
            let mut register = 6u8;
            while register <= 15 {
                mask |= vec_bit(register);
                register += 1;
            }
            mask
        }
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

fn x86_abi_call_clobbered_gpr_mask(abi: WitnessAbi) -> u16 {
    let base = gpr_bit(X86_REG_RAX)
        | gpr_bit(X86_REG_RCX)
        | gpr_bit(X86_REG_RDX)
        | gpr_bit(X86_REG_R8)
        | gpr_bit(X86_REG_R9)
        | gpr_bit(X86_REG_R10)
        | gpr_bit(X86_REG_R11);
    match abi {
        WitnessAbi::SystemVAmd64 => base | gpr_bit(X86_REG_RDI) | gpr_bit(X86_REG_RSI),
        WitnessAbi::MicrosoftX64 => base,
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

fn x86_abi_call_clobbered_vec_mask(abi: WitnessAbi) -> u32 {
    match abi {
        WitnessAbi::SystemVAmd64 => 0xFFFF,
        WitnessAbi::MicrosoftX64 => 0x003F,
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

fn x86_abi_return_gpr_mask(abi: WitnessAbi) -> u16 {
    match abi {
        WitnessAbi::SystemVAmd64 => gpr_bit(X86_REG_RAX) | gpr_bit(X86_REG_RDX),
        WitnessAbi::MicrosoftX64 => gpr_bit(X86_REG_RAX),
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

fn x86_abi_return_vec_mask(abi: WitnessAbi) -> u32 {
    match abi {
        WitnessAbi::SystemVAmd64 => vec_bit(0) | vec_bit(1),
        WitnessAbi::MicrosoftX64 => vec_bit(0),
        WitnessAbi::Aapcs64 | WitnessAbi::DarwinAapcs64 => 0,
    }
}

struct DecodedX86Record {
    offset: u32,
    insn: DecodedX86Insn,
    span_index: usize,
}

#[derive(Default)]
struct ObligationScratch {
    backed_local_obligations: Vec<u32>,
    backed_trap_ops: Vec<u32>,
}

/// Per-worker reusable scratch buffers recycled across functions via `.clear()`
/// to eliminate per-function heap allocations during native PCC verification.
#[derive(Default)]
struct PccVerifyScratch {
    homes: Vec<HomeEntry>,
    op_spans: Vec<native_pcc_witness::OpSpan>,
    decoded_insns: Vec<DecodedX86Record>,
    decoded_aarch64_insns: Vec<DecodedAarch64Record>,
    emitted_psi_ops: Vec<u32>,
    control_effects: Vec<u8>,
    protected_temp_save_spans: Vec<(u32, u32)>,
    verified_cpu_probe_spans: Vec<usize>,
    unreachable_data_ranges: Vec<(u32, u32)>,
    obligations: ObligationScratch,
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_64_function(
    view: &WitnessView<'_>,
    function: &FunctionWitnessHeader,
    abi: WitnessAbi,
    code_bytes: &[u8],
    machine_key: MachineId,
    psi_summary: &PsiMachineSummary,
    psi_index: &PsiVerificationIndex,
    scratch: &mut PccVerifyScratch,
    report: &mut VerificationReport,
) -> Result<(), NativePccError> {
    let machine_id = function.machine_id;
    let code_len = function.code_byte_count;
    let is_checked_assembly = (function.function_flags & FUNCTION_FLAG_CHECKED_ASSEMBLY) != 0;
    let is_verbatim_assembly = (function.function_flags & FUNCTION_FLAG_VERBATIM_ASSEMBLY) != 0;
    let contains_call = (function.function_flags & FUNCTION_FLAG_CONTAINS_CALL) != 0;
    if psi_summary.assembly_verbatim && !is_verbatim_assembly {
        return Err(NativePccError::VerbatimAssemblyViolation {
            machine_id,
            expected_nops: psi_summary.cpu_nop_count,
            observed_nops: 0,
            detail: "verbatim assembly machine is missing FUNCTION_FLAG_VERBATIM_ASSEMBLY",
        });
    }

    // Red-zone discipline: only System V AMD64 leaf functions may use <= 128 bytes of red zone.
    if function.red_zone_bytes > 0 {
        if abi != WitnessAbi::SystemVAmd64 {
            return Err(NativePccError::RedZoneViolation {
                machine_id,
                offset: 0,
                detail: "red zone is only permitted under System V AMD64",
            });
        }
        if contains_call || function.red_zone_bytes > 128 {
            return Err(NativePccError::RedZoneViolation {
                machine_id,
                offset: 0,
                detail: "red zone exceeds 128 bytes or function contains a call",
            });
        }
    }

    // 1. Validate HomeMap entries up front against checked `.psi` values and bounds.
    let homes = &mut scratch.homes;
    homes.clear();
    homes.reserve(function.home_count as usize);
    for local_home_index in 0..(function.home_count as usize) {
        let entry = view.function_home(function, local_home_index)?;
        validate_home_entry(
            machine_id,
            code_len,
            WitnessArchitecture::X86_64,
            entry,
            psi_summary,
        )?;
        homes.push(entry);
    }
    report.verified_homes += homes.len() as u64;

    // 2. Single-pass linear decode over all OpSpans: exact coverage [0..code_len], zero stray bytes.
    let op_spans = &mut scratch.op_spans;
    op_spans.clear();
    op_spans.reserve(function.op_span_count as usize);
    let decoded_insns = &mut scratch.decoded_insns;
    decoded_insns.clear();
    decoded_insns.reserve((code_len as usize / 3).max(8));
    let mut cursor = 0u32;
    let mut observed_epilogues = 0u16;
    let mut observed_verbatim_nops = 0u32;
    // Argument shuffles and the effect itself may have separate spans.
    // Zero is unobserved, one is pending, two is discharged.
    let effects = &mut scratch.control_effects;
    effects.clear();
    effects.resize(psi_summary.operations.len(), 0);

    for span_index in 0..(function.op_span_count as usize) {
        let span = view.function_op_span(function, span_index)?;
        if span.code_offset != cursor {
            return Err(NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            });
        }
        let span_end = span.code_offset.checked_add(span.code_len).ok_or(
            NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            },
        )?;
        if span.code_len == 0 || span_end > code_len {
            return Err(NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            });
        }

        // Validate every non-zero psi_op_id belongs to THIS function's TerminalMachine!
        let op_slot = if span.psi_op_id != 0 {
            Some(psi_summary.operation_slot(span.psi_op_id).ok_or(
                NativePccError::UnknownPsiOperation {
                    machine_id,
                    psi_op_id: span.psi_op_id,
                },
            )?)
        } else {
            None
        };
        let span_psi_op = op_slot.map(|slot| &psi_summary.operations[slot]);
        if is_verbatim_assembly
            && span_psi_op.is_some_and(|op| op.is_cpu_nop)
            && code_bytes[span.code_offset as usize..span_end as usize] != [0x90]
        {
            return Err(NativePccError::VerbatimAssemblyViolation {
                machine_id,
                expected_nops: psi_summary.cpu_nop_count,
                observed_nops: observed_verbatim_nops,
                detail: "verbatim CpuNop span did not emit canonical 0x90 byte",
            });
        }

        if (span.flags & OP_SPAN_FLAG_PROLOGUE) != 0 && (span_index != 0 || span.code_offset != 0) {
            return Err(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "prologue span must appear only at function offset 0",
            });
        }
        if (span.flags & OP_SPAN_FLAG_EPILOGUE) != 0 {
            observed_epilogues = observed_epilogues.saturating_add(1);
        }
        let is_body_span = (span.flags & (OP_SPAN_FLAG_PROLOGUE | OP_SPAN_FLAG_EPILOGUE)) == 0;
        let effect_slot = op_slot.filter(|&slot| {
            let op = &psi_summary.operations[slot];
            op.software_interrupt.is_some() || op.reload_code
        });
        let pending = effect_slot.is_some_and(|slot| {
            effects[slot] = effects[slot].max(1);
            effects[slot] == 1
        });
        let mut interrupt = span_psi_op
            .filter(|_| pending)
            .and_then(|op| op.software_interrupt);
        let mut reload = pending && span_psi_op.is_some_and(|op| op.reload_code);
        if (reload || interrupt.is_some()) && function.red_zone_bytes != 0 {
            return Err(NativePccError::RedZoneViolation {
                machine_id,
                offset: span.code_offset,
                detail: "interrupt or code reload can overwrite the red zone",
            });
        }

        let mut insn_cursor = span.code_offset;
        while insn_cursor < span_end {
            let bytes = &code_bytes[insn_cursor as usize..span_end as usize];
            let decoded = if is_body_span && reload && bytes.starts_with(&CODE_RELOAD) {
                reload = false;
                DecodedX86Insn {
                    len: CODE_RELOAD.len() as u8,
                    kind: X86InsnKind::CodeReload,
                    gpr_reads: gpr_bit(X86_REG_RDX) | gpr_bit(X86_REG_RSP),
                    gpr_writes: gpr_bit(X86_REG_R10),
                    vec_reads: 0,
                    vec_writes: 0,
                    mem_access: None,
                    stack_delta: 0,
                    rel_branch_target: None,
                    is_zero_idiom: false,
                }
            } else {
                decode_x86_64_instruction(&code_bytes[insn_cursor as usize..]).map_err(|error| {
                    NativePccError::X86DecodeFailed {
                        machine_id,
                        offset: insn_cursor,
                        error,
                    }
                })?
            };
            let next_offset = insn_cursor + u32::from(decoded.len);
            if let X86InsnKind::SoftwareInterrupt { vector } = decoded.kind {
                if !is_body_span || interrupt != Some(vector) {
                    return Err(NativePccError::SoftwareInterruptMismatch {
                        machine_id,
                        offset: insn_cursor,
                        psi_op_id: span.psi_op_id,
                        expected: interrupt,
                        actual: Some(vector),
                    });
                }
                interrupt = None;
            }
            if next_offset > span_end {
                return Err(NativePccError::SpanInstructionBoundaryMismatch {
                    machine_id,
                    span_offset: span.code_offset,
                    span_len: span.code_len,
                    decoded_end: next_offset,
                });
            }
            if is_body_span
                && decoded.kind == X86InsnKind::Nop
                && decoded.len == 1
                && code_bytes[insn_cursor as usize] == 0x90
            {
                observed_verbatim_nops = observed_verbatim_nops.saturating_add(1);
            }
            decoded_insns.push(DecodedX86Record {
                offset: insn_cursor,
                insn: decoded,
                span_index,
            });
            insn_cursor = next_offset;
        }
        if let Some(slot) = effect_slot
            && !reload
            && interrupt.is_none()
        {
            effects[slot] = 2;
        }
        if (span.flags & OP_SPAN_FLAG_RETURN) != 0
            && !decoded_insns
                .last()
                .is_some_and(|record| record.insn.kind == X86InsnKind::Return)
        {
            return Err(NativePccError::FallThroughFunctionEnd {
                machine_id,
                offset: decoded_insns
                    .last()
                    .map_or(span.code_offset, |record| record.offset),
            });
        }
        if (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
            && span.code_len > 0
            && !decoded_insns.last().is_some_and(|record| {
                matches!(
                    record.insn.kind,
                    X86InsnKind::JumpRel | X86InsnKind::JumpIndirect
                )
            })
        {
            return Err(NativePccError::FallThroughFunctionEnd {
                machine_id,
                offset: decoded_insns
                    .last()
                    .map_or(span.code_offset, |record| record.offset),
            });
        }
        cursor = span_end;
        op_spans.push(span);
    }

    if let Some(slot) = effects.iter().position(|s| *s == 1) {
        let op = &psi_summary.operations[slot];
        let psi_op_id = op.id.get() as u32;
        let offset = op_spans
            .iter()
            .find(|span| span.psi_op_id == psi_op_id)
            .map_or(0, |span| span.code_offset);
        if op.reload_code {
            return Err(NativePccError::CodeReloadMismatch { machine_id, offset });
        }
        return Err(NativePccError::SoftwareInterruptMismatch {
            machine_id,
            offset,
            psi_op_id,
            expected: op.software_interrupt,
            actual: None,
        });
    }
    if cursor != code_len {
        return Err(NativePccError::UncoveredOrOverlappingSpan {
            machine_id,
            expected_offset: cursor,
            span_offset: code_len,
            span_len: 0,
        });
    }
    if psi_summary.assembly_verbatim && observed_verbatim_nops < psi_summary.cpu_nop_count {
        return Err(NativePccError::VerbatimAssemblyViolation {
            machine_id,
            expected_nops: psi_summary.cpu_nop_count,
            observed_nops: observed_verbatim_nops,
            detail: "verbatim assembly function lost authored CpuNop instructions",
        });
    }
    if observed_epilogues != function.epilogue_count {
        return Err(NativePccError::EpilogueInvariantViolation {
            machine_id,
            offset: 0,
            detail: "observed epilogue span count differs from header epilogue_count",
        });
    }

    report.verified_op_spans += op_spans.len() as u64;
    report.verified_instructions += decoded_insns.len() as u64;

    // Control must never fall off the end of a function into padding or the next function.
    // Noreturn calls, syscalls (process exit), and privilege exits (iretq/sysretq/hlt)
    // terminate control without a trailing return.
    let ends_in_transfer = decoded_insns.last().is_some_and(|record| {
        matches!(
            record.insn.kind,
            X86InsnKind::Return
                | X86InsnKind::JumpRel
                | X86InsnKind::JumpIndirect
                | X86InsnKind::Trap
                | X86InsnKind::CallRel
                | X86InsnKind::CallIndirect
                | X86InsnKind::Syscall
                | X86InsnKind::FenceOrSystem
        )
    });
    if !ends_in_transfer && (function.function_flags & FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH) == 0
    {
        return Err(NativePccError::FallThroughFunctionEnd {
            machine_id,
            offset: decoded_insns.last().map_or(0, |record| record.offset),
        });
    }

    // 3. Prologue & Epilogue ABI/frame verification + body stack/callee-saved/branch checks.
    let expected_callee_gpr = function.callee_saved_gpr_mask as u16;
    let expected_callee_vec = function.callee_saved_vec_mask;
    // Private Win64 functions use the System V register bank. Stack
    // probing, unwind rules and red-zone availability remain OS properties.
    let register_abi = x86_register_abi(abi, psi_summary);
    let abi_callee_gpr = x86_abi_callee_saved_gpr_mask(register_abi);
    let abi_callee_vec = x86_abi_callee_saved_vec_mask(register_abi);
    let tracked_callee_gpr =
        abi_callee_gpr | (expected_callee_gpr & x86_abi_callee_saved_gpr_mask(abi));
    let tracked_callee_vec =
        abi_callee_vec | (expected_callee_vec & x86_abi_callee_saved_vec_mask(abi));
    let is_framed =
        function.committed_frame_bytes > 0 || expected_callee_gpr != 0 || expected_callee_vec != 0;

    if function.prologue_len > 0 {
        let first_span = op_spans
            .first()
            .ok_or(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "non-zero prologue_len with no OpSpans",
            })?;
        if (first_span.flags & OP_SPAN_FLAG_PROLOGUE) == 0
            || first_span.code_len != function.prologue_len
        {
            return Err(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "first OpSpan does not match declared prologue_len",
            });
        }
    } else if is_framed && !is_checked_assembly {
        return Err(NativePccError::PrologueInvariantViolation {
            machine_id,
            detail: "framed function missing prologue",
        });
    }

    // Track prologue effects over [0..prologue_len).
    let mut prologue_sp_delta = 0i64;
    let mut prologue_saved_gpr = 0u16;
    let mut prologue_saved_vec = 0u32;
    let mut prologue_probe_touches = 0u32;
    let mut prologue_has_probe_loop_backedge = false;

    for record in decoded_insns.iter() {
        if record.offset >= function.prologue_len {
            break;
        }
        let insn = record.insn;
        prologue_sp_delta += i64::from(insn.stack_delta);
        match insn.kind {
            X86InsnKind::Push { reg } => {
                if (tracked_callee_gpr & gpr_bit(reg)) != 0 {
                    prologue_saved_gpr |= gpr_bit(reg);
                }
            }
            X86InsnKind::StackProbeTouch => {
                prologue_probe_touches = prologue_probe_touches.saturating_add(1);
            }
            X86InsnKind::CondJumpRel => {
                if let Some(rel) = insn.rel_branch_target
                    && rel < 0
                {
                    prologue_has_probe_loop_backedge = true;
                }
            }
            X86InsnKind::Move | X86InsnKind::VectorOrFloat => {
                if let Some(mem) = insn.mem_access
                    && mem.is_write
                    && mem.base_reg == Some(X86_REG_RSP)
                    && mem.index_reg.is_none()
                    && mem.disp >= 0
                    && let Some(reg) = mem.access_reg
                {
                    if mem.is_vector {
                        if (tracked_callee_vec & vec_bit(reg)) != 0 {
                            prologue_saved_vec |= vec_bit(reg);
                        }
                    } else if (tracked_callee_gpr & gpr_bit(reg)) != 0 {
                        prologue_saved_gpr |= gpr_bit(reg);
                    }
                }
            }
            X86InsnKind::StackAdjust { .. }
            | X86InsnKind::Alu
            | X86InsnKind::Nop
            | X86InsnKind::Lea => {}
            X86InsnKind::Pop { .. }
            | X86InsnKind::JumpRel
            | X86InsnKind::JumpIndirect
            | X86InsnKind::CallRel
            | X86InsnKind::CallIndirect
            | X86InsnKind::Return
            | X86InsnKind::Trap
            | X86InsnKind::Syscall
            | X86InsnKind::CodeReload
            | X86InsnKind::SoftwareInterrupt { .. }
            | X86InsnKind::FenceOrSystem
            | X86InsnKind::StringOp
            | X86InsnKind::Atomic => {
                return Err(NativePccError::PrologueInvariantViolation {
                    machine_id,
                    detail: "illegal instruction kind inside prologue",
                });
            }
        }
    }

    if !is_checked_assembly {
        let expected_prologue_delta = -i64::from(function.committed_frame_bytes);
        if prologue_sp_delta != expected_prologue_delta {
            return Err(NativePccError::StackPointerUnbalanced {
                machine_id,
                offset: function.prologue_len,
                expected_delta: expected_prologue_delta,
                actual_delta: prologue_sp_delta,
            });
        }
        if prologue_saved_gpr != expected_callee_gpr || prologue_saved_vec != expected_callee_vec {
            return Err(NativePccError::CalleeSavedRestoreMismatch {
                machine_id,
                offset: 0,
                expected_gpr_mask: u32::from(expected_callee_gpr),
                actual_gpr_mask: u32::from(prologue_saved_gpr),
                expected_vec_mask: expected_callee_vec,
                actual_vec_mask: prologue_saved_vec,
            });
        }
        if function.stack_probe_touches > 0 {
            let probe_satisfied = if function.stack_probe_touches >= 4 {
                prologue_probe_touches >= 1 && prologue_has_probe_loop_backedge
            } else {
                prologue_probe_touches >= function.stack_probe_touches
            };
            if !probe_satisfied {
                return Err(NativePccError::StackProbeMissing {
                    machine_id,
                    required_touches: function.stack_probe_touches,
                    observed_touches: prologue_probe_touches,
                });
            }
        }
    }

    // Track per-epilogue restore state and body register/stack/branch invariants.
    let emitted_psi_ops = &mut scratch.emitted_psi_ops;
    emitted_psi_ops.clear();
    emitted_psi_ops.reserve(psi_summary.operations.len());
    let mut current_epilogue_span: Option<usize> = None;
    let mut epilogue_sp_delta = 0i64;
    let mut epilogue_restored_gpr = 0u16;
    let mut epilogue_restored_vec = 0u32;
    let mut previous_span_was_verified_epilogue = false;
    let mut context_span = None;
    if let Some(exit) = psi_summary.full_context_exit {
        let span = op_spans
            .last()
            .ok_or(NativePccError::FallThroughFunctionEnd {
                machine_id,
                offset: code_len,
            })?;
        if span.flags != native_pcc_witness::OP_SPAN_FLAG_CONTROL
            || span.psi_op_id != 0
            || function.red_zone_bytes != 0
            || !valid_context_exit(exit, &code_bytes[span.code_offset as usize..])
        {
            return Err(NativePccError::EpilogueInvariantViolation {
                machine_id,
                offset: span.code_offset,
                detail: "full-context exit does not restore the checked register block and hardware frame",
            });
        }
        context_span = Some(op_spans.len() - 1);
    }
    let mut current_body_span: Option<usize> = None;
    let mut body_span_sp_delta = 0i64;
    let mut body_span_temp_save = BodySpanTempCalleeSave::default();
    let protected_temp_save_spans = &mut scratch.protected_temp_save_spans;
    protected_temp_save_spans.clear();

    for record_index in 0..decoded_insns.len() {
        let record = &decoded_insns[record_index];
        let span = op_spans[record.span_index];
        let insn = record.insn;

        if let Some(prev_body_span) = current_body_span
            && prev_body_span != record.span_index
        {
            if body_span_sp_delta != 0 {
                return Err(NativePccError::StackPointerUnbalanced {
                    machine_id,
                    offset: op_spans[prev_body_span].code_offset,
                    expected_delta: 0,
                    actual_delta: body_span_sp_delta,
                });
            }
            if let Some(err) = body_span_temp_save.first_dirty_error(machine_id) {
                return Err(err);
            }
            if body_span_temp_save.had_temp_clobber {
                let prev_span = op_spans[prev_body_span];
                protected_temp_save_spans.push((
                    prev_span.code_offset,
                    prev_span.code_offset + prev_span.code_len,
                ));
            }
            current_body_span = None;
            body_span_sp_delta = 0;
            // Recording the first save is the only way to leave the initial
            // state. Discard even clean backups at the end of their span.
            if body_span_temp_save.used_temp_save {
                body_span_temp_save = BodySpanTempCalleeSave::default();
            }
        }

        // Finish previous epilogue span when transitioning to a new span.
        if let Some(prev_epi_span) = current_epilogue_span
            && prev_epi_span != record.span_index
        {
            finalize_x86_epilogue(
                machine_id,
                op_spans[prev_epi_span].code_offset,
                function.committed_frame_bytes,
                expected_callee_gpr,
                expected_callee_vec,
                epilogue_sp_delta,
                epilogue_restored_gpr,
                epilogue_restored_vec,
            )?;
            current_epilogue_span = None;
            previous_span_was_verified_epilogue = true;
            // Epilogue MUST immediately precede return or tail-call span.
            if (span.flags & (OP_SPAN_FLAG_RETURN | OP_SPAN_FLAG_TAIL_CALL)) == 0 {
                return Err(NativePccError::EpilogueInvariantViolation {
                    machine_id,
                    offset: op_spans[prev_epi_span].code_offset,
                    detail: "epilogue is not followed by return or tail-call span",
                });
            }
        } else if record_index > 0
            && decoded_insns[record_index - 1].span_index != record.span_index
        {
            previous_span_was_verified_epilogue = false;
        }

        let is_prologue_span = (span.flags & OP_SPAN_FLAG_PROLOGUE) != 0;
        let is_epilogue_span = (span.flags & OP_SPAN_FLAG_EPILOGUE) != 0;

        // Verify intra-function relative branch targets land on exact instruction boundaries.
        match insn.kind {
            X86InsnKind::JumpRel | X86InsnKind::CondJumpRel => {
                if let Some(rel) = insn.rel_branch_target {
                    let insn_end = i64::from(record.offset) + i64::from(insn.len);
                    let target = insn_end + i64::from(rel);
                    let is_tail_call_jump = (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
                        && insn.kind == X86InsnKind::JumpRel;
                    if !is_tail_call_jump {
                        if target < 0 || target >= i64::from(code_len) {
                            return Err(NativePccError::InvalidBranchTarget {
                                machine_id,
                                offset: record.offset,
                                target_offset: target,
                            });
                        }
                        let target_u32 = target as u32;
                        if decoded_insns
                            .binary_search_by_key(&target_u32, |entry| entry.offset)
                            .is_err()
                        {
                            return Err(NativePccError::InvalidBranchTarget {
                                machine_id,
                                offset: record.offset,
                                target_offset: target,
                            });
                        }
                    }
                }
            }
            X86InsnKind::Nop
            | X86InsnKind::Push { .. }
            | X86InsnKind::Pop { .. }
            | X86InsnKind::StackAdjust { .. }
            | X86InsnKind::StackProbeTouch
            | X86InsnKind::Move
            | X86InsnKind::Lea
            | X86InsnKind::Alu
            | X86InsnKind::VectorOrFloat
            | X86InsnKind::JumpIndirect
            | X86InsnKind::CallRel
            | X86InsnKind::CallIndirect
            | X86InsnKind::Return
            | X86InsnKind::Trap
            | X86InsnKind::Syscall
            | X86InsnKind::CodeReload
            | X86InsnKind::SoftwareInterrupt { .. }
            | X86InsnKind::FenceOrSystem
            | X86InsnKind::StringOp
            | X86InsnKind::Atomic => {}
        }

        if is_prologue_span {
            continue;
        }

        if is_epilogue_span {
            if current_epilogue_span.is_none() {
                current_epilogue_span = Some(record.span_index);
                epilogue_sp_delta = 0;
                epilogue_restored_gpr = 0;
                epilogue_restored_vec = 0;
            }
            epilogue_sp_delta += i64::from(insn.stack_delta);
            match insn.kind {
                X86InsnKind::Pop { reg } => {
                    if (tracked_callee_gpr & gpr_bit(reg)) != 0 {
                        epilogue_restored_gpr |= gpr_bit(reg);
                    }
                }
                X86InsnKind::Move | X86InsnKind::VectorOrFloat => {
                    if let Some(mem) = insn.mem_access
                        && mem.is_read
                        && mem.base_reg == Some(X86_REG_RSP)
                        && mem.index_reg.is_none()
                        && mem.disp >= 0
                        && let Some(reg) = mem.access_reg
                    {
                        if mem.is_vector {
                            if (tracked_callee_vec & vec_bit(reg)) != 0 {
                                epilogue_restored_vec |= vec_bit(reg);
                            }
                        } else if (tracked_callee_gpr & gpr_bit(reg)) != 0 {
                            epilogue_restored_gpr |= gpr_bit(reg);
                        }
                    }
                }
                X86InsnKind::StackAdjust { .. } | X86InsnKind::Nop => {}
                X86InsnKind::Push { .. }
                | X86InsnKind::StackProbeTouch
                | X86InsnKind::Lea
                | X86InsnKind::Alu
                | X86InsnKind::JumpRel
                | X86InsnKind::JumpIndirect
                | X86InsnKind::CondJumpRel
                | X86InsnKind::CallRel
                | X86InsnKind::CallIndirect
                | X86InsnKind::Return
                | X86InsnKind::Trap
                | X86InsnKind::Syscall
                | X86InsnKind::CodeReload
                | X86InsnKind::SoftwareInterrupt { .. }
                | X86InsnKind::FenceOrSystem
                | X86InsnKind::StringOp
                | X86InsnKind::Atomic => {
                    return Err(NativePccError::EpilogueInvariantViolation {
                        machine_id,
                        offset: record.offset,
                        detail: "illegal instruction kind inside epilogue",
                    });
                }
            }
            continue;
        }

        // A verified terminal restore installs another context. Its stack
        // and register effects are checked as one indivisible control span.
        if context_span == Some(record.span_index) {
            if record.offset == span.code_offset {
                protected_temp_save_spans.push((span.code_offset, code_len));
            }
        } else if !is_checked_assembly {
            if current_body_span != Some(record.span_index) {
                current_body_span = Some(record.span_index);
                body_span_sp_delta = 0;
            }
            // 1. Body instructions must keep RSP balanced within every OpSpan.
            //    `TemporaryBytesV1` spans (e.g. `pushfq; pop`, `push; popfq`, or
            //    directed-rounding MXCSR transit) may temporarily lower RSP inside
            //    a single committed-frame OpSpan (`red_zone_bytes == 0`), but must
            //    never shrink above the frame (`> 0`), transfer control while
            //    offset, perform arbitrary RSP writes (`stack_delta == 0`), or exit
            //    the OpSpan with a non-zero net RSP delta.
            let is_control_flow = matches!(
                insn.kind,
                X86InsnKind::JumpRel
                    | X86InsnKind::JumpIndirect
                    | X86InsnKind::CondJumpRel
                    | X86InsnKind::CallRel
                    | X86InsnKind::CallIndirect
                    | X86InsnKind::Return
                    | X86InsnKind::Trap
                    | X86InsnKind::Syscall
                    | X86InsnKind::CodeReload
                    | X86InsnKind::SoftwareInterrupt { .. }
            );
            if is_control_flow && body_span_sp_delta != 0 {
                return Err(NativePccError::StackPointerUnbalanced {
                    machine_id,
                    offset: record.offset,
                    expected_delta: 0,
                    actual_delta: body_span_sp_delta,
                });
            }
            if insn.stack_delta != 0 {
                if function.red_zone_bytes != 0 || is_control_flow {
                    return Err(NativePccError::StackPointerUnbalanced {
                        machine_id,
                        offset: record.offset,
                        expected_delta: 0,
                        actual_delta: i64::from(insn.stack_delta),
                    });
                }
                body_span_sp_delta += i64::from(insn.stack_delta);
                if body_span_sp_delta > 0 {
                    return Err(NativePccError::StackPointerUnbalanced {
                        machine_id,
                        offset: record.offset,
                        expected_delta: 0,
                        actual_delta: body_span_sp_delta,
                    });
                }
            } else if (insn.gpr_writes & gpr_bit(X86_REG_RSP)) != 0 {
                return Err(NativePccError::StackPointerUnbalanced {
                    machine_id,
                    offset: record.offset,
                    expected_delta: 0,
                    actual_delta: body_span_sp_delta,
                });
            }
            // 2. Body instructions must never clobber an unsaved callee-saved register,
            //    except when saved into an unmodified volatile GPR at span entry and
            //    restored via a full 64-bit move on every path before exiting the OpSpan.
            let unsaved_callee_gpr = abi_callee_gpr & !expected_callee_gpr;
            let insn_start = record.offset as usize;
            let insn_end_usize = insn_start + usize::from(insn.len);
            let insn_bytes = &code_bytes[insn_start..insn_end_usize];
            let span_end = span.code_offset + span.code_len;
            let mov64_pair = decode_x86_mov_r64_r64(insn_bytes);

            let mut recorded_entry_save_for: Option<u8> = None;
            let mut restored_callee_reg: Option<u8> = None;

            if let Some((dst_reg, src_reg)) = mov64_pair {
                if !body_span_temp_save.seen_branch
                    && body_span_temp_save.dirty_mask == 0
                    && dst_reg != src_reg
                    && dst_reg != X86_REG_RSP
                    && (unsaved_callee_gpr & gpr_bit(src_reg)) != 0
                    && (unsaved_callee_gpr & gpr_bit(dst_reg)) == 0
                    && body_span_temp_save.saved_in[usize::from(src_reg)].is_none()
                    && !body_span_temp_save.saved_in.contains(&Some(dst_reg))
                {
                    body_span_temp_save.saved_in[usize::from(src_reg)] = Some(dst_reg);
                    body_span_temp_save.used_temp_save = true;
                    recorded_entry_save_for = Some(src_reg);
                } else if (unsaved_callee_gpr & gpr_bit(dst_reg)) != 0
                    && insn.gpr_writes == gpr_bit(dst_reg)
                    && body_span_temp_save.saved_in[usize::from(dst_reg)] == Some(src_reg)
                    && record.offset >= body_span_temp_save.max_dirty_branch_target
                {
                    body_span_temp_save.dirty_mask &= !gpr_bit(dst_reg);
                    body_span_temp_save.saved_in[usize::from(dst_reg)] = None;
                    restored_callee_reg = Some(dst_reg);
                }
            }

            if restored_callee_reg.is_none() {
                let mut clobbered_gpr = insn.gpr_writes & unsaved_callee_gpr;
                while clobbered_gpr != 0 {
                    let reg = clobbered_gpr.trailing_zeros() as u8;
                    clobbered_gpr &= clobbered_gpr - 1;
                    if body_span_temp_save.saved_in[usize::from(reg)].is_some() {
                        if (body_span_temp_save.dirty_mask & gpr_bit(reg)) == 0 {
                            body_span_temp_save.first_dirty_offset[usize::from(reg)] =
                                record.offset;
                        }
                        body_span_temp_save.dirty_mask |= gpr_bit(reg);
                        body_span_temp_save.had_temp_clobber = true;
                    } else {
                        return Err(NativePccError::CalleeSavedRegisterClobbered {
                            machine_id,
                            offset: record.offset,
                            register: reg,
                            is_vector: false,
                        });
                    }
                }
            }

            // Writing the volatile holding register invalidates its saved backup; if the
            // backed callee-saved register is already dirty, fail closed immediately.
            if body_span_temp_save.used_temp_save && insn.gpr_writes != 0 {
                for register_index in 0..16usize {
                    if recorded_entry_save_for == Some(register_index as u8) {
                        continue;
                    }
                    if let Some(holding_register) = body_span_temp_save.saved_in[register_index]
                        && (insn.gpr_writes & gpr_bit(holding_register)) != 0
                    {
                        if (body_span_temp_save.dirty_mask & gpr_bit(register_index as u8)) != 0 {
                            return Err(NativePccError::CalleeSavedRegisterClobbered {
                                machine_id,
                                offset: record.offset,
                                register: register_index as u8,
                                is_vector: false,
                            });
                        }
                        body_span_temp_save.saved_in[register_index] = None;
                    }
                }
            }

            // Control flow while an unsaved callee-saved register is temporarily dirty is
            // permitted ONLY for strictly forward internal branches within the same OpSpan.
            if is_control_flow
                && (body_span_temp_save.dirty_mask != 0 || body_span_temp_save.used_temp_save)
            {
                body_span_temp_save.seen_branch = true;
                match insn.kind {
                    X86InsnKind::JumpRel | X86InsnKind::CondJumpRel => {
                        let Some(rel) = insn.rel_branch_target else {
                            if let Some(err) = body_span_temp_save.first_dirty_error(machine_id) {
                                return Err(err);
                            }
                            return Err(NativePccError::InvalidBranchTarget {
                                machine_id,
                                offset: record.offset,
                                target_offset: -1,
                            });
                        };
                        let target =
                            i64::from(record.offset) + i64::from(insn.len) + i64::from(rel);
                        let strictly_forward_in_span =
                            target > i64::from(record.offset) && target < i64::from(span_end);
                        if body_span_temp_save.dirty_mask != 0 {
                            if !strictly_forward_in_span {
                                return Err(body_span_temp_save
                                    .first_dirty_error(machine_id)
                                    .expect("dirty_mask non-zero"));
                            }
                            let target_u32 = target as u32;
                            if target_u32 > body_span_temp_save.max_dirty_branch_target {
                                body_span_temp_save.max_dirty_branch_target = target_u32;
                            }
                        } else if body_span_temp_save.had_temp_clobber
                            && target <= i64::from(record.offset)
                        {
                            return Err(NativePccError::InvalidBranchTarget {
                                machine_id,
                                offset: record.offset,
                                target_offset: target,
                            });
                        }
                    }
                    X86InsnKind::CallRel
                    | X86InsnKind::CallIndirect
                    | X86InsnKind::JumpIndirect
                    | X86InsnKind::Return
                    | X86InsnKind::Trap
                    | X86InsnKind::Syscall
                    | X86InsnKind::CodeReload
                    | X86InsnKind::SoftwareInterrupt { .. } => {
                        if let Some(err) = body_span_temp_save.first_dirty_error(machine_id) {
                            return Err(err);
                        }
                    }
                    X86InsnKind::Nop
                    | X86InsnKind::Push { .. }
                    | X86InsnKind::Pop { .. }
                    | X86InsnKind::StackAdjust { .. }
                    | X86InsnKind::StackProbeTouch
                    | X86InsnKind::Move
                    | X86InsnKind::Lea
                    | X86InsnKind::Alu
                    | X86InsnKind::VectorOrFloat
                    | X86InsnKind::FenceOrSystem
                    | X86InsnKind::StringOp
                    | X86InsnKind::Atomic => {}
                }
            }
            let unsaved_callee_vec = abi_callee_vec & !expected_callee_vec;
            let clobbered_vec = insn.vec_writes & unsaved_callee_vec;
            if clobbered_vec != 0 {
                return Err(NativePccError::CalleeSavedRegisterClobbered {
                    machine_id,
                    offset: record.offset,
                    register: clobbered_vec.trailing_zeros() as u8,
                    is_vector: true,
                });
            }
            // 3. Red-zone / RSP-relative access floor check.
            if let Some(mem) = insn.mem_access
                && mem.base_reg == Some(X86_REG_RSP)
                && mem.index_reg.is_none()
                && i64::from(mem.disp) < -i64::from(function.red_zone_bytes)
            {
                return Err(NativePccError::RedZoneViolation {
                    machine_id,
                    offset: record.offset,
                    detail: "RSP-relative memory access reaches below permitted red zone",
                });
            }
            // 4. Framed return MUST be preceded immediately by a verified epilogue.
            if insn.kind == X86InsnKind::Return && is_framed && !previous_span_was_verified_epilogue
            {
                return Err(NativePccError::EpilogueInvariantViolation {
                    machine_id,
                    offset: record.offset,
                    detail: "framed function return is not preceded by a verified epilogue",
                });
            }
        }

        // Record emitted psi_op_id for obligation completeness checks.
        if span.psi_op_id != 0 {
            emitted_psi_ops.push(span.psi_op_id);
        }
    }
    emitted_psi_ops.sort_unstable();
    emitted_psi_ops.dedup();

    if let Some(prev_body_span) = current_body_span {
        if body_span_sp_delta != 0 {
            return Err(NativePccError::StackPointerUnbalanced {
                machine_id,
                offset: op_spans[prev_body_span].code_offset,
                expected_delta: 0,
                actual_delta: body_span_sp_delta,
            });
        }
        if let Some(err) = body_span_temp_save.first_dirty_error(machine_id) {
            return Err(err);
        }
        if body_span_temp_save.had_temp_clobber {
            let prev_span = op_spans[prev_body_span];
            protected_temp_save_spans.push((
                prev_span.code_offset,
                prev_span.code_offset + prev_span.code_len,
            ));
        }
    }

    // Forbid any external or backward branch from jumping into the interior of a
    // self-contained register-preserving OpSpan (which would bypass its entry save).
    if !protected_temp_save_spans.is_empty() {
        for record in decoded_insns.iter() {
            if matches!(
                record.insn.kind,
                X86InsnKind::JumpRel | X86InsnKind::CondJumpRel
            ) && let Some(rel) = record.insn.rel_branch_target
            {
                let span = op_spans[record.span_index];
                let is_tail_call_jump = (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
                    && record.insn.kind == X86InsnKind::JumpRel;
                if is_tail_call_jump {
                    continue;
                }
                let target = i64::from(record.offset) + i64::from(record.insn.len) + i64::from(rel);
                if target >= 0 && target < i64::from(code_len) {
                    let target_u32 = target as u32;
                    for &(span_start, span_end) in protected_temp_save_spans.iter() {
                        if target_u32 > span_start && target_u32 < span_end {
                            let internal_forward = record.offset >= span_start
                                && record.offset < span_end
                                && target_u32 > record.offset;
                            if !internal_forward {
                                return Err(NativePccError::InvalidBranchTarget {
                                    machine_id,
                                    offset: record.offset,
                                    target_offset: target,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // If the very last span was an epilogue (missing return/tail call), fail closed!
    if let Some(prev_epi_span) = current_epilogue_span {
        return Err(NativePccError::EpilogueInvariantViolation {
            machine_id,
            offset: op_spans[prev_epi_span].code_offset,
            detail: "function ends with epilogue without return or tail call",
        });
    }

    // 4. Verify HomeMap agreement against decoded machine instructions in O(homes * log(spans)).
    if !is_checked_assembly {
        let checked_abi = |raw: u64| {
            MachineId::new(raw)
                .and_then(|machine| psi_index.machine(machine))
                .map(|machine| x86_register_abi(abi, machine))
                .ok_or(NativePccError::UnknownMachineInPsi { machine_id: raw })
        };
        let span_reg_effects = |span_index: usize| -> Result<_, NativePccError> {
            let target_span = op_spans[span_index];
            let direct_abi_from_op = psi_summary
                .operation(target_span.psi_op_id)
                .and_then(|operation| operation.direct_callee)
                .map(|callee| checked_abi(callee.get()))
                .transpose()?;
            let resolve_rel_call_abi =
                |record: &DecodedX86Record| -> Result<WitnessAbi, NativePccError> {
                    if let Some(resolved) = direct_abi_from_op {
                        return Ok(resolved);
                    }
                    if target_span.psi_op_id == 0
                        && let Some(rel) = record.insn.rel_branch_target
                    {
                        let target = i64::from(function.section_offset)
                            + i64::from(record.offset)
                            + i64::from(record.insn.len)
                            + i64::from(rel);
                        if let Ok(target_off) = u32::try_from(target) {
                            for idx in 0..view.function_count() {
                                let callee = view.function(idx)?;
                                if callee.section_offset == target_off {
                                    return checked_abi(callee.machine_id);
                                }
                            }
                        }
                    }
                    Ok(abi)
                };
            let Ok(first_record) =
                decoded_insns.binary_search_by_key(&target_span.code_offset, |entry| entry.offset)
            else {
                return Ok((0, 0, 0, 0));
            };
            let mut read_gpr = 0u16;
            let mut written_gpr = 0u16;
            let mut read_vec = 0u32;
            let mut written_vec = 0u32;
            for record in decoded_insns[first_record..]
                .iter()
                .take_while(|record| record.span_index == span_index)
            {
                read_gpr |= record.insn.gpr_reads;
                written_gpr |= record.insn.gpr_writes;
                read_vec |= record.insn.vec_reads;
                written_vec |= record.insn.vec_writes;
                match record.insn.kind {
                    X86InsnKind::CallRel | X86InsnKind::CallIndirect => {
                        let call_abi = if record.insn.kind == X86InsnKind::CallRel {
                            resolve_rel_call_abi(record)?
                        } else {
                            abi
                        };
                        let clob_gpr = x86_abi_call_clobbered_gpr_mask(call_abi);
                        let clob_vec = x86_abi_call_clobbered_vec_mask(call_abi);
                        read_gpr |= clob_gpr;
                        written_gpr |= clob_gpr;
                        read_vec |= clob_vec;
                        written_vec |= clob_vec;
                    }
                    X86InsnKind::Return => {
                        read_gpr |= x86_abi_return_gpr_mask(register_abi);
                        read_vec |= x86_abi_return_vec_mask(register_abi);
                    }
                    X86InsnKind::JumpRel | X86InsnKind::JumpIndirect
                        if (target_span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0 =>
                    {
                        let tail_abi = if record.insn.kind == X86InsnKind::JumpRel {
                            resolve_rel_call_abi(record)?
                        } else {
                            abi
                        };
                        read_gpr |= x86_abi_call_clobbered_gpr_mask(tail_abi);
                        read_vec |= x86_abi_call_clobbered_vec_mask(tail_abi);
                    }
                    X86InsnKind::Nop
                    | X86InsnKind::Push { .. }
                    | X86InsnKind::Pop { .. }
                    | X86InsnKind::StackAdjust { .. }
                    | X86InsnKind::StackProbeTouch
                    | X86InsnKind::Move
                    | X86InsnKind::Lea
                    | X86InsnKind::Alu
                    | X86InsnKind::VectorOrFloat
                    | X86InsnKind::JumpRel
                    | X86InsnKind::JumpIndirect
                    | X86InsnKind::CondJumpRel
                    | X86InsnKind::Trap
                    | X86InsnKind::Syscall
                    | X86InsnKind::CodeReload
                    | X86InsnKind::SoftwareInterrupt { .. }
                    | X86InsnKind::FenceOrSystem
                    | X86InsnKind::StringOp
                    | X86InsnKind::Atomic => {}
                }
            }
            Ok((read_gpr, written_gpr, read_vec, written_vec))
        };

        for home in homes.iter() {
            let (required_gpr, required_vec) = match home.home_kind {
                HomeKind::Gpr => (gpr_bit(home.reg_or_slot as u8), 0u32),
                HomeKind::Vector => (0u16, vec_bit(home.reg_or_slot as u8)),
                HomeKind::StackSlotBytes
                | HomeKind::StackSlotScaled8
                | HomeKind::ConstantFolded => {
                    continue;
                }
            };

            // 4a. Start boundary: every operation-result home must start at its defining
            //     OpSpan and that span must write the home register. Every other non-entry
            //     register home must start at an OpSpan that reads or writes the home register.
            if (home.home_flags & HOME_FLAG_OP_RESULT) != 0 {
                let Ok(span_index) =
                    op_spans.binary_search_by_key(&home.live_start, |span| span.code_offset)
                else {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: 0,
                        offset: home.live_start,
                        detail: "operation-result home does not start at its defining OpSpan",
                    });
                };
                let defining_span = op_spans[span_index];
                let (_, written_gpr, _, written_vec) = span_reg_effects(span_index)?;
                if (written_gpr & required_gpr) != required_gpr
                    || (written_vec & required_vec) != required_vec
                {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: defining_span.psi_op_id,
                        offset: home.live_start,
                        detail: "Psi operation result home register is not written by its defining machine instructions",
                    });
                }
            } else if (home.home_flags & native_pcc_witness::HOME_FLAG_ENTRY_PARAM) == 0 {
                let Ok(span_index) =
                    op_spans.binary_search_by_key(&home.live_start, |span| span.code_offset)
                else {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: 0,
                        offset: home.live_start,
                        detail: "register home does not start on an OpSpan boundary",
                    });
                };
                let start_span = op_spans[span_index];
                let (read_gpr, written_gpr, read_vec, written_vec) = span_reg_effects(span_index)?;
                let accessed_gpr = read_gpr | written_gpr;
                let accessed_vec = read_vec | written_vec;
                if (accessed_gpr & required_gpr) != required_gpr
                    || (accessed_vec & required_vec) != required_vec
                {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: start_span.psi_op_id,
                        offset: home.live_start,
                        detail: "HomeMap register is not accessed by its opening machine instructions",
                    });
                }
            }

            // 4b. End boundary: every register home's live interval must end on an OpSpan
            //     whose decoded instructions genuinely read or write that physical register.
            if home.live_end > home.live_start {
                let Ok(end_span_index) = op_spans.binary_search_by_key(&home.live_end, |span| {
                    span.code_offset.saturating_add(span.code_len)
                }) else {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: 0,
                        offset: home.live_end,
                        detail: "register home live_end does not land on an OpSpan boundary",
                    });
                };
                let end_span = op_spans[end_span_index];
                let (read_gpr, written_gpr, read_vec, written_vec) =
                    span_reg_effects(end_span_index)?;
                let accessed_gpr = read_gpr | written_gpr;
                let accessed_vec = read_vec | written_vec;
                if (accessed_gpr & required_gpr) != required_gpr
                    || (accessed_vec & required_vec) != required_vec
                {
                    return Err(NativePccError::HomeAgreementViolation {
                        machine_id,
                        psi_op_id: end_span.psi_op_id,
                        offset: end_span.code_offset,
                        detail: "Psi operation input HomeMap register is not read by its emitted machine instructions",
                    });
                }
            }
        }
    }
    // 5. Verify ObligationMap backing against `.psi` Section 6 / PSIOEVD certificates or exact `ud2` traps.
    verify_function_obligations(
        view,
        function,
        machine_key,
        psi_summary,
        psi_index,
        emitted_psi_ops,
        |trap_offset| {
            let Ok(position) =
                decoded_insns.binary_search_by_key(&trap_offset, |entry| entry.offset)
            else {
                return Err("trap offset does not land on a decoded x86_64 instruction boundary");
            };
            if decoded_insns[position].insn.kind != X86InsnKind::Trap {
                return Err("instruction at trap offset is not x86_64 ud2 trap");
            }
            Ok(())
        },
        || {
            decoded_insns
                .iter()
                .any(|entry| entry.insn.kind == X86InsnKind::CondJumpRel)
        },
        &mut scratch.obligations,
        report,
    )?;

    Ok(())
}

#[test]
fn full_context_exits_require_the_exact_frame_and_register_restore() {
    let interrupt = [
        0x50, 0x51, 0x52, 0x53, 0x55, 0x48, 0x8b, 0x58, 8, 0x48, 0x8b, 0x48, 16, 0x48, 0x8b, 0x50,
        24, 0x48, 0x8b, 0x70, 32, 0x48, 0x8b, 0x78, 40, 0x48, 0x8b, 0x68, 48, 0x4c, 0x8b, 0x40, 56,
        0x4c, 0x8b, 0x48, 64, 0x4c, 0x8b, 0x50, 72, 0x4c, 0x8b, 0x58, 80, 0x4c, 0x8b, 0x60, 88,
        0x4c, 0x8b, 0x68, 96, 0x4c, 0x8b, 0x70, 104, 0x4c, 0x8b, 0x78, 112, 0x48, 0x8b, 0x00, 0x48,
        0xcf,
    ];
    let system = [
        0x50, 0x51, 0x52, 0x53, 0x59, 0x41, 0x5b, 0x41, 0x5a, 0x58, 0x48, 0x8b, 0x58, 8, 0x48,
        0x8b, 0x50, 24, 0x48, 0x8b, 0x70, 32, 0x48, 0x8b, 0x78, 40, 0x48, 0x8b, 0x68, 48, 0x4c,
        0x8b, 0x40, 56, 0x4c, 0x8b, 0x48, 64, 0x4c, 0x8b, 0x60, 88, 0x4c, 0x8b, 0x68, 96, 0x4c,
        0x8b, 0x70, 104, 0x4c, 0x8b, 0x78, 112, 0x4c, 0x89, 0xd4, 0x4c, 0x8b, 0x50, 72, 0x48, 0x8b,
        0x00, 0x48, 0x0f, 0x07,
    ];
    for (exit, bytes) in [
        (FullContextExit::Interrupt, interrupt.as_slice()),
        (FullContextExit::System, system.as_slice()),
    ] {
        assert!(valid_context_exit(exit, bytes));
        for index in 0..bytes.len() {
            let mut changed = bytes.to_vec();
            changed[index] = 0x90;
            assert!(!valid_context_exit(exit, &changed), "{exit:?} at {index}");
            assert!(!valid_context_exit(exit, &bytes[..index]));
        }
    }
    assert!(!valid_context_exit(FullContextExit::Interrupt, &system));
    assert!(!valid_context_exit(FullContextExit::System, &interrupt));
}

/// The checked register block is [rax, rbx, rcx, rdx, rsi, rdi, rbp, r8..r15].
/// Require the full terminal sequence, including every slot offset and the
/// final base restore. No branch or unrelated stack operation may intervene.
fn valid_context_exit(exit: FullContextExit, mut bytes: &[u8]) -> bool {
    let interrupt = exit == FullContextExit::Interrupt;
    // IRETQ consumes five qwords. SYSRETQ stages four inputs, then pops
    // RIP, RFLAGS, user RSP and the block pointer into their working registers.
    for _ in 0..if interrupt { 5 } else { 4 } {
        match bytes {
            [0x41, 0x50..=0x57, rest @ ..] | [0x50..=0x53 | 0x55..=0x57, rest @ ..] => bytes = rest,
            _ => return false,
        }
    }
    if interrupt {
        if let Some((X86_REG_RAX, source)) = bytes.get(..3).and_then(decode_x86_mov_r64_r64) {
            if source == X86_REG_RSP {
                return false;
            }
            bytes = &bytes[3..];
        }
    } else {
        let Some(rest) = bytes.strip_prefix(&[0x59, 0x41, 0x5b, 0x41, 0x5a, 0x58]) else {
            return false;
        };
        bytes = rest;
    }
    let destinations = [
        X86_REG_RBX,
        X86_REG_RCX,
        X86_REG_RDX,
        X86_REG_RSI,
        X86_REG_RDI,
        X86_REG_RBP,
        X86_REG_R8,
        X86_REG_R9,
        X86_REG_R10,
        X86_REG_R11,
        X86_REG_R12,
        X86_REG_R13,
        X86_REG_R14,
        X86_REG_R15,
    ];
    for (slot, destination) in destinations.into_iter().enumerate() {
        if !interrupt && matches!(destination, X86_REG_RCX | X86_REG_R10 | X86_REG_R11) {
            continue;
        }
        let [
            prefix @ (0x48 | 0x4c),
            0x8b,
            addressing,
            displacement,
            rest @ ..,
        ] = bytes
        else {
            return false;
        };
        let register = ((prefix & 4) << 1) | ((addressing >> 3) & 7);
        if addressing & 0xc7 != 0x40
            || register != destination
            || usize::from(*displacement) != (slot + 1) * 8
        {
            return false;
        }
        bytes = rest;
    }
    if interrupt {
        bytes == [0x48, 0x8b, 0x00, 0x48, 0xcf]
    } else {
        // Switch to the staged RSP before restoring r10 and finally rax.
        bytes
            == [
                0x4c, 0x89, 0xd4, 0x4c, 0x8b, 0x50, 72, 0x48, 0x8b, 0x00, 0x48, 0x0f, 0x07,
            ]
    }
}

#[allow(clippy::too_many_arguments)]
/// Decodes a strict 64-bit register-to-register `mov dst, src` (`REX.W` with `0x89`/`0x8b`,
/// `mod == 0b11`, `REX.X == 0`). Rejects 32-bit moves (which zero-extend and destroy the high
/// 32 bits of a preserved 64-bit register).
fn decode_x86_mov_r64_r64(bytes: &[u8]) -> Option<(u8, u8)> {
    if bytes.len() != 3 {
        return None;
    }
    let rex = bytes[0];
    if (rex & 0xf8) != 0x48 {
        return None;
    }
    let modrm = bytes[2];
    if (modrm >> 6) != 3 {
        return None;
    }
    let reg_field = ((rex & 0x04) << 1) | ((modrm >> 3) & 7);
    let rm_field = ((rex & 0x01) << 3) | (modrm & 7);
    match bytes[1] {
        0x89 => Some((rm_field, reg_field)),
        0x8b => Some((reg_field, rm_field)),
        _ => None,
    }
}

/// Tracks fail-closed intra-`OpSpan` register-transparent callee-saved GPR preservation
/// (such as x86-64 `CpuFeatureProbe`: `mov r11, rbx; ... cpuid ...; mov rbx, r11`).
///
/// Every unsaved callee-saved GPR modified inside a single body `OpSpan` must be:
/// 1. Saved at span entry via a full 64-bit `mov volatile_gpr, callee_gpr` before any
///    internal branch or write to that register,
/// 2. Held in an unmodified volatile GPR across all intervening instructions,
/// 3. Never left dirty across any external control flow or backward branch, and
/// 4. Restored via a full 64-bit `mov callee_gpr, volatile_gpr` at or after the farthest
///    forward branch target taken while dirty, before the `OpSpan` exits.
#[derive(Default)]
struct BodySpanTempCalleeSave {
    saved_in: [Option<u8>; 16],
    dirty_mask: u16,
    first_dirty_offset: [u32; 16],
    max_dirty_branch_target: u32,
    seen_branch: bool,
    used_temp_save: bool,
    had_temp_clobber: bool,
}

impl BodySpanTempCalleeSave {
    fn first_dirty_error(&self, machine_id: u64) -> Option<NativePccError> {
        if self.dirty_mask == 0 {
            return None;
        }
        let reg = self.dirty_mask.trailing_zeros() as u8;
        Some(NativePccError::CalleeSavedRegisterClobbered {
            machine_id,
            offset: self.first_dirty_offset[usize::from(reg)],
            register: reg,
            is_vector: false,
        })
    }
}

fn finalize_x86_epilogue(
    machine_id: u64,
    offset: u32,
    committed_frame_bytes: u32,
    expected_callee_gpr: u16,
    expected_callee_vec: u32,
    epilogue_sp_delta: i64,
    epilogue_restored_gpr: u16,
    epilogue_restored_vec: u32,
) -> Result<(), NativePccError> {
    let expected_delta = i64::from(committed_frame_bytes);
    if epilogue_sp_delta != expected_delta {
        return Err(NativePccError::StackPointerUnbalanced {
            machine_id,
            offset,
            expected_delta,
            actual_delta: epilogue_sp_delta,
        });
    }
    if epilogue_restored_gpr != expected_callee_gpr || epilogue_restored_vec != expected_callee_vec
    {
        return Err(NativePccError::CalleeSavedRestoreMismatch {
            machine_id,
            offset,
            expected_gpr_mask: u32::from(expected_callee_gpr),
            actual_gpr_mask: u32::from(epilogue_restored_gpr),
            expected_vec_mask: expected_callee_vec,
            actual_vec_mask: epilogue_restored_vec,
        });
    }
    Ok(())
}

const AARCH64_CPU_PROBE_SPAN_BYTES: u32 = 352;
const AARCH64_CPU_PROBE_FRAME_BYTES: i64 = 688;
const AARCH64_CPU_PROBE_CALL_OFFSET: u32 = 144;
const AARCH64_CPU_PROBE_NAME_OFFSET: usize = 320;
const AARCH64_CPU_PROBE_SUB_SP_WORD: u32 = 0xd10a_c3ff; // sub sp, sp, #688
const AARCH64_CPU_PROBE_LR_SAVE_WORD: u32 = 0xa909_27fe; // stp x30, x9, [sp, #144]
const AARCH64_CPU_PROBE_LR_RESTORE_WORD: u32 = 0xa949_27fe; // ldp x30, x9, [sp, #144]
const AARCH64_CPU_PROBE_DARWIN_KEYS: [&[u8]; 15] = [
    b"hw.optional.neon",
    b"hw.optional.arm.FEAT_DotProd",
    b"hw.optional.arm.FEAT_PMULL",
    b"hw.optional.arm.FEAT_SHA3",
    b"hw.optional.arm.FEAT_SVE",
    b"hw.optional.arm.FEAT_LSE",
    b"hw.optional.arm.FEAT_FP16",
    b"hw.optional.arm.FEAT_RDM",
    b"hw.optional.arm.FEAT_CRC32",
    b"hw.optional.arm.FEAT_AES",
    b"hw.optional.arm.FEAT_SHA256",
    b"hw.optional.arm.FEAT_I8MM",
    b"hw.optional.arm.FEAT_CSSC",
    b"hw.optional.arm.FEAT_DIT",
    b"hw.optional.arm.FEAT_SB",
];

/// Validates the trailing inline literal pool of a hosted AArch64 CPU feature probe
/// stub (`[branch_end..352)`): zero padding through byte 320, followed by either all
/// zeros (ELF/COFF) or one exact NUL-terminated Darwin sysctl ASCII key + zeros.
fn is_valid_aarch64_cpu_probe_tail(span_bytes: &[u8], branch_end: usize) -> bool {
    if span_bytes.len() != AARCH64_CPU_PROBE_SPAN_BYTES as usize
        || branch_end > AARCH64_CPU_PROBE_NAME_OFFSET
    {
        return false;
    }
    if span_bytes[branch_end..AARCH64_CPU_PROBE_NAME_OFFSET]
        .iter()
        .any(|&byte| byte != 0)
    {
        return false;
    }
    let name_slot = &span_bytes[AARCH64_CPU_PROBE_NAME_OFFSET..];
    if name_slot.iter().all(|&byte| byte == 0) {
        return true;
    }
    AARCH64_CPU_PROBE_DARWIN_KEYS.iter().any(|key| {
        name_slot.len() > key.len()
            && name_slot.starts_with(key)
            && name_slot[key.len()..].iter().all(|&byte| byte == 0)
    })
}

/// Strictly decodes and verifies a self-contained hosted AArch64 `CpuFeatureProbe`
/// stub (`sub sp, sp, #688; ...; bl <probe>@+144; ...; add sp, sp, #688; b +end; <pool>`).
/// Returns `Some(unreachable_data_start)` only when every instruction, stack transition,
/// LR save/restore, forward jump, and inline literal byte matches the exact stub contract;
/// returns `None` to fall back to ordinary word-by-word decoding (which fails closed).
fn try_decode_aarch64_cpu_probe_span(
    span: native_pcc_witness::OpSpan,
    span_bytes: &[u8],
    span_index: usize,
    decoded_insns: &mut Vec<DecodedAarch64Record>,
) -> Option<u32> {
    if (span.flags & (OP_SPAN_FLAG_PROLOGUE | OP_SPAN_FLAG_EPILOGUE)) != 0
        || span.code_len != AARCH64_CPU_PROBE_SPAN_BYTES
        || span_bytes.len() != AARCH64_CPU_PROBE_SPAN_BYTES as usize
    {
        return None;
    }
    let first_word =
        u32::from_le_bytes([span_bytes[0], span_bytes[1], span_bytes[2], span_bytes[3]]);
    if first_word != AARCH64_CPU_PROBE_SUB_SP_WORD {
        return None;
    }

    let mut scratch: Vec<DecodedAarch64Record> =
        Vec::with_capacity(AARCH64_CPU_PROBE_NAME_OFFSET / 4);
    let mut sp_delta = 0i64;
    let mut saw_lr_save = false;
    let mut saw_lr_restore = false;
    let mut saw_call_at_144 = false;
    let mut local_offset = 0u32;

    while (local_offset as usize) < AARCH64_CPU_PROBE_NAME_OFFSET {
        let word_slice = &span_bytes[local_offset as usize..local_offset as usize + 4];
        let word = u32::from_le_bytes([word_slice[0], word_slice[1], word_slice[2], word_slice[3]]);
        let decoded = decode_aarch64_word(word_slice).ok()?;
        if word == AARCH64_CPU_PROBE_LR_SAVE_WORD && local_offset < AARCH64_CPU_PROBE_CALL_OFFSET {
            saw_lr_save = true;
        }
        if word == AARCH64_CPU_PROBE_LR_RESTORE_WORD && local_offset > AARCH64_CPU_PROBE_CALL_OFFSET
        {
            saw_lr_restore = true;
        }
        if decoded.stack_delta != 0 {
            sp_delta += i64::from(decoded.stack_delta);
            if !(-AARCH64_CPU_PROBE_FRAME_BYTES..=0).contains(&sp_delta) {
                return None;
            }
        }
        match decoded.kind {
            Aarch64InsnKind::CallRel => {
                if local_offset != AARCH64_CPU_PROBE_CALL_OFFSET
                    || saw_call_at_144
                    || !saw_lr_save
                    || sp_delta != -AARCH64_CPU_PROBE_FRAME_BYTES
                {
                    return None;
                }
                saw_call_at_144 = true;
            }
            Aarch64InsnKind::BranchRel => {
                let target = i64::from(local_offset) + i64::from(decoded.rel_branch_target?);
                if target != i64::from(AARCH64_CPU_PROBE_SPAN_BYTES)
                    || sp_delta != 0
                    || !saw_call_at_144
                    || !saw_lr_save
                    || !saw_lr_restore
                {
                    return None;
                }
                let branch_end = (local_offset + 4) as usize;
                if !is_valid_aarch64_cpu_probe_tail(span_bytes, branch_end) {
                    return None;
                }
                scratch.push(DecodedAarch64Record {
                    offset: span.code_offset + local_offset,
                    insn: decoded,
                    span_index,
                });
                decoded_insns.extend(scratch);
                return Some(span.code_offset + local_offset + 4);
            }
            Aarch64InsnKind::Return
            | Aarch64InsnKind::Trap
            | Aarch64InsnKind::BranchIndirect
            | Aarch64InsnKind::CallIndirect
            | Aarch64InsnKind::CondBranchRel => return None,
            Aarch64InsnKind::Nop
            | Aarch64InsnKind::StackAdjust { .. }
            | Aarch64InsnKind::StackProbeTouch
            | Aarch64InsnKind::SaveCalleeRegs { .. }
            | Aarch64InsnKind::RestoreCalleeRegs { .. }
            | Aarch64InsnKind::Move
            | Aarch64InsnKind::Alu
            | Aarch64InsnKind::Load
            | Aarch64InsnKind::Store
            | Aarch64InsnKind::VectorOrFloat
            | Aarch64InsnKind::SystemOrBarrier => {}
        }
        scratch.push(DecodedAarch64Record {
            offset: span.code_offset + local_offset,
            insn: decoded,
            span_index,
        });
        local_offset += 4;
    }
    None
}

struct DecodedAarch64Record {
    offset: u32,
    insn: DecodedAarch64Insn,
    span_index: usize,
}

#[allow(clippy::too_many_arguments)]
fn verify_aarch64_function(
    view: &WitnessView<'_>,
    function: &FunctionWitnessHeader,
    _abi: WitnessAbi,
    code_bytes: &[u8],
    machine_key: MachineId,
    psi_summary: &PsiMachineSummary,
    psi_index: &PsiVerificationIndex,
    scratch: &mut PccVerifyScratch,
    report: &mut VerificationReport,
) -> Result<(), NativePccError> {
    let machine_id = function.machine_id;
    let code_len = function.code_byte_count;
    let is_checked_assembly = (function.function_flags & FUNCTION_FLAG_CHECKED_ASSEMBLY) != 0;
    let is_verbatim_assembly = (function.function_flags & FUNCTION_FLAG_VERBATIM_ASSEMBLY) != 0;
    let has_adjacent_tail =
        (function.function_flags & FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH) != 0;
    if psi_summary.assembly_verbatim && !is_verbatim_assembly {
        return Err(NativePccError::VerbatimAssemblyViolation {
            machine_id,
            expected_nops: psi_summary.cpu_nop_count,
            observed_nops: 0,
            detail: "verbatim assembly machine is missing FUNCTION_FLAG_VERBATIM_ASSEMBLY",
        });
    }

    if !code_len.is_multiple_of(4) {
        return Err(NativePccError::Aarch64DecodeFailed {
            machine_id,
            offset: 0,
            error: Aarch64DecodeError::TruncatedWord,
        });
    }
    if function.red_zone_bytes != 0 {
        return Err(NativePccError::RedZoneViolation {
            machine_id,
            offset: 0,
            detail: "AArch64 fixed frames do not permit red-zone residence",
        });
    }

    let homes = &mut scratch.homes;
    homes.clear();
    homes.reserve(function.home_count as usize);
    for local_home_index in 0..(function.home_count as usize) {
        let entry = view.function_home(function, local_home_index)?;
        validate_home_entry(
            machine_id,
            code_len,
            WitnessArchitecture::Aarch64,
            entry,
            psi_summary,
        )?;
        homes.push(entry);
    }
    report.verified_homes += homes.len() as u64;

    let op_spans = &mut scratch.op_spans;
    op_spans.clear();
    op_spans.reserve(function.op_span_count as usize);
    let decoded_insns = &mut scratch.decoded_aarch64_insns;
    decoded_insns.clear();
    decoded_insns.reserve((code_len / 4) as usize);
    let verified_cpu_probe_spans = &mut scratch.verified_cpu_probe_spans;
    verified_cpu_probe_spans.clear();
    let unreachable_data_ranges = &mut scratch.unreachable_data_ranges;
    unreachable_data_ranges.clear();
    let mut cursor = 0u32;
    let mut observed_epilogues = 0u16;
    let mut observed_verbatim_nops = 0u32;

    for span_index in 0..(function.op_span_count as usize) {
        let span = view.function_op_span(function, span_index)?;
        if span.code_offset != cursor {
            return Err(NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            });
        }
        let allow_empty_tail = has_adjacent_tail
            && (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
            && span.code_len == 0
            && span_index + 1 == function.op_span_count as usize;
        let span_end = span.code_offset.checked_add(span.code_len).ok_or(
            NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            },
        )?;
        if (!allow_empty_tail && (span.code_len == 0 || !span.code_len.is_multiple_of(4)))
            || span_end > code_len
        {
            return Err(NativePccError::UncoveredOrOverlappingSpan {
                machine_id,
                expected_offset: cursor,
                span_offset: span.code_offset,
                span_len: span.code_len,
            });
        }
        let span_psi_op = if span.psi_op_id != 0 {
            Some(psi_summary.operation(span.psi_op_id).ok_or(
                NativePccError::UnknownPsiOperation {
                    machine_id,
                    psi_op_id: span.psi_op_id,
                },
            )?)
        } else {
            None
        };
        if is_verbatim_assembly
            && span_psi_op.is_some_and(|op| op.is_cpu_nop)
            && code_bytes[span.code_offset as usize..span_end as usize]
                != 0xd503_201f_u32.to_le_bytes()
        {
            return Err(NativePccError::VerbatimAssemblyViolation {
                machine_id,
                expected_nops: psi_summary.cpu_nop_count,
                observed_nops: observed_verbatim_nops,
                detail: "verbatim CpuNop span did not emit canonical 0xd503_201f word",
            });
        }
        if (span.flags & OP_SPAN_FLAG_EPILOGUE) != 0 {
            observed_epilogues = observed_epilogues.saturating_add(1);
        }
        let is_body_span = (span.flags & (OP_SPAN_FLAG_PROLOGUE | OP_SPAN_FLAG_EPILOGUE)) == 0;
        if let Some(data_start) = try_decode_aarch64_cpu_probe_span(
            span,
            &code_bytes[span.code_offset as usize..span_end as usize],
            span_index,
            decoded_insns,
        ) {
            verified_cpu_probe_spans.push(span_index);
            unreachable_data_ranges.push((data_start, span_end));
        } else {
            let mut word_offset = span.code_offset;
            while word_offset < span_end {
                let decoded =
                    decode_aarch64_word(&code_bytes[word_offset as usize..]).map_err(|error| {
                        NativePccError::Aarch64DecodeFailed {
                            machine_id,
                            offset: word_offset,
                            error,
                        }
                    })?;
                if is_body_span
                    && decoded.kind == Aarch64InsnKind::Nop
                    && code_bytes[word_offset as usize..word_offset as usize + 4]
                        == 0xd503_201f_u32.to_le_bytes()
                {
                    observed_verbatim_nops = observed_verbatim_nops.saturating_add(1);
                }
                decoded_insns.push(DecodedAarch64Record {
                    offset: word_offset,
                    insn: decoded,
                    span_index,
                });
                word_offset += 4;
            }
        }
        if (span.flags & OP_SPAN_FLAG_RETURN) != 0
            && !decoded_insns
                .last()
                .is_some_and(|record| record.insn.kind == Aarch64InsnKind::Return)
        {
            return Err(NativePccError::FallThroughFunctionEnd {
                machine_id,
                offset: decoded_insns
                    .last()
                    .map_or(span.code_offset, |record| record.offset),
            });
        }
        if (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
            && span.code_len > 0
            && !decoded_insns.last().is_some_and(|record| {
                matches!(
                    record.insn.kind,
                    Aarch64InsnKind::BranchRel | Aarch64InsnKind::BranchIndirect
                )
            })
        {
            return Err(NativePccError::FallThroughFunctionEnd {
                machine_id,
                offset: decoded_insns
                    .last()
                    .map_or(span.code_offset, |record| record.offset),
            });
        }
        cursor = span_end;
        op_spans.push(span);
    }

    if cursor != code_len {
        return Err(NativePccError::UncoveredOrOverlappingSpan {
            machine_id,
            expected_offset: cursor,
            span_offset: code_len,
            span_len: 0,
        });
    }
    if psi_summary.assembly_verbatim && observed_verbatim_nops < psi_summary.cpu_nop_count {
        return Err(NativePccError::VerbatimAssemblyViolation {
            machine_id,
            expected_nops: psi_summary.cpu_nop_count,
            observed_nops: observed_verbatim_nops,
            detail: "verbatim assembly function lost authored CpuNop instructions",
        });
    }
    if observed_epilogues != function.epilogue_count {
        return Err(NativePccError::EpilogueInvariantViolation {
            machine_id,
            offset: 0,
            detail: "observed epilogue span count differs from header epilogue_count",
        });
    }

    report.verified_op_spans += op_spans.len() as u64;
    report.verified_instructions += decoded_insns.len() as u64;

    // Control must never fall off the end of a function unless the witness declares an
    // elided adjacent tail call into the immediately following function.
    let ends_in_transfer = decoded_insns.last().is_some_and(|record| {
        matches!(
            record.insn.kind,
            Aarch64InsnKind::Return
                | Aarch64InsnKind::BranchRel
                | Aarch64InsnKind::BranchIndirect
                | Aarch64InsnKind::Trap
                | Aarch64InsnKind::CallRel
                | Aarch64InsnKind::CallIndirect
                | Aarch64InsnKind::SystemOrBarrier
        )
    });
    if !ends_in_transfer && !has_adjacent_tail {
        return Err(NativePccError::FallThroughFunctionEnd {
            machine_id,
            offset: decoded_insns.last().map_or(0, |record| record.offset),
        });
    }

    if function.prologue_len > 0 {
        let first_span = op_spans
            .first()
            .ok_or(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "non-zero prologue_len with no OpSpans",
            })?;
        if (first_span.flags & OP_SPAN_FLAG_PROLOGUE) == 0
            || first_span.code_len != function.prologue_len
        {
            return Err(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "first OpSpan does not match declared prologue_len",
            });
        }
    }

    // AArch64 prologue / epilogue frame & callee-saved invariants.
    let mut prologue_sp_delta = 0i64;
    let mut prologue_saved_gpr = 0u32;
    let mut prologue_saved_vec = 0u32;
    let mut prologue_probe_touches = 0u32;
    // Compiler-emitted AArch64 DIT prologue state machine:
    // 0 = no DIT prologue, 1 = `mrs x9, DIT`, 2 = `msr DIT, #1`, 3 = `sb` (synchronized).
    let mut prologue_dit_stage = 0u8;
    let emitted_psi_ops = &mut scratch.emitted_psi_ops;
    emitted_psi_ops.clear();
    emitted_psi_ops.reserve(psi_summary.operations.len());
    let mut current_epi_span: Option<usize> = None;
    let mut epi_sp_delta = 0i64;
    let mut epi_restored_gpr = 0u32;
    let mut epi_restored_vec = 0u32;
    let mut epi_dit_restored = false;
    let mut current_body_span: Option<usize> = None;
    let mut body_span_sp_delta = 0i64;

    let read_word = |offset: u32| -> Option<u32> {
        let start = offset as usize;
        let bytes = code_bytes.get(start..start + 4)?;
        Some(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
    };

    for record in decoded_insns.iter() {
        let span = op_spans[record.span_index];
        let insn = record.insn;
        if let Some(prev_body_span) = current_body_span
            && prev_body_span != record.span_index
        {
            if body_span_sp_delta != 0 {
                return Err(NativePccError::StackPointerUnbalanced {
                    machine_id,
                    offset: op_spans[prev_body_span].code_offset,
                    expected_delta: 0,
                    actual_delta: body_span_sp_delta,
                });
            }
            current_body_span = None;
            body_span_sp_delta = 0;
        }
        if let Some(prev_epi) = current_epi_span
            && prev_epi != record.span_index
        {
            if !is_checked_assembly {
                if epi_sp_delta != i64::from(function.committed_frame_bytes) {
                    return Err(NativePccError::StackPointerUnbalanced {
                        machine_id,
                        offset: op_spans[prev_epi].code_offset,
                        expected_delta: i64::from(function.committed_frame_bytes),
                        actual_delta: epi_sp_delta,
                    });
                }
                if epi_restored_gpr != function.callee_saved_gpr_mask
                    || epi_restored_vec != function.callee_saved_vec_mask
                {
                    return Err(NativePccError::CalleeSavedRestoreMismatch {
                        machine_id,
                        offset: op_spans[prev_epi].code_offset,
                        expected_gpr_mask: function.callee_saved_gpr_mask,
                        actual_gpr_mask: epi_restored_gpr,
                        expected_vec_mask: function.callee_saved_vec_mask,
                        actual_vec_mask: epi_restored_vec,
                    });
                }
                if (prologue_dit_stage == 3) != epi_dit_restored {
                    return Err(NativePccError::EpilogueInvariantViolation {
                        machine_id,
                        offset: op_spans[prev_epi].code_offset,
                        detail: "AArch64 epilogue DIT restoration does not match prologue DIT entry",
                    });
                }
            }
            current_epi_span = None;
        }

        if (span.flags & OP_SPAN_FLAG_PROLOGUE) != 0 {
            prologue_sp_delta += i64::from(insn.stack_delta);
            match insn.kind {
                Aarch64InsnKind::SaveCalleeRegs { gpr_mask, vec_mask } => {
                    if prologue_dit_stage == 1
                        && gpr_mask == crate::aarch64_decode::xreg_bit(9)
                        && vec_mask == 0
                    {
                        // `str x9, [sp, #dit_slot]` saving incoming PSTATE.DIT.
                    } else {
                        prologue_saved_gpr |= gpr_mask;
                        prologue_saved_vec |= vec_mask;
                    }
                }
                Aarch64InsnKind::StackProbeTouch => {
                    prologue_probe_touches = prologue_probe_touches.saturating_add(1);
                }
                Aarch64InsnKind::StackAdjust { .. }
                | Aarch64InsnKind::Alu
                | Aarch64InsnKind::Nop
                | Aarch64InsnKind::Store
                | Aarch64InsnKind::VectorOrFloat
                | Aarch64InsnKind::Move => {}
                Aarch64InsnKind::SystemOrBarrier => {
                    let timing_op = read_word(record.offset)
                        .and_then(crate::aarch64_decode::decode_aarch64_timing_state_op);
                    match (prologue_dit_stage, timing_op) {
                        (
                            0,
                            Some(crate::aarch64_decode::Aarch64TimingStateOp::ReadDit { rt: 9 }),
                        ) => {
                            prologue_dit_stage = 1;
                        }
                        (1, Some(crate::aarch64_decode::Aarch64TimingStateOp::EnableDitImm1)) => {
                            prologue_dit_stage = 2;
                        }
                        (
                            2,
                            Some(crate::aarch64_decode::Aarch64TimingStateOp::SpeculationBarrier),
                        ) => {
                            prologue_dit_stage = 3;
                        }
                        _ => {
                            return Err(NativePccError::PrologueInvariantViolation {
                                machine_id,
                                detail: "illegal system or timing-state instruction inside AArch64 prologue",
                            });
                        }
                    }
                }
                Aarch64InsnKind::Trap
                | Aarch64InsnKind::RestoreCalleeRegs { .. }
                | Aarch64InsnKind::Load
                | Aarch64InsnKind::BranchRel
                | Aarch64InsnKind::CondBranchRel
                | Aarch64InsnKind::BranchIndirect
                | Aarch64InsnKind::CallRel
                | Aarch64InsnKind::CallIndirect
                | Aarch64InsnKind::Return => {
                    return Err(NativePccError::PrologueInvariantViolation {
                        machine_id,
                        detail: "illegal instruction kind inside AArch64 prologue",
                    });
                }
            }
            continue;
        }

        if !is_checked_assembly && prologue_dit_stage != 0 && prologue_dit_stage != 3 {
            return Err(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "AArch64 prologue entered DIT without completing `mrs`/`msr DIT, #1`/`sb` sequence",
            });
        }

        if (span.flags & OP_SPAN_FLAG_EPILOGUE) != 0 {
            if current_epi_span.is_none() {
                current_epi_span = Some(record.span_index);
                epi_sp_delta = 0;
                epi_restored_gpr = 0;
                epi_restored_vec = 0;
                epi_dit_restored = false;
            }
            epi_sp_delta += i64::from(insn.stack_delta);
            match insn.kind {
                Aarch64InsnKind::RestoreCalleeRegs { gpr_mask, vec_mask } => {
                    if prologue_dit_stage == 3
                        && !epi_dit_restored
                        && gpr_mask == crate::aarch64_decode::xreg_bit(9)
                        && vec_mask == 0
                    {
                        // `ldr x9, [sp, #dit_slot]` reloading saved PSTATE.DIT.
                    } else {
                        epi_restored_gpr |= gpr_mask;
                        epi_restored_vec |= vec_mask;
                    }
                }
                Aarch64InsnKind::SystemOrBarrier => {
                    let timing_op = read_word(record.offset)
                        .and_then(crate::aarch64_decode::decode_aarch64_timing_state_op);
                    match timing_op {
                        Some(crate::aarch64_decode::Aarch64TimingStateOp::RestoreDit { rt: 9 })
                            if prologue_dit_stage == 3 && !epi_dit_restored =>
                        {
                            epi_dit_restored = true;
                        }
                        Some(_) => {
                            return Err(NativePccError::EpilogueInvariantViolation {
                                machine_id,
                                offset: record.offset,
                                detail: "illegal timing-state instruction inside AArch64 epilogue",
                            });
                        }
                        None => {}
                    }
                }
                Aarch64InsnKind::Nop
                | Aarch64InsnKind::Trap
                | Aarch64InsnKind::StackAdjust { .. }
                | Aarch64InsnKind::StackProbeTouch
                | Aarch64InsnKind::SaveCalleeRegs { .. }
                | Aarch64InsnKind::Move
                | Aarch64InsnKind::Alu
                | Aarch64InsnKind::Load
                | Aarch64InsnKind::Store
                | Aarch64InsnKind::VectorOrFloat
                | Aarch64InsnKind::BranchRel
                | Aarch64InsnKind::CondBranchRel
                | Aarch64InsnKind::BranchIndirect
                | Aarch64InsnKind::CallRel
                | Aarch64InsnKind::CallIndirect
                | Aarch64InsnKind::Return => {}
            }
            continue;
        }

        if !is_checked_assembly {
            if current_body_span != Some(record.span_index) {
                current_body_span = Some(record.span_index);
                body_span_sp_delta = 0;
            }
            let is_control_flow = matches!(
                insn.kind,
                Aarch64InsnKind::BranchRel
                    | Aarch64InsnKind::BranchIndirect
                    | Aarch64InsnKind::CondBranchRel
                    | Aarch64InsnKind::CallRel
                    | Aarch64InsnKind::CallIndirect
                    | Aarch64InsnKind::Return
                    | Aarch64InsnKind::Trap
            );
            let is_verified_cpu_probe_call = insn.kind == Aarch64InsnKind::CallRel
                && record.offset == span.code_offset + AARCH64_CPU_PROBE_CALL_OFFSET
                && body_span_sp_delta == -AARCH64_CPU_PROBE_FRAME_BYTES
                && verified_cpu_probe_spans
                    .binary_search(&record.span_index)
                    .is_ok();
            if is_control_flow && body_span_sp_delta != 0 && !is_verified_cpu_probe_call {
                return Err(NativePccError::StackPointerUnbalanced {
                    machine_id,
                    offset: record.offset,
                    expected_delta: 0,
                    actual_delta: body_span_sp_delta,
                });
            }
            if insn.stack_delta != 0 {
                if is_control_flow {
                    return Err(NativePccError::StackPointerUnbalanced {
                        machine_id,
                        offset: record.offset,
                        expected_delta: 0,
                        actual_delta: i64::from(insn.stack_delta),
                    });
                }
                body_span_sp_delta += i64::from(insn.stack_delta);
                if body_span_sp_delta > 0 {
                    return Err(NativePccError::StackPointerUnbalanced {
                        machine_id,
                        offset: record.offset,
                        expected_delta: 0,
                        actual_delta: body_span_sp_delta,
                    });
                }
            }
        }

        if insn.kind == Aarch64InsnKind::SystemOrBarrier
            && let Some(word) = read_word(record.offset)
            && crate::aarch64_decode::decode_aarch64_timing_state_op(word)
                == Some(crate::aarch64_decode::Aarch64TimingStateOp::ClearDitImm0)
        {
            return Err(NativePccError::Aarch64DecodeFailed {
                machine_id,
                offset: record.offset,
                error: Aarch64DecodeError::UnknownEncoding(word),
            });
        }

        // Branch target checks for intra-function AArch64 branches.
        if matches!(
            insn.kind,
            Aarch64InsnKind::BranchRel | Aarch64InsnKind::CondBranchRel
        ) && let Some(rel) = insn.rel_branch_target
        {
            let is_tail = (span.flags & OP_SPAN_FLAG_TAIL_CALL) != 0
                && insn.kind == Aarch64InsnKind::BranchRel;
            if !is_tail {
                let target = i64::from(record.offset) + i64::from(rel);
                let hits_unreachable_data = unreachable_data_ranges
                    .iter()
                    .any(|&(start, end)| target >= i64::from(start) && target < i64::from(end));
                if target < 0
                    || target >= i64::from(code_len)
                    || target % 4 != 0
                    || hits_unreachable_data
                {
                    return Err(NativePccError::InvalidBranchTarget {
                        machine_id,
                        offset: record.offset,
                        target_offset: target,
                    });
                }
            }
        }

        if span.psi_op_id != 0 {
            emitted_psi_ops.push(span.psi_op_id);
        }
    }
    emitted_psi_ops.sort_unstable();
    emitted_psi_ops.dedup();

    if let Some(prev_body_span) = current_body_span
        && body_span_sp_delta != 0
    {
        return Err(NativePccError::StackPointerUnbalanced {
            machine_id,
            offset: op_spans[prev_body_span].code_offset,
            expected_delta: 0,
            actual_delta: body_span_sp_delta,
        });
    }

    if !is_checked_assembly {
        if prologue_dit_stage != 0 && prologue_dit_stage != 3 {
            return Err(NativePccError::PrologueInvariantViolation {
                machine_id,
                detail: "AArch64 prologue entered DIT without completing `mrs`/`msr DIT, #1`/`sb` sequence",
            });
        }
        if let Some(prev_epi) = current_epi_span
            && (prologue_dit_stage == 3) != epi_dit_restored
        {
            return Err(NativePccError::EpilogueInvariantViolation {
                machine_id,
                offset: op_spans[prev_epi].code_offset,
                detail: "AArch64 epilogue DIT restoration does not match prologue DIT entry",
            });
        }
        if prologue_sp_delta != -i64::from(function.committed_frame_bytes) {
            return Err(NativePccError::StackPointerUnbalanced {
                machine_id,
                offset: function.prologue_len,
                expected_delta: -i64::from(function.committed_frame_bytes),
                actual_delta: prologue_sp_delta,
            });
        }
        if prologue_saved_gpr != function.callee_saved_gpr_mask
            || prologue_saved_vec != function.callee_saved_vec_mask
        {
            return Err(NativePccError::CalleeSavedRestoreMismatch {
                machine_id,
                offset: 0,
                expected_gpr_mask: function.callee_saved_gpr_mask,
                actual_gpr_mask: prologue_saved_gpr,
                expected_vec_mask: function.callee_saved_vec_mask,
                actual_vec_mask: prologue_saved_vec,
            });
        }
        if function.stack_probe_touches > 0 && prologue_probe_touches < function.stack_probe_touches
        {
            return Err(NativePccError::StackProbeMissing {
                machine_id,
                required_touches: function.stack_probe_touches,
                observed_touches: prologue_probe_touches,
            });
        }
    }

    verify_function_obligations(
        view,
        function,
        machine_key,
        psi_summary,
        psi_index,
        emitted_psi_ops,
        |trap_offset| {
            if !trap_offset.is_multiple_of(4) {
                return Err("AArch64 trap offset is not 4-byte aligned");
            }
            let Ok(position) =
                decoded_insns.binary_search_by_key(&trap_offset, |entry| entry.offset)
            else {
                return Err("trap offset out of bounds");
            };
            if decoded_insns[position].insn.kind != Aarch64InsnKind::Trap {
                return Err("instruction at trap offset is not AArch64 brk trap");
            }
            Ok(())
        },
        || {
            decoded_insns
                .iter()
                .any(|entry| entry.insn.kind == Aarch64InsnKind::CondBranchRel)
        },
        &mut scratch.obligations,
        report,
    )?;

    Ok(())
}

fn validate_home_entry(
    machine_id: u64,
    code_len: u32,
    architecture: WitnessArchitecture,
    entry: HomeEntry,
    psi_summary: &PsiMachineSummary,
) -> Result<(), NativePccError> {
    if !psi_summary.has_value(entry.psi_value_id) {
        return Err(NativePccError::UnknownPsiValue {
            machine_id,
            psi_value_id: entry.psi_value_id,
        });
    }
    if entry.live_start > entry.live_end || entry.live_end > code_len {
        return Err(NativePccError::InvalidHomeRange {
            machine_id,
            psi_value_id: entry.psi_value_id,
            live_start: entry.live_start,
            live_end: entry.live_end,
            code_len,
        });
    }
    let reg_valid = match (architecture, entry.home_kind) {
        (WitnessArchitecture::X86_64, HomeKind::Gpr) => entry.reg_or_slot < 16,
        (WitnessArchitecture::X86_64, HomeKind::Vector) => entry.reg_or_slot < 32,
        (WitnessArchitecture::Aarch64, HomeKind::Gpr) => entry.reg_or_slot < 31,
        (WitnessArchitecture::Aarch64, HomeKind::Vector) => entry.reg_or_slot < 32,
        (_, HomeKind::StackSlotBytes | HomeKind::StackSlotScaled8 | HomeKind::ConstantFolded) => {
            true
        }
    };
    if !reg_valid {
        return Err(NativePccError::InvalidHomeRegister {
            machine_id,
            psi_value_id: entry.psi_value_id,
            home_kind: entry.home_kind,
            reg_or_slot: entry.reg_or_slot,
        });
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_function_obligations(
    view: &WitnessView<'_>,
    function: &FunctionWitnessHeader,
    machine_key: MachineId,
    psi_summary: &PsiMachineSummary,
    psi_index: &PsiVerificationIndex,
    emitted_psi_ops: &[u32],
    check_trap_at: impl Fn(u32) -> Result<(), &'static str>,
    has_cond_branch: impl Fn() -> bool,
    scratch: &mut ObligationScratch,
    report: &mut VerificationReport,
) -> Result<(), NativePccError> {
    let machine_id = function.machine_id;
    let backed_local_obligations = &mut scratch.backed_local_obligations;
    backed_local_obligations.clear();
    backed_local_obligations.reserve(function.obligation_count as usize);
    let backed_trap_ops = &mut scratch.backed_trap_ops;
    backed_trap_ops.clear();

    for local_index in 0..(function.obligation_count as usize) {
        let entry: ObligationEntry = view.function_obligation(function, local_index)?;
        let owner_raw = if entry.owner_machine_id == 0 {
            machine_id
        } else {
            if (entry.flags & OBLIGATION_FLAG_INLINED) == 0 {
                return Err(NativePccError::ObligationUnknownInPsi {
                    machine_id,
                    owner_machine_id: u64::from(entry.owner_machine_id),
                    obligation_id: entry.obligation_id,
                });
            }
            u64::from(entry.owner_machine_id)
        };
        let owner_machine_id =
            MachineId::new(owner_raw).ok_or(NativePccError::ObligationUnknownInPsi {
                machine_id,
                owner_machine_id: owner_raw,
                obligation_id: entry.obligation_id,
            })?;

        match entry.kind {
            ObligationKind::PsiSection6Certificate => {
                let obligation_id = ObligationId::new(u64::from(entry.obligation_id)).ok_or(
                    NativePccError::ObligationUnknownInPsi {
                        machine_id,
                        owner_machine_id: owner_raw,
                        obligation_id: entry.obligation_id,
                    },
                )?;
                let verified = psi_index
                    .verify_certificate(owner_machine_id, obligation_id, entry.cert_or_trap_offset)
                    .map_err(|_| NativePccError::ObligationCertificateMissingOrInvalid {
                        machine_id,
                        owner_machine_id: owner_raw,
                        obligation_id: entry.obligation_id,
                        cert_index: entry.cert_or_trap_offset,
                    })?;
                if !verified {
                    return Err(NativePccError::ObligationCertificateMissingOrInvalid {
                        machine_id,
                        owner_machine_id: owner_raw,
                        obligation_id: entry.obligation_id,
                        cert_index: entry.cert_or_trap_offset,
                    });
                }
                report.verified_certificates += 1;
            }
            ObligationKind::HardwareTrap => {
                if let Err(detail) = check_trap_at(entry.cert_or_trap_offset) {
                    return Err(NativePccError::ObligationTrapMissingOrMisaligned {
                        machine_id,
                        obligation_id: entry.obligation_id,
                        trap_offset: entry.cert_or_trap_offset,
                        detail,
                    });
                }
                if (entry.flags & OBLIGATION_FLAG_DOMINATING_BRANCH) != 0 && !has_cond_branch() {
                    return Err(NativePccError::ObligationTrapMissingOrMisaligned {
                        machine_id,
                        obligation_id: entry.obligation_id,
                        trap_offset: entry.cert_or_trap_offset,
                        detail: "dominating branch flag set without any conditional branch in function",
                    });
                }
                if entry.psi_op_id != 0 {
                    backed_trap_ops.push(entry.psi_op_id);
                }
                report.verified_traps += 1;
            }
            ObligationKind::CheckedPsiStaticDischarge => {
                // Must exist on an actual operation/terminator in `owner_machine_id` inside `.psi`.
                let exists_in_owner = if owner_raw == machine_id {
                    psi_summary.has_obligation(entry.obligation_id)
                } else {
                    psi_index
                        .machine(owner_machine_id)
                        .is_some_and(|owner_summary| {
                            owner_summary.has_obligation(entry.obligation_id)
                        })
                };
                if !exists_in_owner {
                    return Err(NativePccError::ObligationUnknownInPsi {
                        machine_id,
                        owner_machine_id: owner_raw,
                        obligation_id: entry.obligation_id,
                    });
                }
                // If an intact Section 6 / PSIOEVD seal exists for this obligation, verify it too
                // (never silently bypass a corrupted certificate).
                if let Some(obligation_id) = ObligationId::new(u64::from(entry.obligation_id))
                    && psi_index.has_any_seals_for_machine(owner_machine_id)
                {
                    let _ = psi_index
                        .verify_certificate(owner_machine_id, obligation_id, u32::MAX)
                        .map_err(|_| NativePccError::ObligationCertificateMissingOrInvalid {
                            machine_id,
                            owner_machine_id: owner_raw,
                            obligation_id: entry.obligation_id,
                            cert_index: u32::MAX,
                        })?;
                }
            }
        }

        if owner_raw == machine_id {
            backed_local_obligations.push(entry.obligation_id);
        }
        report.verified_obligations += 1;
    }

    backed_local_obligations.sort_unstable();
    backed_local_obligations.dedup();
    backed_trap_ops.sort_unstable();
    backed_trap_ops.dedup();

    // Completeness: every runtime-trapping op emitted in this function's OpSpans MUST have
    // a verified hardware trap entry in ObligationMap. Static safety obligations of emitted
    // ops are discharged by the checked `.psi` publication itself (the lowered-form checker
    // is the only verdict); when the witness carries no row for one, the verifier still
    // fails closed on any damaged Section 6 / `PSIOEVD\0` seal covering that obligation.
    for psi_op_id in emitted_psi_ops {
        let psi_op =
            psi_summary
                .operation(*psi_op_id)
                .ok_or(NativePccError::UnknownPsiOperation {
                    machine_id,
                    psi_op_id: *psi_op_id,
                })?;
        for obligation in psi_summary.operation_obligations(psi_op) {
            if let Ok(obl_u32) = u32::try_from(obligation.get()) {
                let is_backed = backed_local_obligations.binary_search(&obl_u32).is_ok();
                if !is_backed {
                    psi_index
                        .verify_certificate(machine_key, *obligation, u32::MAX)
                        .map_err(|_| NativePccError::ObligationCertificateMissingOrInvalid {
                            machine_id,
                            owner_machine_id: machine_id,
                            obligation_id: obl_u32,
                            cert_index: u32::MAX,
                        })?;
                    report.verified_obligations += 1;
                }
            }
        }
        if psi_op.requires_runtime_trap {
            let has_trap_entry = backed_trap_ops.binary_search(psi_op_id).is_ok();
            if !has_trap_entry {
                return Err(NativePccError::UnbackedPsiObligation {
                    machine_id,
                    psi_op_id: *psi_op_id,
                    obligation_id: 0,
                });
            }
        }
    }

    Ok(())
}
