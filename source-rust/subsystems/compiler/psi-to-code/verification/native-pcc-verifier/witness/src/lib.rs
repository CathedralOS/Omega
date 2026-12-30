//! Flat POD wire format (`PSINWIT\0`) for end-to-end native Proof-Carrying Code.
//!
//! This crate has zero dependencies on compiler lowering, selection, optimization,
//! register allocation, or target ISA internals. Both the untrusted backend emitter
//! (`psi-to-code`) and the trusted standalone verifier (`native-pcc-verifier`) share
//! only this compact POD schema:
//!   - `FunctionWitnessHeader`: per-function bounds, ABI frame summary, and table slices
//!   - `OpSpan`: `(psi_op_id, code_offset, code_len, flags)` machine-byte to Psi-op map
//!   - `HomeEntry`: `(psi_value_id, home_kind, home_flags, reg_or_slot, live_start, live_end)`
//!   - `ObligationEntry`: `(obligation_id, kind, flags, owner_machine_id, cert_or_trap_offset, psi_op_id)`
//!
//! Every `PSINWIT\0` blob ends with a domain-separated 32-byte BLAKE3 commitment over
//! all preceding bytes and binds both the checked `.psi` `TerminalPsiIdentity` and the
//! emitted `.text` digest. Decoding is zero-copy over borrowed `&[u8]` with zero heap
//! trees and fails closed on any truncation, trailing byte, reserved bit, unknown tag,
//! or non-contiguous table slice.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use arena::Arena;
use wire::crypto::blake3;
use wire::cursor::Cursor;

pub const WITNESS_MAGIC: &[u8; 8] = b"PSINWIT\0";
pub const WITNESS_REVISION: u32 = 1;
pub const WITNESS_COMMITMENT_DOMAIN: &[u8] = b"omega.native-pcc-witness.commitment.v1\0";
pub const WITNESS_TEXT_DIGEST_DOMAIN: &[u8] = b"omega.native-pcc-witness.text.v1\0";

pub const HEADER_BYTES: usize = 100;
pub const FUNCTION_HEADER_BYTES: usize = 68;
pub const OP_SPAN_BYTES: usize = 16;
pub const HOME_ENTRY_BYTES: usize = 16;
pub const OBLIGATION_ENTRY_BYTES: usize = 20;
pub const COMMITMENT_BYTES: usize = 32;

pub const TEXT_DIGEST_OFFSET: usize = 52;
pub const TEXT_DIGEST_END: usize = TEXT_DIGEST_OFFSET + 32;

pub const FUNCTION_FLAG_CONTAINS_CALL: u16 = 1 << 0;
pub const FUNCTION_FLAG_CHECKED_ASSEMBLY: u16 = 1 << 1;
pub const FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH: u16 = 1 << 2;
pub const FUNCTION_FLAG_VERBATIM_ASSEMBLY: u16 = 1 << 3;
pub const FUNCTION_FLAG_KNOWN_MASK: u16 = FUNCTION_FLAG_CONTAINS_CALL
    | FUNCTION_FLAG_CHECKED_ASSEMBLY
    | FUNCTION_FLAG_ADJACENT_TAIL_FALLTHROUGH
    | FUNCTION_FLAG_VERBATIM_ASSEMBLY;

pub const OP_SPAN_FLAG_PROLOGUE: u16 = 1 << 0;
pub const OP_SPAN_FLAG_EPILOGUE: u16 = 1 << 1;
pub const OP_SPAN_FLAG_BODY_OP: u16 = 1 << 2;
pub const OP_SPAN_FLAG_CONTROL: u16 = 1 << 3;
pub const OP_SPAN_FLAG_CALL: u16 = 1 << 4;
pub const OP_SPAN_FLAG_TRAP: u16 = 1 << 5;
pub const OP_SPAN_FLAG_RETURN: u16 = 1 << 6;
pub const OP_SPAN_FLAG_SPILL_OR_COPY: u16 = 1 << 7;
pub const OP_SPAN_FLAG_TAIL_CALL: u16 = 1 << 8;
pub const OP_SPAN_FLAG_EXTERNAL_FIXUP: u16 = 1 << 9;
pub const OP_SPAN_FLAG_KNOWN_MASK: u16 = OP_SPAN_FLAG_PROLOGUE
    | OP_SPAN_FLAG_EPILOGUE
    | OP_SPAN_FLAG_BODY_OP
    | OP_SPAN_FLAG_CONTROL
    | OP_SPAN_FLAG_CALL
    | OP_SPAN_FLAG_TRAP
    | OP_SPAN_FLAG_RETURN
    | OP_SPAN_FLAG_SPILL_OR_COPY
    | OP_SPAN_FLAG_TAIL_CALL
    | OP_SPAN_FLAG_EXTERNAL_FIXUP;

pub const HOME_FLAG_ENTRY_PARAM: u8 = 1 << 0;
pub const HOME_FLAG_BLOCK_PARAM: u8 = 1 << 1;
pub const HOME_FLAG_OP_RESULT: u8 = 1 << 2;
pub const HOME_FLAG_SPILLED: u8 = 1 << 3;
pub const HOME_FLAG_KNOWN_MASK: u8 =
    HOME_FLAG_ENTRY_PARAM | HOME_FLAG_BLOCK_PARAM | HOME_FLAG_OP_RESULT | HOME_FLAG_SPILLED;

pub const OBLIGATION_FLAG_INLINED: u8 = 1 << 0;
pub const OBLIGATION_FLAG_DOMINATING_BRANCH: u8 = 1 << 1;
pub const OBLIGATION_FLAG_KNOWN_MASK: u8 =
    OBLIGATION_FLAG_INLINED | OBLIGATION_FLAG_DOMINATING_BRANCH;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WitnessArchitecture {
    X86_64 = 1,
    Aarch64 = 2,
}

impl WitnessArchitecture {
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
        }
    }

    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::X86_64),
            2 => Some(Self::Aarch64),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WitnessAbi {
    SystemVAmd64 = 1,
    MicrosoftX64 = 2,
    Aapcs64 = 3,
    DarwinAapcs64 = 4,
}

impl WitnessAbi {
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::SystemVAmd64 => 1,
            Self::MicrosoftX64 => 2,
            Self::Aapcs64 => 3,
            Self::DarwinAapcs64 => 4,
        }
    }

    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::SystemVAmd64),
            2 => Some(Self::MicrosoftX64),
            3 => Some(Self::Aapcs64),
            4 => Some(Self::DarwinAapcs64),
            _ => None,
        }
    }

    pub const fn matches_architecture(self, architecture: WitnessArchitecture) -> bool {
        match (self, architecture) {
            (Self::SystemVAmd64 | Self::MicrosoftX64, WitnessArchitecture::X86_64) => true,
            (Self::Aapcs64 | Self::DarwinAapcs64, WitnessArchitecture::Aarch64) => true,
            (Self::SystemVAmd64 | Self::MicrosoftX64, WitnessArchitecture::Aarch64)
            | (Self::Aapcs64 | Self::DarwinAapcs64, WitnessArchitecture::X86_64) => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum HomeKind {
    Gpr = 1,
    Vector = 2,
    StackSlotBytes = 3,
    StackSlotScaled8 = 4,
    ConstantFolded = 5,
}

impl HomeKind {
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::Gpr => 1,
            Self::Vector => 2,
            Self::StackSlotBytes => 3,
            Self::StackSlotScaled8 => 4,
            Self::ConstantFolded => 5,
        }
    }

    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Gpr),
            2 => Some(Self::Vector),
            3 => Some(Self::StackSlotBytes),
            4 => Some(Self::StackSlotScaled8),
            5 => Some(Self::ConstantFolded),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ObligationKind {
    PsiSection6Certificate = 1,
    HardwareTrap = 2,
    CheckedPsiStaticDischarge = 3,
}

impl ObligationKind {
    pub const fn as_u8(self) -> u8 {
        match self {
            Self::PsiSection6Certificate => 1,
            Self::HardwareTrap => 2,
            Self::CheckedPsiStaticDischarge => 3,
        }
    }

    pub const fn from_u8(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::PsiSection6Certificate),
            2 => Some(Self::HardwareTrap),
            3 => Some(Self::CheckedPsiStaticDischarge),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WitnessHeader {
    pub revision: u32,
    pub architecture: WitnessArchitecture,
    pub abi: WitnessAbi,
    pub psi_vocabulary_marker: u16,
    pub psi_fingerprint: [u8; 32],
    pub text_digest: [u8; 32],
    pub function_count: u32,
    pub total_op_spans: u32,
    pub total_home_entries: u32,
    pub total_obligation_entries: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionWitnessHeader {
    pub machine_id: u64,
    pub section_offset: u32,
    pub code_byte_count: u32,
    pub prologue_len: u32,
    pub epilogue_count: u16,
    pub committed_frame_bytes: u32,
    pub red_zone_bytes: u16,
    pub stack_probe_touches: u32,
    pub callee_saved_gpr_mask: u32,
    pub callee_saved_vec_mask: u32,
    pub function_flags: u16,
    pub op_span_start: u32,
    pub op_span_count: u32,
    pub home_start: u32,
    pub home_count: u32,
    pub obligation_start: u32,
    pub obligation_count: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionWitnessDescriptor {
    pub machine_id: u64,
    pub section_offset: u32,
    pub code_byte_count: u32,
    pub prologue_len: u32,
    pub epilogue_count: u16,
    pub committed_frame_bytes: u32,
    pub red_zone_bytes: u16,
    pub stack_probe_touches: u32,
    pub callee_saved_gpr_mask: u32,
    pub callee_saved_vec_mask: u32,
    pub function_flags: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpSpan {
    pub psi_op_id: u32,
    pub code_offset: u32,
    pub code_len: u32,
    pub flags: u16,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HomeEntry {
    pub psi_value_id: u32,
    pub home_kind: HomeKind,
    pub home_flags: u8,
    pub reg_or_slot: u16,
    pub live_start: u32,
    pub live_end: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObligationEntry {
    pub obligation_id: u32,
    pub kind: ObligationKind,
    pub flags: u8,
    pub owner_machine_id: u32,
    pub cert_or_trap_offset: u32,
    pub psi_op_id: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WitnessCodecError {
    Truncated,
    InvalidMagic,
    UnsupportedRevision(u32),
    UnknownArchitecture(u8),
    UnknownAbi(u8),
    ArchitectureAbiMismatch,
    NonZeroReservedField,
    UnknownFlagBits,
    UnknownHomeKind(u8),
    UnknownObligationKind(u8),
    CommitmentMismatch,
    LengthMismatch,
    TableRangeMismatch,
    CountOverflow,
}

impl std::fmt::Display for WitnessCodecError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "PSINWIT witness codec error: {self:?}")
    }
}

impl std::error::Error for WitnessCodecError {}

/// Zero-dependency parallel work dispatcher supplied by the caller so the
/// trusted witness codec and standalone PCC verifier stay TCB #2 pure while
/// reusing the caller's existing worker pool without spawning OS threads.
pub trait ParallelExecutor: Sync {
    fn workers(&self) -> usize;

    fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
        &self,
        items: &mut [Item],
        run: Run,
    );
}

/// Default single-threaded executor for standalone callers and tests.
#[derive(Debug, Clone, Copy, Default)]
pub struct SerialExecutor;

impl ParallelExecutor for SerialExecutor {
    fn workers(&self) -> usize {
        1
    }

    fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
        &self,
        items: &mut [Item],
        run: Run,
    ) {
        for (index, item) in items.iter_mut().enumerate() {
            run(index, item);
        }
    }
}

const BLAKE3_CHUNK_BYTES: usize = 1024;
const MIN_PARALLEL_CHUNKS: usize = 64;

fn hash_domain_prefixed_with<Executor: ParallelExecutor>(
    domain: &[u8],
    payload: &[u8],
    executor: &Executor,
) -> [u8; 32] {
    let prefix_len = domain.len() + 8;
    debug_assert!(prefix_len < BLAKE3_CHUNK_BYTES);
    let first_chunk_payload = BLAKE3_CHUNK_BYTES - prefix_len;
    let worker_count = executor.workers();
    if worker_count <= 1 || payload.len() <= first_chunk_payload {
        let mut hasher = blake3::Hasher::new();
        hasher.update(domain);
        hasher.update(&(payload.len() as u64).to_le_bytes());
        hasher.update(payload);
        return *hasher.finalize().as_bytes();
    }
    let rest = &payload[first_chunk_payload..];
    // Leave at least one trailing byte for the final root chunk required by
    // `Hasher::add_full_chunk_chaining_values`.
    let full_chunks = rest.len().saturating_sub(1) / BLAKE3_CHUNK_BYTES;
    if full_chunks < MIN_PARALLEL_CHUNKS {
        let mut hasher = blake3::Hasher::new();
        hasher.update(domain);
        hasher.update(&(payload.len() as u64).to_le_bytes());
        hasher.update(payload);
        return *hasher.finalize().as_bytes();
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(domain);
    hasher.update(&(payload.len() as u64).to_le_bytes());
    hasher.update(&payload[..first_chunk_payload]);

    let full_bytes = &rest[..full_chunks * BLAKE3_CHUNK_BYTES];
    let trailing_bytes = &rest[full_chunks * BLAKE3_CHUNK_BYTES..];
    let effective_workers = worker_count.min(full_chunks / 16).max(1);
    let mut chaining_values = vec![[0u32; 8]; full_chunks];
    if effective_workers <= 1 {
        blake3::hash_full_chunks_range(full_bytes, 1, &mut chaining_values);
    } else {
        let chunks_per_worker = full_chunks.div_ceil(effective_workers);
        let mut work_slices: Vec<(usize, &mut [[u32; 8]])> = Vec::with_capacity(effective_workers);
        let mut remaining_cvs = chaining_values.as_mut_slice();
        let mut chunk_offset = 0usize;
        while !remaining_cvs.is_empty() {
            let take = chunks_per_worker.min(remaining_cvs.len());
            let (cv_slice, tail_cvs) = remaining_cvs.split_at_mut(take);
            remaining_cvs = tail_cvs;
            work_slices.push((chunk_offset, cv_slice));
            chunk_offset += take;
        }
        executor.for_each_indexed(&mut work_slices, |_, (offset, cv_slice)| {
            let byte_start = *offset * BLAKE3_CHUNK_BYTES;
            let byte_end = (*offset + cv_slice.len()) * BLAKE3_CHUNK_BYTES;
            blake3::hash_full_chunks_range(
                &full_bytes[byte_start..byte_end],
                1u64 + (*offset as u64),
                cv_slice,
            );
        });
    }
    hasher.add_full_chunk_chaining_values(&chaining_values);
    hasher.update(trailing_bytes);
    *hasher.finalize().as_bytes()
}

pub fn compute_text_digest(text_bytes: &[u8]) -> [u8; 32] {
    hash_domain_prefixed_with(WITNESS_TEXT_DIGEST_DOMAIN, text_bytes, &SerialExecutor)
}

pub fn compute_text_digest_with<Executor: ParallelExecutor>(
    text_bytes: &[u8],
    executor: &Executor,
) -> [u8; 32] {
    hash_domain_prefixed_with(WITNESS_TEXT_DIGEST_DOMAIN, text_bytes, executor)
}

pub fn compute_witness_commitment(payload_without_commitment: &[u8]) -> [u8; 32] {
    hash_domain_prefixed_with(
        WITNESS_COMMITMENT_DOMAIN,
        payload_without_commitment,
        &SerialExecutor,
    )
}

pub fn compute_witness_commitment_with<Executor: ParallelExecutor>(
    payload_without_commitment: &[u8],
    executor: &Executor,
) -> [u8; 32] {
    hash_domain_prefixed_with(
        WITNESS_COMMITMENT_DOMAIN,
        payload_without_commitment,
        executor,
    )
}

/// Recomputes both `text_digest` and the trailing BLAKE3 commitment on a raw
/// `PSINWIT\0` byte buffer. Used by adversarial tamper tests to prove that
/// recomputing outer hashes never fools the structural/semantic verifier.
pub fn recompute_witness_outer_hashes(
    witness_bytes: &mut [u8],
    text_bytes: &[u8],
) -> Result<(), WitnessCodecError> {
    if witness_bytes.len() < HEADER_BYTES + COMMITMENT_BYTES {
        return Err(WitnessCodecError::Truncated);
    }
    let text_digest = compute_text_digest(text_bytes);
    witness_bytes[TEXT_DIGEST_OFFSET..TEXT_DIGEST_END].copy_from_slice(&text_digest);
    let split = witness_bytes.len() - COMMITMENT_BYTES;
    let commitment = compute_witness_commitment(&witness_bytes[..split]);
    witness_bytes[split..].copy_from_slice(&commitment);
    Ok(())
}

fn encode_function_row(function: &FunctionWitnessHeader) -> [u8; FUNCTION_HEADER_BYTES] {
    let mut row = [0u8; FUNCTION_HEADER_BYTES];
    row[0..8].copy_from_slice(&function.machine_id.to_le_bytes());
    row[8..12].copy_from_slice(&function.section_offset.to_le_bytes());
    row[12..16].copy_from_slice(&function.code_byte_count.to_le_bytes());
    row[16..20].copy_from_slice(&function.prologue_len.to_le_bytes());
    row[20..24].copy_from_slice(&function.committed_frame_bytes.to_le_bytes());
    row[24..28].copy_from_slice(&function.stack_probe_touches.to_le_bytes());
    row[28..32].copy_from_slice(&function.callee_saved_gpr_mask.to_le_bytes());
    row[32..36].copy_from_slice(&function.callee_saved_vec_mask.to_le_bytes());
    row[36..38].copy_from_slice(&function.epilogue_count.to_le_bytes());
    row[38..40].copy_from_slice(&function.red_zone_bytes.to_le_bytes());
    row[40..42].copy_from_slice(&function.function_flags.to_le_bytes());
    row[42..44].copy_from_slice(&0u16.to_le_bytes());
    row[44..48].copy_from_slice(&function.op_span_start.to_le_bytes());
    row[48..52].copy_from_slice(&function.op_span_count.to_le_bytes());
    row[52..56].copy_from_slice(&function.home_start.to_le_bytes());
    row[56..60].copy_from_slice(&function.home_count.to_le_bytes());
    row[60..64].copy_from_slice(&function.obligation_start.to_le_bytes());
    row[64..68].copy_from_slice(&function.obligation_count.to_le_bytes());
    row
}

fn encode_op_span_row(span: &OpSpan) -> [u8; OP_SPAN_BYTES] {
    let mut row = [0u8; OP_SPAN_BYTES];
    row[0..4].copy_from_slice(&span.psi_op_id.to_le_bytes());
    row[4..8].copy_from_slice(&span.code_offset.to_le_bytes());
    row[8..12].copy_from_slice(&span.code_len.to_le_bytes());
    row[12..14].copy_from_slice(&span.flags.to_le_bytes());
    row
}

fn encode_home_row(home: &HomeEntry) -> [u8; HOME_ENTRY_BYTES] {
    let mut row = [0u8; HOME_ENTRY_BYTES];
    row[0..4].copy_from_slice(&home.psi_value_id.to_le_bytes());
    row[4] = home.home_kind.as_u8();
    row[5] = home.home_flags;
    row[6..8].copy_from_slice(&home.reg_or_slot.to_le_bytes());
    row[8..12].copy_from_slice(&home.live_start.to_le_bytes());
    row[12..16].copy_from_slice(&home.live_end.to_le_bytes());
    row
}

fn encode_obligation_row(obligation: &ObligationEntry) -> [u8; OBLIGATION_ENTRY_BYTES] {
    let mut row = [0u8; OBLIGATION_ENTRY_BYTES];
    row[0..4].copy_from_slice(&obligation.obligation_id.to_le_bytes());
    row[4] = obligation.kind.as_u8();
    row[5] = obligation.flags;
    row[6..8].copy_from_slice(&0u16.to_le_bytes());
    row[8..12].copy_from_slice(&obligation.owner_machine_id.to_le_bytes());
    row[12..16].copy_from_slice(&obligation.cert_or_trap_offset.to_le_bytes());
    row[16..20].copy_from_slice(&obligation.psi_op_id.to_le_bytes());
    row
}

/// Flat streaming builder for one `PSINWIT\0` witness blob.
pub struct WitnessBuilder {
    architecture: WitnessArchitecture,
    abi: WitnessAbi,
    psi_vocabulary_marker: u16,
    psi_fingerprint: [u8; 32],
    // The emitter reserves the exact function roster. Write headers and spans
    // into their final positions as they arrive. Only append at the back so
    // conversion to Vec reuses this contiguous allocation.
    output: std::collections::VecDeque<u8>,
    function_end: usize,
    span_start: usize,
    homes: Arena<[u8; HOME_ENTRY_BYTES]>,
    obligations: Arena<[u8; OBLIGATION_ENTRY_BYTES]>,
}

impl WitnessBuilder {
    pub fn new(
        architecture: WitnessArchitecture,
        abi: WitnessAbi,
        psi_vocabulary_marker: u16,
        psi_fingerprint: [u8; 32],
    ) -> Result<Self, WitnessCodecError> {
        if !abi.matches_architecture(architecture) {
            return Err(WitnessCodecError::ArchitectureAbiMismatch);
        }
        Ok(Self {
            architecture,
            abi,
            psi_vocabulary_marker,
            psi_fingerprint,
            output: std::collections::VecDeque::from([0; HEADER_BYTES]),
            function_end: HEADER_BYTES,
            span_start: HEADER_BYTES,
            homes: Arena::new(),
            obligations: Arena::new(),
        })
    }

    pub fn reserve_functions(&mut self, function_count: usize) {
        let required = self.function_end + function_count * FUNCTION_HEADER_BYTES;
        if required > self.span_start {
            let previous_len = self.output.len();
            self.output
                .resize(previous_len + (required - self.span_start), 0);
            self.output
                .make_contiguous()
                .copy_within(self.span_start..previous_len, required);
            self.span_start = required;
        }
    }

    pub fn push_function(
        &mut self,
        descriptor: FunctionWitnessDescriptor,
        op_spans: &[OpSpan],
        homes: &[HomeEntry],
        obligations: &[ObligationEntry],
    ) -> Result<(), WitnessCodecError> {
        if descriptor.function_flags & !FUNCTION_FLAG_KNOWN_MASK != 0 {
            return Err(WitnessCodecError::UnknownFlagBits);
        }
        let op_span_start = u32::try_from((self.output.len() - self.span_start) / OP_SPAN_BYTES)
            .map_err(|_| WitnessCodecError::CountOverflow)?;
        let op_span_count =
            u32::try_from(op_spans.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        let home_start =
            u32::try_from(self.homes.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        let home_count =
            u32::try_from(homes.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        let obligation_start =
            u32::try_from(self.obligations.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        let obligation_count =
            u32::try_from(obligations.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        for span in op_spans {
            if span.flags & !OP_SPAN_FLAG_KNOWN_MASK != 0 {
                return Err(WitnessCodecError::UnknownFlagBits);
            }
        }
        for home in homes {
            if home.home_flags & !HOME_FLAG_KNOWN_MASK != 0 {
                return Err(WitnessCodecError::UnknownFlagBits);
            }
        }
        for obligation in obligations {
            if obligation.flags & !OBLIGATION_FLAG_KNOWN_MASK != 0 {
                return Err(WitnessCodecError::UnknownFlagBits);
            }
        }
        if self.function_end == self.span_start {
            // Unreserved callers grow the header region geometrically.
            self.reserve_functions(
                ((self.function_end - HEADER_BYTES) / FUNCTION_HEADER_BYTES).max(1),
            );
        }
        // Include the growing tail in the capacity budget so finish_with
        // never has to relocate the completed function and span tables.
        let tail_bytes = (self.homes.len() + homes.len()) * HOME_ENTRY_BYTES
            + (self.obligations.len() + obligations.len()) * OBLIGATION_ENTRY_BYTES;
        self.output
            .reserve(op_spans.len() * OP_SPAN_BYTES + tail_bytes + COMMITMENT_BYTES);
        for span in op_spans {
            self.output.extend(encode_op_span_row(span));
        }
        self.homes.insert_many(homes.iter().map(encode_home_row));
        self.obligations
            .insert_many(obligations.iter().map(encode_obligation_row));
        let header = encode_function_row(&FunctionWitnessHeader {
            machine_id: descriptor.machine_id,
            section_offset: descriptor.section_offset,
            code_byte_count: descriptor.code_byte_count,
            prologue_len: descriptor.prologue_len,
            epilogue_count: descriptor.epilogue_count,
            committed_frame_bytes: descriptor.committed_frame_bytes,
            red_zone_bytes: descriptor.red_zone_bytes,
            stack_probe_touches: descriptor.stack_probe_touches,
            callee_saved_gpr_mask: descriptor.callee_saved_gpr_mask,
            callee_saved_vec_mask: descriptor.callee_saved_vec_mask,
            function_flags: descriptor.function_flags,
            op_span_start,
            op_span_count,
            home_start,
            home_count,
            obligation_start,
            obligation_count,
        });
        let end = self.function_end + FUNCTION_HEADER_BYTES;
        self.output.make_contiguous()[self.function_end..end].copy_from_slice(&header);
        self.function_end = end;
        Ok(())
    }

    pub fn finish(self, text_bytes: &[u8]) -> Result<Vec<u8>, WitnessCodecError> {
        self.finish_with(text_bytes, &SerialExecutor)
    }

    pub fn finish_with<Executor: ParallelExecutor>(
        self,
        text_bytes: &[u8],
        executor: &Executor,
    ) -> Result<Vec<u8>, WitnessCodecError> {
        let mut output = Vec::from(self.output);
        if self.function_end < self.span_start {
            output.copy_within(self.span_start.., self.function_end);
            output.truncate(output.len() - (self.span_start - self.function_end));
        }
        let home_rows = self.homes.storage_view().items;
        let obligation_rows = self.obligations.storage_view().items;

        let function_count =
            u32::try_from((self.function_end - HEADER_BYTES) / FUNCTION_HEADER_BYTES)
                .map_err(|_| WitnessCodecError::CountOverflow)?;
        let total_op_spans = u32::try_from((output.len() - self.function_end) / OP_SPAN_BYTES)
            .map_err(|_| WitnessCodecError::CountOverflow)?;
        let total_home_entries =
            u32::try_from(home_rows.len()).map_err(|_| WitnessCodecError::CountOverflow)?;
        let total_obligation_entries =
            u32::try_from(obligation_rows.len()).map_err(|_| WitnessCodecError::CountOverflow)?;

        let payload_len = expected_payload_bytes(
            function_count,
            total_op_spans,
            total_home_entries,
            total_obligation_entries,
        )?;
        let total_len = payload_len
            .checked_add(COMMITMENT_BYTES)
            .ok_or(WitnessCodecError::CountOverflow)?;
        let text_digest = compute_text_digest_with(text_bytes, executor);

        output.reserve(total_len - output.len());
        let mut header = &mut output[..HEADER_BYTES];
        for field in [
            WITNESS_MAGIC.as_slice(),
            &WITNESS_REVISION.to_le_bytes(),
            &[self.architecture.as_u8(), self.abi.as_u8(), 0, 0],
            &self.psi_vocabulary_marker.to_le_bytes(),
            &[0, 0],
            &self.psi_fingerprint,
            &text_digest,
            &function_count.to_le_bytes(),
            &total_op_spans.to_le_bytes(),
            &total_home_entries.to_le_bytes(),
            &total_obligation_entries.to_le_bytes(),
        ] {
            let (destination, rest) = header.split_at_mut(field.len());
            destination.copy_from_slice(field);
            header = rest;
        }
        debug_assert!(header.is_empty());

        append_table(&mut output, home_rows.as_flattened(), executor);
        append_table(&mut output, obligation_rows.as_flattened(), executor);

        debug_assert_eq!(output.len(), payload_len);
        let commitment = compute_witness_commitment_with(&output, executor);
        output.extend_from_slice(&commitment);
        debug_assert_eq!(output.len(), total_len);
        Ok(output)
    }
}

fn append_table(output: &mut Vec<u8>, bytes: &[u8], executor: &impl ParallelExecutor) {
    const MIN_CHUNK: usize = 64 * 1024;
    let workers = executor.workers().min(bytes.len() / MIN_CHUNK);
    if workers < 2 {
        output.extend_from_slice(bytes);
        return;
    }
    let start = output.len();
    output.resize(start + bytes.len(), 0);
    let chunk_size = bytes.len().div_ceil(workers);
    let mut chunks: Vec<_> = output[start..].chunks_mut(chunk_size).collect();
    executor.for_each_indexed(&mut chunks, |index, chunk| {
        let offset = index * chunk_size;
        chunk.copy_from_slice(&bytes[offset..offset + chunk.len()]);
    });
}

fn expected_payload_bytes(
    function_count: u32,
    total_op_spans: u32,
    total_home_entries: u32,
    total_obligation_entries: u32,
) -> Result<usize, WitnessCodecError> {
    let function_bytes = (function_count as usize)
        .checked_mul(FUNCTION_HEADER_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let op_span_bytes = (total_op_spans as usize)
        .checked_mul(OP_SPAN_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let home_bytes = (total_home_entries as usize)
        .checked_mul(HOME_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let obligation_bytes = (total_obligation_entries as usize)
        .checked_mul(OBLIGATION_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    HEADER_BYTES
        .checked_add(function_bytes)
        .and_then(|total| total.checked_add(op_span_bytes))
        .and_then(|total| total.checked_add(home_bytes))
        .and_then(|total| total.checked_add(obligation_bytes))
        .ok_or(WitnessCodecError::CountOverflow)
}

/// Zero-copy validated view over a `PSINWIT\0` POD wire buffer.
#[derive(Debug, Clone, Copy)]
pub struct WitnessView<'input> {
    header: WitnessHeader,
    functions_slice: &'input [u8],
    op_spans_slice: &'input [u8],
    homes_slice: &'input [u8],
    obligations_slice: &'input [u8],
}

impl<'input> WitnessView<'input> {
    pub fn parse(bytes: &'input [u8]) -> Result<Self, WitnessCodecError> {
        Self::parse_with(bytes, &SerialExecutor)
    }

    pub fn parse_with<Executor: ParallelExecutor>(
        bytes: &'input [u8],
        executor: &Executor,
    ) -> Result<Self, WitnessCodecError> {
        let split = bytes
            .len()
            .checked_sub(COMMITMENT_BYTES)
            .ok_or(WitnessCodecError::Truncated)?;
        let (payload, commitment) = bytes.split_at(split);
        if payload.len() < HEADER_BYTES {
            return Err(WitnessCodecError::Truncated);
        }
        if compute_witness_commitment_with(payload, executor).as_slice() != commitment {
            return Err(WitnessCodecError::CommitmentMismatch);
        }
        let mut cursor = Cursor::new(payload);
        let magic = cursor
            .take(WITNESS_MAGIC.len())
            .map_err(|_| WitnessCodecError::Truncated)?;
        if magic != WITNESS_MAGIC {
            return Err(WitnessCodecError::InvalidMagic);
        }
        let revision = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
        if revision != WITNESS_REVISION {
            return Err(WitnessCodecError::UnsupportedRevision(revision));
        }
        let arch_tag = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
        let architecture = WitnessArchitecture::from_u8(arch_tag)
            .ok_or(WitnessCodecError::UnknownArchitecture(arch_tag))?;
        let abi_tag = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
        let abi = WitnessAbi::from_u8(abi_tag).ok_or(WitnessCodecError::UnknownAbi(abi_tag))?;
        if !abi.matches_architecture(architecture) {
            return Err(WitnessCodecError::ArchitectureAbiMismatch);
        }
        let header_flags = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
        if header_flags != 0 {
            return Err(WitnessCodecError::NonZeroReservedField);
        }
        let psi_vocabulary_marker = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
        let reserved_u16 = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
        if reserved_u16 != 0 {
            return Err(WitnessCodecError::NonZeroReservedField);
        }
        let psi_fingerprint = cursor.array().map_err(|_| WitnessCodecError::Truncated)?;
        let text_digest = cursor.array().map_err(|_| WitnessCodecError::Truncated)?;
        let function_count = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
        let total_op_spans = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
        let total_home_entries = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
        let total_obligation_entries = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;

        let expected_payload = expected_payload_bytes(
            function_count,
            total_op_spans,
            total_home_entries,
            total_obligation_entries,
        )?;
        if payload.len() != expected_payload {
            return Err(WitnessCodecError::LengthMismatch);
        }

        let functions_slice = cursor
            .take((function_count as usize) * FUNCTION_HEADER_BYTES)
            .map_err(|_| WitnessCodecError::Truncated)?;
        let op_spans_slice = cursor
            .take((total_op_spans as usize) * OP_SPAN_BYTES)
            .map_err(|_| WitnessCodecError::Truncated)?;
        let homes_slice = cursor
            .take((total_home_entries as usize) * HOME_ENTRY_BYTES)
            .map_err(|_| WitnessCodecError::Truncated)?;
        let obligations_slice = cursor
            .take((total_obligation_entries as usize) * OBLIGATION_ENTRY_BYTES)
            .map_err(|_| WitnessCodecError::Truncated)?;
        if cursor.remaining() != 0 {
            return Err(WitnessCodecError::LengthMismatch);
        }

        let mut expected_op_span = 0u32;
        let mut expected_home = 0u32;
        let mut expected_obligation = 0u32;
        for function_index in 0..(function_count as usize) {
            let header = read_function_header(functions_slice, function_index)?;
            if header.op_span_start != expected_op_span
                || header.home_start != expected_home
                || header.obligation_start != expected_obligation
            {
                return Err(WitnessCodecError::TableRangeMismatch);
            }
            expected_op_span = expected_op_span
                .checked_add(header.op_span_count)
                .ok_or(WitnessCodecError::CountOverflow)?;
            expected_home = expected_home
                .checked_add(header.home_count)
                .ok_or(WitnessCodecError::CountOverflow)?;
            expected_obligation = expected_obligation
                .checked_add(header.obligation_count)
                .ok_or(WitnessCodecError::CountOverflow)?;
        }
        if expected_op_span != total_op_spans
            || expected_home != total_home_entries
            || expected_obligation != total_obligation_entries
        {
            return Err(WitnessCodecError::TableRangeMismatch);
        }

        Ok(Self {
            header: WitnessHeader {
                revision,
                architecture,
                abi,
                psi_vocabulary_marker,
                psi_fingerprint,
                text_digest,
                function_count,
                total_op_spans,
                total_home_entries,
                total_obligation_entries,
            },
            functions_slice,
            op_spans_slice,
            homes_slice,
            obligations_slice,
        })
    }

    pub const fn header(&self) -> WitnessHeader {
        self.header
    }

    pub const fn function_count(&self) -> usize {
        self.header.function_count as usize
    }

    pub fn function(&self, index: usize) -> Result<FunctionWitnessHeader, WitnessCodecError> {
        read_function_header(self.functions_slice, index)
    }

    pub fn function_op_span(
        &self,
        function: &FunctionWitnessHeader,
        local_index: usize,
    ) -> Result<OpSpan, WitnessCodecError> {
        if local_index >= function.op_span_count as usize {
            return Err(WitnessCodecError::TableRangeMismatch);
        }
        read_op_span(
            self.op_spans_slice,
            function.op_span_start as usize + local_index,
        )
    }

    pub fn function_home(
        &self,
        function: &FunctionWitnessHeader,
        local_index: usize,
    ) -> Result<HomeEntry, WitnessCodecError> {
        if local_index >= function.home_count as usize {
            return Err(WitnessCodecError::TableRangeMismatch);
        }
        read_home_entry(self.homes_slice, function.home_start as usize + local_index)
    }

    pub fn function_obligation(
        &self,
        function: &FunctionWitnessHeader,
        local_index: usize,
    ) -> Result<ObligationEntry, WitnessCodecError> {
        if local_index >= function.obligation_count as usize {
            return Err(WitnessCodecError::TableRangeMismatch);
        }
        read_obligation_entry(
            self.obligations_slice,
            function.obligation_start as usize + local_index,
        )
    }

    pub const fn op_spans_table_offset(&self) -> usize {
        HEADER_BYTES + (self.header.function_count as usize) * FUNCTION_HEADER_BYTES
    }

    pub const fn homes_table_offset(&self) -> usize {
        self.op_spans_table_offset() + (self.header.total_op_spans as usize) * OP_SPAN_BYTES
    }

    pub const fn obligations_table_offset(&self) -> usize {
        self.homes_table_offset() + (self.header.total_home_entries as usize) * HOME_ENTRY_BYTES
    }
}

fn read_function_header(
    slice: &[u8],
    index: usize,
) -> Result<FunctionWitnessHeader, WitnessCodecError> {
    let start = index
        .checked_mul(FUNCTION_HEADER_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let end = start
        .checked_add(FUNCTION_HEADER_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let row = slice.get(start..end).ok_or(WitnessCodecError::Truncated)?;
    let mut cursor = Cursor::new(row);
    let machine_id = cursor.u64().map_err(|_| WitnessCodecError::Truncated)?;
    let section_offset = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let code_byte_count = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let prologue_len = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let committed_frame_bytes = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let stack_probe_touches = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let callee_saved_gpr_mask = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let callee_saved_vec_mask = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let epilogue_count = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    let red_zone_bytes = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    let function_flags = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    if function_flags & !FUNCTION_FLAG_KNOWN_MASK != 0 {
        return Err(WitnessCodecError::UnknownFlagBits);
    }
    let reserved = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    if reserved != 0 {
        return Err(WitnessCodecError::NonZeroReservedField);
    }
    let op_span_start = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let op_span_count = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let home_start = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let home_count = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let obligation_start = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let obligation_count = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    Ok(FunctionWitnessHeader {
        machine_id,
        section_offset,
        code_byte_count,
        prologue_len,
        epilogue_count,
        committed_frame_bytes,
        red_zone_bytes,
        stack_probe_touches,
        callee_saved_gpr_mask,
        callee_saved_vec_mask,
        function_flags,
        op_span_start,
        op_span_count,
        home_start,
        home_count,
        obligation_start,
        obligation_count,
    })
}

fn read_op_span(slice: &[u8], index: usize) -> Result<OpSpan, WitnessCodecError> {
    let start = index
        .checked_mul(OP_SPAN_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let end = start
        .checked_add(OP_SPAN_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let row = slice.get(start..end).ok_or(WitnessCodecError::Truncated)?;
    let mut cursor = Cursor::new(row);
    let psi_op_id = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let code_offset = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let code_len = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let flags = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    let reserved = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    if reserved != 0 {
        return Err(WitnessCodecError::NonZeroReservedField);
    }
    if flags & !OP_SPAN_FLAG_KNOWN_MASK != 0 {
        return Err(WitnessCodecError::UnknownFlagBits);
    }
    Ok(OpSpan {
        psi_op_id,
        code_offset,
        code_len,
        flags,
    })
}

fn read_home_entry(slice: &[u8], index: usize) -> Result<HomeEntry, WitnessCodecError> {
    let start = index
        .checked_mul(HOME_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let end = start
        .checked_add(HOME_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let row = slice.get(start..end).ok_or(WitnessCodecError::Truncated)?;
    let mut cursor = Cursor::new(row);
    let psi_value_id = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let kind_tag = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
    let home_kind =
        HomeKind::from_u8(kind_tag).ok_or(WitnessCodecError::UnknownHomeKind(kind_tag))?;
    let home_flags = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
    if home_flags & !HOME_FLAG_KNOWN_MASK != 0 {
        return Err(WitnessCodecError::UnknownFlagBits);
    }
    let reg_or_slot = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    let live_start = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let live_end = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    Ok(HomeEntry {
        psi_value_id,
        home_kind,
        home_flags,
        reg_or_slot,
        live_start,
        live_end,
    })
}

fn read_obligation_entry(slice: &[u8], index: usize) -> Result<ObligationEntry, WitnessCodecError> {
    let start = index
        .checked_mul(OBLIGATION_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let end = start
        .checked_add(OBLIGATION_ENTRY_BYTES)
        .ok_or(WitnessCodecError::CountOverflow)?;
    let row = slice.get(start..end).ok_or(WitnessCodecError::Truncated)?;
    let mut cursor = Cursor::new(row);
    let obligation_id = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let kind_tag = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
    let kind = ObligationKind::from_u8(kind_tag)
        .ok_or(WitnessCodecError::UnknownObligationKind(kind_tag))?;
    let flags = cursor.byte().map_err(|_| WitnessCodecError::Truncated)?;
    if flags & !OBLIGATION_FLAG_KNOWN_MASK != 0 {
        return Err(WitnessCodecError::UnknownFlagBits);
    }
    let reserved = cursor.u16().map_err(|_| WitnessCodecError::Truncated)?;
    if reserved != 0 {
        return Err(WitnessCodecError::NonZeroReservedField);
    }
    let owner_machine_id = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let cert_or_trap_offset = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    let psi_op_id = cursor.u32().map_err(|_| WitnessCodecError::Truncated)?;
    Ok(ObligationEntry {
        obligation_id,
        kind,
        flags,
        owner_machine_id,
        cert_or_trap_offset,
        psi_op_id,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_and_tamper_resistance_at_every_byte() {
        let text = [0x53u8, 0x48, 0x01, 0xf8, 0x5b, 0xc3];
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::X86_64,
            WitnessAbi::SystemVAmd64,
            330,
            [0x42; 32],
        )
        .unwrap();
        let span = OpSpan {
            psi_op_id: 7,
            code_offset: 1,
            code_len: 3,
            flags: OP_SPAN_FLAG_BODY_OP,
        };
        let home = HomeEntry {
            psi_value_id: 3,
            home_kind: HomeKind::Gpr,
            home_flags: HOME_FLAG_OP_RESULT,
            reg_or_slot: 0,
            live_start: 1,
            live_end: 5,
        };
        let obligation = ObligationEntry {
            obligation_id: 9,
            kind: ObligationKind::HardwareTrap,
            flags: OBLIGATION_FLAG_DOMINATING_BRANCH,
            owner_machine_id: 0,
            cert_or_trap_offset: 4,
            psi_op_id: 7,
        };
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 1,
                    section_offset: 0,
                    code_byte_count: 6,
                    prologue_len: 1,
                    epilogue_count: 1,
                    committed_frame_bytes: 8,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 1 << 3,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[span],
                &[home],
                &[obligation],
            )
            .unwrap();
        let encoded = builder.finish(&text).unwrap();
        let parsed = WitnessView::parse(&encoded).unwrap();
        assert_eq!(parsed.function_count(), 1);
        let header = parsed.function(0).unwrap();
        assert_eq!(header.machine_id, 1);
        assert_eq!(parsed.function_op_span(&header, 0).unwrap(), span);
        assert_eq!(parsed.function_home(&header, 0).unwrap(), home);
        assert_eq!(parsed.function_obligation(&header, 0).unwrap(), obligation);
        assert_eq!(parsed.header().text_digest, compute_text_digest(&text));

        for cut in 0..encoded.len() {
            assert!(WitnessView::parse(&encoded[..cut]).is_err());
        }
        let mut extended = encoded.clone();
        extended.push(0);
        assert!(WitnessView::parse(&extended).is_err());
        for byte_index in 0..encoded.len() {
            let mut flipped = encoded.clone();
            flipped[byte_index] ^= 1;
            assert!(WitnessView::parse(&flipped).is_err());
        }
    }

    #[test]
    fn op_span_code_len_round_trips_above_64kib() {
        let text = vec![0x90u8; 70_000];
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            330,
            [0x55; 32],
        )
        .unwrap();
        let span = OpSpan {
            psi_op_id: 1,
            code_offset: 0,
            code_len: 70_000,
            flags: OP_SPAN_FLAG_BODY_OP,
        };
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 8817,
                    section_offset: 0,
                    code_byte_count: 70_000,
                    prologue_len: 0,
                    epilogue_count: 0,
                    committed_frame_bytes: 0,
                    red_zone_bytes: 0,
                    stack_probe_touches: 0,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[span],
                &[],
                &[],
            )
            .unwrap();
        let encoded = builder.finish(&text).unwrap();
        let parsed = WitnessView::parse(&encoded).unwrap();
        let header = parsed.function(0).unwrap();
        assert_eq!(parsed.function_op_span(&header, 0).unwrap(), span);
    }

    #[test]
    fn function_header_round_trips_large_prologue_and_probe_counts_and_rejects_reserved() {
        let text = vec![0x90u8; 200_000];
        let mut builder = WitnessBuilder::new(
            WitnessArchitecture::Aarch64,
            WitnessAbi::DarwinAapcs64,
            330,
            [0x33; 32],
        )
        .unwrap();
        let prologue_span = OpSpan {
            psi_op_id: 0,
            code_offset: 0,
            code_len: 196_628,
            flags: OP_SPAN_FLAG_PROLOGUE,
        };
        builder
            .push_function(
                FunctionWitnessDescriptor {
                    machine_id: 27431,
                    section_offset: 0,
                    code_byte_count: 200_000,
                    prologue_len: 196_628,
                    epilogue_count: 1,
                    committed_frame_bytes: 402_653_184,
                    red_zone_bytes: 0,
                    stack_probe_touches: 98_304,
                    callee_saved_gpr_mask: 0,
                    callee_saved_vec_mask: 0,
                    function_flags: 0,
                },
                &[prologue_span],
                &[],
                &[],
            )
            .unwrap();
        let encoded = builder.finish(&text).unwrap();
        let parsed = WitnessView::parse(&encoded).unwrap();
        let header = parsed.function(0).unwrap();
        assert_eq!(header.prologue_len, 196_628);
        assert_eq!(header.stack_probe_touches, 98_304);
        assert_eq!(header.committed_frame_bytes, 402_653_184);

        let mut tampered = encoded.clone();
        tampered[HEADER_BYTES + 42] = 1;
        recompute_witness_outer_hashes(&mut tampered, &text).unwrap();
        assert_eq!(
            WitnessView::parse(&tampered).unwrap_err(),
            WitnessCodecError::NonZeroReservedField
        );
    }

    #[test]
    fn parallel_table_writes_match_serial_bytes_and_commitments() {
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
        let build = |reserve| {
            let mut builder = WitnessBuilder::new(
                WitnessArchitecture::X86_64,
                WitnessAbi::SystemVAmd64,
                330,
                [7; 32],
            )
            .unwrap();
            builder.reserve_functions(reserve);
            for machine_id in 1..=137 {
                let span = OpSpan {
                    psi_op_id: machine_id as u32,
                    code_offset: 0,
                    code_len: 1,
                    flags: OP_SPAN_FLAG_BODY_OP,
                };
                let home = HomeEntry {
                    psi_value_id: machine_id as u32,
                    home_kind: HomeKind::Gpr,
                    home_flags: HOME_FLAG_OP_RESULT,
                    reg_or_slot: 1,
                    live_start: 0,
                    live_end: 1,
                };
                let obligation = ObligationEntry {
                    obligation_id: machine_id as u32,
                    kind: ObligationKind::HardwareTrap,
                    flags: 0,
                    owner_machine_id: 0,
                    cert_or_trap_offset: 0,
                    psi_op_id: span.psi_op_id,
                };
                builder
                    .push_function(
                        FunctionWitnessDescriptor {
                            machine_id,
                            section_offset: machine_id as u32 - 1,
                            code_byte_count: 1,
                            prologue_len: 0,
                            epilogue_count: 0,
                            committed_frame_bytes: 0,
                            red_zone_bytes: 0,
                            stack_probe_touches: 0,
                            callee_saved_gpr_mask: 0,
                            callee_saved_vec_mask: 0,
                            function_flags: 0,
                        },
                        &[span],
                        &[home; 137],
                        &[obligation; 137],
                    )
                    .unwrap();
            }
            builder
        };
        let text = vec![0x90; 131_073];
        let serial = build(0).finish(&text).unwrap();
        for reserved in [1, 137, 200] {
            let parallel = build(reserved).finish_with(&text, &FourWorkers).unwrap();
            assert_eq!(parallel, serial);
            let view = WitnessView::parse(&parallel).unwrap();
            assert_eq!(view.header().text_digest, compute_text_digest(&text));
            let split = parallel.len() - COMMITMENT_BYTES;
            assert_eq!(
                parallel[split..],
                compute_witness_commitment(&parallel[..split])
            );
            let last = view.function(136).unwrap();
            assert_eq!(view.function_op_span(&last, 0).unwrap().psi_op_id, 137);
            assert_eq!(view.function_home(&last, 136).unwrap().psi_value_id, 137);
            assert_eq!(
                view.function_obligation(&last, 136).unwrap().obligation_id,
                137
            );
        }
    }

    #[test]
    fn parallel_witness_hashes_match_sequential_exactly() {
        struct MultiSliceTestExecutor(usize);
        impl ParallelExecutor for MultiSliceTestExecutor {
            fn workers(&self) -> usize {
                self.0
            }
            fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
                &self,
                items: &mut [Item],
                run: Run,
            ) {
                // Execute in reverse order to prove chunk-order independence.
                for (index, item) in items.iter_mut().enumerate().rev() {
                    run(index, item);
                }
            }
        }

        for length in [
            0usize, 1, 982, 983, 984, 1024, 65_536, 70_000, 131_072, 262_144,
        ] {
            let bytes: Vec<u8> = (0..length)
                .map(|index| ((index.wrapping_mul(131) ^ (index >> 5)) & 0xff) as u8)
                .collect();
            let expected_text = compute_text_digest(&bytes);
            let expected_commit = compute_witness_commitment(&bytes);
            for workers in [1usize, 2, 4, 8] {
                let executor = MultiSliceTestExecutor(workers);
                assert_eq!(compute_text_digest_with(&bytes, &executor), expected_text);
                assert_eq!(
                    compute_witness_commitment_with(&bytes, &executor),
                    expected_commit
                );
            }
        }
    }
}
