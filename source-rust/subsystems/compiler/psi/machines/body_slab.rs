//! Machine bodies stored as flat rows in one slab per wave of machines.
//!
//! [`WaveBodyBuilder`] appends machines one after another and returns a
//! [`MachineBodySpan`] for each. The finished [`WaveBodySlab`] is immutable, so
//! readers share it without locks. An empty side column costs one header per
//! wave instead of one per machine.
//!
//! Offsets are positions in the wave, never semantic IDs. A copied row must be
//! interpreted against the slab that produced it.
#![deny(clippy::wildcard_enum_match_arm)]
use super::{
    AssemblyExitConstraint, Block, Operation, OperationKind, OperationResult,
    StructuralOperationResult, Terminator,
};
use crate::{
    ClaimTransfer, CompletionReceipt, CrashRouteBucket, ErasedProofFormal,
    OutcomeSpecificCallEvidence, StructuralArgument, StructuralParameterDeclaration,
    StructuralPathSegment, ValueDeclaration,
};
use semantic_vocabulary::{
    BlockId, ContractId, IntegerValue, ObligationId, OperationId, ProofTerm,
    ScalarQualificationSetId, ScalarTerm, ScalarType, SuspensionCrossingId, ValueId,
};

#[macro_use]
mod macros;
mod builder;
mod kinds;
mod scalar;
mod terms;
pub use builder::WaveBodyBuilder;
pub use kinds::{CallPayload, OpTag, RareOp};
pub use terms::{TermPayload, TermTag};
#[cfg(test)]
mod tests;
#[cfg(test)]
use crate as psi;
#[cfg(test)]
mod cold_fixtures;
#[cfg(test)]
mod fixtures;

#[repr(transparent)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CompactScalarType(pub u32);
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Span32 {
    pub start: u32,
    pub len: u32,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpRow {
    pub id: u32,
    pub tag: u8,
    pub result_kind: u8,
    pub flags: u16,
    pub result_id: u32,
    pub result_meta: u32,
    pub operand_a: u32,
    pub operand_b: u32,
    pub aux: u64,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TermRow {
    pub tag: u8,
    pub flags: u8,
    pub _pad: u16,
    pub primary_id: u32,
    pub aux_a: u32,
    pub aux_b: u32,
    pub aux_c: u64,
}
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockRow {
    pub id: u32,
    pub ops_start: u32,
    pub ops_len: u32,
    pub params_start: u32,
    pub params_len: u16,
    pub struct_params_len: u16,
    pub struct_params_start: u32,
    pub term: TermRow,
}
/// One machine's contiguous block and operation rows in a [`WaveBodySlab`].
/// Terminators are stored inside the block rows. `slab` names the wave.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MachineBodySpan {
    pub slab: u32,
    pub blocks_start: u32,
    pub blocks_len: u32,
    pub ops_start: u32,
    pub ops_len: u32,
}
impl MachineBodySpan {
    /// Empty body span representing a bodyless machine.
    pub const EMPTY: Self = Self {
        slab: 0,
        blocks_start: 0,
        blocks_len: 0,
        ops_start: 0,
        ops_len: 0,
    };

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.blocks_len == 0
    }
}

const _: () =
    assert!(size_of::<MachineBodySpan>() == 20 && !std::mem::needs_drop::<MachineBodySpan>());
const _: () = {
    assert!(size_of::<Span32>() == 8 && !std::mem::needs_drop::<Span32>());
    assert!(size_of::<CompactScalarType>() == 4 && !std::mem::needs_drop::<CompactScalarType>());
    assert!(size_of::<OpRow>() == 32 && !std::mem::needs_drop::<OpRow>());
    assert!(size_of::<TermRow>() == 24 && !std::mem::needs_drop::<TermRow>());
    assert!(size_of::<BlockRow>() == 48 && !std::mem::needs_drop::<BlockRow>());
};

fn offset(count: usize) -> u32 {
    u32::try_from(count).expect("wave column exceeds u32")
}
fn push<T>(column: &mut Vec<T>, value: T) -> u32 {
    let index = offset(column.len());
    column.push(value);
    index
}
fn append<T: Clone>(column: &mut Vec<T>, values: &[T]) -> Span32 {
    let span = Span32 {
        start: offset(column.len()),
        len: offset(values.len()),
    };
    column.extend_from_slice(values);
    span
}
impl Span32 {
    fn slice<T>(self, column: &[T]) -> &[T] {
        let start = self.start as usize;
        &column[start..start + self.len as usize]
    }
}

// Declare each column once so storage and recycling always cover the same set.
macro_rules! wave_columns {
    ($($column:ident: $element:ty,)*) => {
        /// The operation, block and payload columns shared by one wave of machines.
        #[derive(Default)]
        pub struct WaveBodySlab {
            index: u32,
            $($column: Vec<$element>,)*
        }
        impl WaveBodySlab {
            fn clear(&mut self) {
                $(self.$column.clear();)*
            }
        }
    };
}
// The `block_*` and `oversized_blocks` columns are sparse. They are sorted by the
// block's position in the wave.
wave_columns! {
    ops: OpRow,
    blocks: BlockRow,
    wide_scalar_types: ScalarType,
    wide_ids: u64,
    structural_results: StructuralOperationResult,
    op_quals: (u32, ScalarQualificationSetId),
    cold_op_meta: ColdOperation,
    i128_consts: IntegerValue,
    path_segments: StructuralPathSegment,
    canonical_paths: semantic_vocabulary::CanonicalStructuralPathSegment,
    call_payloads: kinds::CallPayload,
    value_ids: ValueId,
    structural_args: StructuralArgument,
    scalar_terms: ScalarTerm,
    proof_terms: ProofTerm,
    claim_transfers: ClaimTransfer,
    crash_buckets: CrashRouteBucket,
    obligations: ObligationId,
    evidence: OutcomeSpecificCallEvidence,
    receipts: CompletionReceipt,
    rare_ops: kinds::RareOp,
    block_scalar_params: ValueDeclaration,
    block_struct_params: StructuralParameterDeclaration,
    block_erased_formals: (u32, (Span32, Span32)),
    erased_scalars: ValueDeclaration,
    erased_proofs: ErasedProofFormal,
    block_asm_exits: (u32, AssemblyExitConstraint),
    oversized_blocks: (u32, (u32, u32)),
    term_payloads: terms::TermPayload,
    cleanup: crate::TerminalAffineCleanupAction,
    claims: semantic_vocabulary::ClaimId,
    cases: super::StructuralCaseSuccessorEdge,
    returned_claims: super::StructuralResultClaimBinding,
    guards: crate::CrashPredicateTerm,
    scalar_fields: crate::ScalarCaseField,
    record_fields: crate::RecordFieldInitializer,
    derivations: crate::ContentTransformationDerivation,
    bytes: u8,
    domains: semantic_vocabulary::StructuralDomainId,
}
// Stages share a finished wave across worker threads.
const _: fn() = || {
    fn shared<Wave: Send + Sync>() {}
    shared::<WaveBodySlab>();
};
/// An operation envelope can borrow the structural payload for writing,
/// or own it when decoding directly into the result column.
pub enum ResultFields<'body> {
    Unit,
    Scalar(ValueDeclaration),
    Structural(std::borrow::Cow<'body, StructuralOperationResult>),
}
pub struct OperationHeader<'body> {
    pub id: OperationId,
    pub static_reach_binding: Option<u32>,
    pub required_contract: Option<ContractId>,
    pub suspension_crossing: Option<SuspensionCrossingId>,
    pub result: ResultFields<'body>,
}
impl<'body> From<&'body Operation> for OperationHeader<'body> {
    fn from(operation: &'body Operation) -> Self {
        Self {
            id: operation.id,
            static_reach_binding: operation.static_reach_binding,
            required_contract: operation.required_contract,
            suspension_crossing: operation.suspension_crossing,
            result: match &operation.result {
                OperationResult::Unit => ResultFields::Unit,
                OperationResult::Scalar(value) => ResultFields::Scalar(*value),
                OperationResult::Structural(value) => {
                    ResultFields::Structural(std::borrow::Cow::Borrowed(value))
                }
            },
        }
    }
}
impl OperationHeader<'_> {
    pub fn into_operation(self, kind: OperationKind) -> Operation {
        Operation {
            id: self.id,
            static_reach_binding: self.static_reach_binding,
            required_contract: self.required_contract,
            suspension_crossing: self.suspension_crossing,
            kind,
            result: match self.result {
                ResultFields::Unit => OperationResult::Unit,
                ResultFields::Scalar(value) => OperationResult::Scalar(value),
                ResultFields::Structural(value) => {
                    OperationResult::Structural(crate::SlabItem::new(value.into_owned()))
                }
            },
        }
    }
}

struct ColdOperation {
    id: OperationId,
    static_reach_binding: Option<u32>,
    required_contract: Option<ContractId>,
    suspension_crossing: Option<SuspensionCrossingId>,
}
const COLD: u16 = 1;
const QUALIFIED: u16 = 2;
const WIDE_RESULT: u16 = 4;
const WIDE_A: u16 = 8;
const WIDE_B: u16 = 16;
const SECRET_RESULT: u16 = 32;

const WIDE_PRIMARY: u8 = 1;
// Upper flag bits of a stored terminator describe the enclosing block.
const EXTENDED_COUNTS: u8 = 64;
const WIDE_BLOCK: u8 = 128;

impl WaveBodySlab {
    fn narrow(&mut self, raw: u64, flags: &mut u16, bit: u16) -> u32 {
        match u32::try_from(raw) {
            Ok(id) => id,
            Err(_) => {
                *flags |= bit;
                push(&mut self.wide_ids, raw)
            }
        }
    }
    fn expand(&self, id: u32, flags: u16, bit: u16) -> u64 {
        if flags & bit == 0 {
            u64::from(id)
        } else {
            self.wide_ids[id as usize]
        }
    }
}
impl OpRow {
    pub fn decode_operation(&self, slab: &WaveBodySlab) -> Operation {
        self.header(slab).into_operation(self.decode_kind(slab))
    }
    pub fn header<'body>(&self, slab: &'body WaveBodySlab) -> OperationHeader<'body> {
        let metadata = (self.flags & COLD != 0).then(|| &slab.cold_op_meta[self.id as usize]);
        let id = metadata.map_or_else(
            || OperationId::new(self.id.into()).expect("operation identity"),
            |cold| cold.id,
        );
        let result = match self.result_kind {
            0 => ResultFields::Unit,
            1 => {
                let (raw, qualifications) = if self.flags & QUALIFIED == 0 {
                    (self.result_id, ScalarQualificationSetId::ZERO)
                } else {
                    slab.op_quals[self.result_id as usize]
                };
                let secrecy = if self.flags & SECRET_RESULT != 0 {
                    semantic_vocabulary::ScalarSecrecy::Secret
                } else {
                    semantic_vocabulary::ScalarSecrecy::Public
                };
                ResultFields::Scalar(ValueDeclaration {
                    id: ValueId::new(slab.expand(raw, self.flags, WIDE_RESULT))
                        .expect("value identity"),
                    qualifications,
                    scalar_type: CompactScalarType(self.result_meta).decode(slab),
                    secrecy,
                })
            }
            2 => ResultFields::Structural(std::borrow::Cow::Borrowed(
                &slab.structural_results[self.result_meta as usize],
            )),
            tag => panic!("invalid result tag {tag}"),
        };
        OperationHeader {
            id,
            result,

            static_reach_binding: metadata.and_then(|cold| cold.static_reach_binding),
            required_contract: metadata.and_then(|cold| cold.required_contract),
            suspension_crossing: metadata.and_then(|cold| cold.suspension_crossing),
        }
    }
}

/// Borrowed columns common to the builder and the wire traversal.
pub struct BlockFields<'body> {
    pub id: BlockId,
    pub parameters: &'body [ValueDeclaration],
    pub structural_parameters: &'body [StructuralParameterDeclaration],
    pub erased_scalar_formals: &'body [ValueDeclaration],
    pub erased_proof_formals: &'body [ErasedProofFormal],
    pub assembly_exit: Option<&'body AssemblyExitConstraint>,
}
fn sparse<T>(column: &[(u32, T)], wave_block: u32) -> Option<&T> {
    column
        .binary_search_by_key(&wave_block, |entry| entry.0)
        .ok()
        .map(|index| &column[index].1)
}
impl WaveBodySlab {
    /// Wave index matching [`MachineBodySpan::slab`] for spans issued by this slab.
    #[inline]
    pub const fn index(&self) -> u32 {
        self.index
    }

    #[inline]
    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    #[inline]
    pub fn op_count(&self) -> usize {
        self.ops.len()
    }

    /// Refuse a span issued by another wave instead of reading unrelated rows.
    fn check_owner(&self, span: MachineBodySpan) {
        assert_eq!(span.slab, self.index, "body span belongs to another wave");
    }
    /// The machine's block rows in publication order.
    pub fn blocks(&self, span: MachineBodySpan) -> &[BlockRow] {
        self.check_owner(span);
        Span32 {
            start: span.blocks_start,
            len: span.blocks_len,
        }
        .slice(&self.blocks)
    }
    /// The machine's operation rows across all of its blocks.
    pub fn ops(&self, span: MachineBodySpan) -> &[OpRow] {
        self.check_owner(span);
        Span32 {
            start: span.ops_start,
            len: span.ops_len,
        }
        .slice(&self.ops)
    }
    pub fn block_ops(&self, block: &BlockRow) -> &[OpRow] {
        Span32 {
            start: block.ops_start,
            len: block.ops_len,
        }
        .slice(&self.ops)
    }
    pub fn terminator<'row>(&self, block: &'row BlockRow) -> &'row TermRow {
        &block.term
    }
    /// The declarations of one block, by its position within the machine.
    pub fn block_fields(&self, span: MachineBodySpan, position: usize) -> BlockFields<'_> {
        let row = &self.blocks(span)[position];
        let wave_block = span.blocks_start + offset(position);
        let raw = if row.term.flags & WIDE_BLOCK == 0 {
            row.id.into()
        } else {
            self.wide_ids[row.id as usize]
        };
        let (scalar_len, structural_len) = if row.term.flags & EXTENDED_COUNTS == 0 {
            (row.params_len.into(), row.struct_params_len.into())
        } else {
            *sparse(&self.oversized_blocks, wave_block).expect("extended parameter counts")
        };
        let (scalars, proofs) = sparse(&self.block_erased_formals, wave_block)
            .copied()
            .unwrap_or_default();
        BlockFields {
            id: BlockId::new(raw).expect("block identity"),
            parameters: Span32 {
                start: row.params_start,
                len: scalar_len,
            }
            .slice(&self.block_scalar_params),
            structural_parameters: Span32 {
                start: row.struct_params_start,
                len: structural_len,
            }
            .slice(&self.block_struct_params),
            erased_scalar_formals: scalars.slice(&self.erased_scalars),
            erased_proof_formals: proofs.slice(&self.erased_proofs),
            assembly_exit: sparse(&self.block_asm_exits, wave_block),
        }
    }
    pub fn materialize_blocks(&self, span: MachineBodySpan) -> Vec<Block> {
        self.blocks(span)
            .iter()
            .enumerate()
            .map(|(position, row)| {
                let fields = self.block_fields(span, position);
                Block {
                    id: fields.id,
                    parameters: fields.parameters.to_vec().into(),
                    structural_parameters: fields.structural_parameters.to_vec().into(),
                    erased_scalar_formals: fields.erased_scalar_formals.to_vec().into(),
                    erased_proof_formals: fields.erased_proof_formals.to_vec().into(),
                    assembly_exit: fields.assembly_exit.cloned(),
                    terminator: row.term.decode_terminator(self),
                    operations: self
                        .block_ops(row)
                        .iter()
                        .map(|operation| operation.decode_operation(self))
                        .collect(),
                }
            })
            .collect()
    }
}

/// Flat wave-slab body storage attached to [`crate::Psi`].
///
/// `slabs` holds immutable shared [`WaveBodySlab`] waves (`slab.index() == position`),
/// and `spans` maps each `Psi::machines` slot to its [`MachineBodySpan`].
/// Boxed slices keep empty modules allocation-free and avoid bare `Vec` fields.
#[derive(Default, Clone)]
pub struct WaveBodyTable {
    slabs: Box<[std::sync::Arc<WaveBodySlab>]>,
    spans: Box<[MachineBodySpan]>,
}

const _: () = assert!(size_of::<WaveBodyTable>() == 32);

impl std::fmt::Debug for WaveBodyTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let total_blocks: usize = self.slabs.iter().map(|slab| slab.block_count()).sum();
        let total_ops: usize = self.slabs.iter().map(|slab| slab.op_count()).sum();
        formatter
            .debug_struct("WaveBodyTable")
            .field("slabs", &self.slabs.len())
            .field("spans", &self.spans.len())
            .field("total_blocks", &total_blocks)
            .field("total_ops", &total_ops)
            .finish()
    }
}

impl PartialEq for WaveBodyTable {
    fn eq(&self, other: &Self) -> bool {
        if self.spans != other.spans || self.slabs.len() != other.slabs.len() {
            return false;
        }
        let mut needs_content_check = false;
        for (left_slab, right_slab) in self.slabs.iter().zip(other.slabs.iter()) {
            if !std::sync::Arc::ptr_eq(left_slab, right_slab) {
                if left_slab.index() != right_slab.index()
                    || left_slab.block_count() != right_slab.block_count()
                    || left_slab.op_count() != right_slab.op_count()
                {
                    return false;
                }
                needs_content_check = true;
            }
        }
        if !needs_content_check {
            return true;
        }
        for &span in &self.spans {
            if span.is_empty() {
                continue;
            }
            let slab_index = span.slab as usize;
            let left_slab = &self.slabs[slab_index];
            let right_slab = &other.slabs[slab_index];
            if std::sync::Arc::ptr_eq(left_slab, right_slab) {
                continue;
            }
            if left_slab.materialize_blocks(span) != right_slab.materialize_blocks(span) {
                return false;
            }
        }
        true
    }
}

impl Eq for WaveBodyTable {}

impl WaveBodyTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct a wave-body table from finished slabs and per-machine spans.
    ///
    /// Panics if any slab's `index()` does not match its slot in `slabs` or if
    /// any non-empty span references an out-of-range slab.
    pub fn from_parts(
        slabs: Vec<std::sync::Arc<WaveBodySlab>>,
        spans: Vec<MachineBodySpan>,
    ) -> Self {
        for (position, slab) in slabs.iter().enumerate() {
            assert_eq!(
                slab.index() as usize,
                position,
                "wave body slab index must match its position in WaveBodyTable"
            );
        }
        for &span in &spans {
            if !span.is_empty() {
                assert!(
                    (span.slab as usize) < slabs.len(),
                    "machine body span references missing wave slab"
                );
            }
        }
        Self {
            slabs: slabs.into_boxed_slice(),
            spans: spans.into_boxed_slice(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.slabs.is_empty() && self.spans.is_empty()
    }

    #[inline]
    pub fn slabs(&self) -> &[std::sync::Arc<WaveBodySlab>] {
        &self.slabs
    }

    #[inline]
    pub fn spans(&self) -> &[MachineBodySpan] {
        &self.spans
    }

    #[inline]
    pub fn slab(&self, index: u32) -> Option<&WaveBodySlab> {
        self.slabs.get(index as usize).map(std::sync::Arc::as_ref)
    }

    #[inline]
    pub fn span(&self, machine_slot: usize) -> Option<MachineBodySpan> {
        self.spans.get(machine_slot).copied()
    }

    #[inline]
    pub fn machine_body(&self, machine_slot: usize) -> Option<(&WaveBodySlab, MachineBodySpan)> {
        let span = self.span(machine_slot)?;
        let slab = self.slab(span.slab)?;
        Some((slab, span))
    }

    pub fn materialize_blocks(&self, machine_slot: usize) -> Option<Vec<Block>> {
        let (slab, span) = self.machine_body(machine_slot)?;
        Some(slab.materialize_blocks(span))
    }
}
