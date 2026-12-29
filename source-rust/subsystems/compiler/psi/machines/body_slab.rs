//! Immutable machine-local columns. Offsets are physical positions, never semantic IDs.
//! A copied row must be interpreted against the slab that produced it.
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
mod kinds;
mod scalar;
mod terms;
pub use kinds::OpTag;
pub use terms::TermTag;
#[cfg(test)]
mod tests;
#[cfg(test)]
use crate as psi;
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
const _: () = {
    assert!(size_of::<Span32>() == 8 && !std::mem::needs_drop::<Span32>());
    assert!(size_of::<CompactScalarType>() == 4 && !std::mem::needs_drop::<CompactScalarType>());
    assert!(size_of::<OpRow>() == 32 && !std::mem::needs_drop::<OpRow>());
    assert!(size_of::<TermRow>() == 24 && !std::mem::needs_drop::<TermRow>());
    assert!(size_of::<BlockRow>() == 48 && !std::mem::needs_drop::<BlockRow>());
};

fn offset(count: usize) -> u32 {
    u32::try_from(count).expect("machine column exceeds u32")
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

#[derive(Default)]
pub struct MachineBodySlab {
    ops: Vec<OpRow>,
    blocks: Vec<BlockRow>,
    wide_scalar_types: Vec<ScalarType>,
    wide_ids: Vec<u64>,
    structural_results: Vec<StructuralOperationResult>,
    op_quals: Vec<(u32, ScalarQualificationSetId)>,
    cold_op_meta: Vec<ColdOperation>,
    i128_consts: Vec<IntegerValue>,
    path_segments: Vec<StructuralPathSegment>,
    canonical_paths: Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    call_payloads: Vec<kinds::CallPayload>,
    value_ids: Vec<ValueId>,
    structural_args: Vec<StructuralArgument>,
    scalar_terms: Vec<ScalarTerm>,
    proof_terms: Vec<ProofTerm>,
    claim_transfers: Vec<ClaimTransfer>,
    crash_buckets: Vec<CrashRouteBucket>,
    obligations: Vec<ObligationId>,
    evidence: Vec<OutcomeSpecificCallEvidence>,
    receipts: Vec<CompletionReceipt>,
    rare_ops: Vec<kinds::RareOp>,
    block_scalar_params: Vec<ValueDeclaration>,
    block_struct_params: Vec<StructuralParameterDeclaration>,
    block_erased_formals: Vec<(usize, (Span32, Span32))>,
    erased_scalars: Vec<ValueDeclaration>,
    erased_proofs: Vec<ErasedProofFormal>,
    block_asm_exits: Vec<(usize, AssemblyExitConstraint)>,
    oversized_blocks: Vec<(usize, (u32, u32))>,
    term_payloads: Vec<terms::TermPayload>,
    cleanup: Vec<crate::TerminalAffineCleanupAction>,
    claims: Vec<semantic_vocabulary::ClaimId>,
    cases: Vec<super::StructuralCaseSuccessorEdge>,
    returned_claims: Vec<super::StructuralResultClaimBinding>,
    guards: Vec<crate::CrashPredicateTerm>,
    scalar_fields: Vec<crate::ScalarCaseField>,
    record_fields: Vec<crate::RecordFieldInitializer>,
    derivations: Vec<crate::ContentTransformationDerivation>,
    bytes: Vec<u8>,
    domains: Vec<semantic_vocabulary::StructuralDomainId>,
}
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

impl MachineBodySlab {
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
    fn pack_operation(&mut self, header: OperationHeader<'_>, kind: &OperationKind) {
        let mut row = OpRow {
            id: 0,
            tag: 0,
            result_kind: 0,
            flags: 0,
            result_id: 0,
            result_meta: 0,
            operand_a: 0,
            operand_b: 0,
            aux: 0,
        };
        let OperationHeader {
            id,
            static_reach_binding,
            required_contract,
            suspension_crossing,
            result,
        } = header;
        row.id = match u32::try_from(id.get()) {
            Ok(raw)
                if static_reach_binding.is_none()
                    && required_contract.is_none()
                    && suspension_crossing.is_none() =>
            {
                raw
            }
            _ => {
                row.flags |= COLD;
                push(
                    &mut self.cold_op_meta,
                    ColdOperation {
                        id,
                        static_reach_binding,
                        required_contract,
                        suspension_crossing,
                    },
                )
            }
        };
        match result {
            ResultFields::Unit => (),
            ResultFields::Scalar(value) => {
                row.result_kind = 1;
                row.result_id = self.narrow(value.id.get(), &mut row.flags, WIDE_RESULT);
                row.result_meta = self.pack_scalar(value.scalar_type).0;
                if !value.qualifications.is_empty() {
                    row.flags |= QUALIFIED;
                    row.result_id = push(&mut self.op_quals, (row.result_id, value.qualifications));
                }
            }
            ResultFields::Structural(value) => {
                row.result_kind = 2;
                row.result_id = self.narrow(value.place.get(), &mut row.flags, WIDE_RESULT);
                row.result_meta = push(&mut self.structural_results, value.into_owned());
            }
        }
        row.pack_kind(self, kind);
        self.ops.push(row)
    }
}
impl OpRow {
    pub fn decode_operation(&self, slab: &MachineBodySlab) -> Operation {
        self.header(slab).into_operation(self.decode_kind(slab))
    }
    pub fn header<'body>(&self, slab: &'body MachineBodySlab) -> OperationHeader<'body> {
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
                ResultFields::Scalar(ValueDeclaration {
                    id: ValueId::new(slab.expand(raw, self.flags, WIDE_RESULT))
                        .expect("value identity"),
                    qualifications,
                    scalar_type: CompactScalarType(self.result_meta).decode(slab),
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
fn sparse<T>(column: &[(usize, T)], slot: usize) -> Option<&T> {
    column
        .binary_search_by_key(&slot, |entry| entry.0)
        .ok()
        .map(|index| &column[index].1)
}
impl MachineBodySlab {
    pub fn ops(&self) -> &[OpRow] {
        &self.ops
    }
    pub fn blocks(&self) -> &[BlockRow] {
        &self.blocks
    }
    pub fn from_blocks(blocks: &[Block]) -> Self {
        let mut slab = Self::default();
        slab.pack_from_blocks(blocks);
        slab
    }
    pub fn clear(&mut self) {
        self.ops.clear();
        self.blocks.clear();
        self.wide_scalar_types.clear();
        self.wide_ids.clear();
        self.structural_results.clear();
        self.op_quals.clear();
        self.cold_op_meta.clear();
        self.i128_consts.clear();
        self.path_segments.clear();
        self.canonical_paths.clear();
        self.call_payloads.clear();
        self.value_ids.clear();
        self.structural_args.clear();
        self.scalar_terms.clear();
        self.proof_terms.clear();
        self.claim_transfers.clear();
        self.crash_buckets.clear();
        self.obligations.clear();
        self.evidence.clear();
        self.receipts.clear();
        self.rare_ops.clear();
        self.block_scalar_params.clear();
        self.block_struct_params.clear();
        self.block_erased_formals.clear();
        self.erased_scalars.clear();
        self.erased_proofs.clear();
        self.block_asm_exits.clear();
        self.oversized_blocks.clear();
        self.term_payloads.clear();
        self.cleanup.clear();
        self.claims.clear();
        self.cases.clear();
        self.returned_claims.clear();
        self.guards.clear();
        self.scalar_fields.clear();
        self.record_fields.clear();
        self.derivations.clear();
        self.bytes.clear();
        self.domains.clear();
    }
    pub fn pack_from_blocks(&mut self, blocks: &[Block]) {
        self.clear();
        self.blocks.reserve(blocks.len());
        self.ops
            .reserve(blocks.iter().map(|block| block.operations.len()).sum());
        let slab = self;
        for block in blocks {
            let start = offset(slab.ops.len());
            for operation in &block.operations {
                slab.pack_operation(operation.into(), &operation.kind);
            }
            slab.finish_block(
                start,
                BlockFields {
                    id: block.id,
                    parameters: &block.parameters,
                    structural_parameters: &block.structural_parameters,
                    erased_scalar_formals: &block.erased_scalar_formals,
                    erased_proof_formals: &block.erased_proof_formals,
                    assembly_exit: block.assembly_exit.as_ref(),
                },
                &block.terminator,
            );
        }
    }
    /// Consume decoded operations one at a time. On error the caller discards the unfinished slab.
    pub fn try_from_rows<Error>(
        count: usize,
        mut read: impl FnMut(&mut BodyBuilder) -> Result<(), Error>,
    ) -> Result<Self, Error> {
        let mut builder = BodyBuilder(Self::default());
        for _ in 0..count {
            read(&mut builder)?;
        }
        Ok(builder.0)
    }
    fn finish_block(&mut self, ops_start: u32, fields: BlockFields<'_>, terminator: &Terminator) {
        let slot = self.blocks.len();
        let params = append(&mut self.block_scalar_params, fields.parameters);
        let structural = append(&mut self.block_struct_params, fields.structural_parameters);
        if !fields.erased_scalar_formals.is_empty() || !fields.erased_proof_formals.is_empty() {
            self.block_erased_formals.push((
                slot,
                (
                    append(&mut self.erased_scalars, fields.erased_scalar_formals),
                    append(&mut self.erased_proofs, fields.erased_proof_formals),
                ),
            ));
        }
        if let Some(exit) = fields.assembly_exit {
            self.block_asm_exits.push((slot, exit.clone()));
        }
        let mut term = self.pack_term(terminator);
        // Upper flag bits describe the enclosing block. Both counts escape together.
        let id = match u32::try_from(fields.id.get()) {
            Ok(raw) => raw,
            Err(_) => {
                term.flags |= 128;
                push(&mut self.wide_ids, fields.id.get())
            }
        };
        let (params_len, struct_params_len) =
            match (u16::try_from(params.len), u16::try_from(structural.len)) {
                (Ok(scalar), Ok(structural)) => (scalar, structural),
                _ => {
                    term.flags |= 64;
                    self.oversized_blocks
                        .push((slot, (params.len, structural.len)));
                    (0, 0)
                }
            };
        self.blocks.push(BlockRow {
            id,
            ops_start,
            ops_len: offset(self.ops.len()) - ops_start,
            params_start: params.start,
            params_len,
            struct_params_len,
            struct_params_start: structural.start,
            term,
        });
    }
    pub fn block_ops(&self, block_slot: usize) -> &[OpRow] {
        let row = self.blocks[block_slot];
        Span32 {
            start: row.ops_start,
            len: row.ops_len,
        }
        .slice(&self.ops)
    }
    pub fn block_fields(&self, slot: usize) -> BlockFields<'_> {
        let row = self.blocks[slot];
        let raw = if row.term.flags & 128 == 0 {
            row.id.into()
        } else {
            self.wide_ids[row.id as usize]
        };
        let (len, structural) = if row.term.flags & 64 == 0 {
            (row.params_len.into(), row.struct_params_len.into())
        } else {
            *sparse(&self.oversized_blocks, slot).expect("extended parameter counts")
        };
        let (scalars, proofs) = sparse(&self.block_erased_formals, slot)
            .copied()
            .unwrap_or_default();
        BlockFields {
            id: BlockId::new(raw).expect("block identity"),
            parameters: Span32 {
                start: row.params_start,
                len,
            }
            .slice(&self.block_scalar_params),
            structural_parameters: Span32 {
                start: row.struct_params_start,
                len: structural,
            }
            .slice(&self.block_struct_params),
            erased_scalar_formals: scalars.slice(&self.erased_scalars),
            erased_proof_formals: proofs.slice(&self.erased_proofs),
            assembly_exit: sparse(&self.block_asm_exits, slot),
        }
    }
    pub fn materialize_blocks(&self) -> Vec<Block> {
        self.blocks
            .iter()
            .enumerate()
            .map(|(slot, row)| {
                let fields = self.block_fields(slot);
                Block {
                    id: fields.id,
                    parameters: fields.parameters.to_vec().into(),
                    structural_parameters: fields.structural_parameters.to_vec().into(),
                    erased_scalar_formals: fields.erased_scalar_formals.to_vec().into(),
                    erased_proof_formals: fields.erased_proof_formals.to_vec().into(),
                    assembly_exit: fields.assembly_exit.cloned(),
                    terminator: row.term.decode_terminator(self),
                    operations: self
                        .block_ops(slot)
                        .iter()
                        .map(|row| row.decode_operation(self))
                        .collect(),
                }
            })
            .collect()
    }
}
#[derive(Default)]
pub struct BodyBuilder(MachineBodySlab);
impl BodyBuilder {
    pub fn push_block<Error>(
        &mut self,
        fields: BlockFields<'_>,
        terminator: &Terminator,
        operations: impl Iterator<Item = Result<(OperationHeader<'static>, OperationKind), Error>>,
    ) -> Result<(), Error> {
        let start = offset(self.0.ops.len());
        for operation in operations {
            let (header, kind) = operation?;
            self.0.pack_operation(header, &kind);
        }
        self.0.finish_block(start, fields, terminator);
        Ok(())
    }
}
