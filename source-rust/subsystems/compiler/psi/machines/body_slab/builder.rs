//! Append machine bodies to one wave.
//!
//! [`WaveBodyBuilder::push_blocks`] packs an existing block list. Lowering can
//! also stream rows directly: build and push each operation row, end the block
//! with its terminator row, then end the machine.
use super::{
    BlockFields, BlockRow, COLD, ColdOperation, EXTENDED_COUNTS, MachineBodySpan, OpRow,
    OperationHeader, QUALIFIED, ResultFields, SECRET_RESULT, Span32, TermPayload, TermRow,
    WIDE_BLOCK, WIDE_RESULT, WaveBodySlab, append, kinds::OperationPayload, offset, push,
};
use crate::{Block, OperationKind, Terminator};

/// An element type stored in exactly one side column of the wave. The trait is not
/// nameable outside this module, so a finished slab stays immutable.
pub trait SideColumn: Clone {
    fn column(slab: &mut WaveBodySlab) -> &mut Vec<Self>;
}
macro_rules! side_columns {
    ($($column:ident: $element:ty,)*) => {
        $(impl SideColumn for $element {
            fn column(slab: &mut WaveBodySlab) -> &mut Vec<Self> {
                &mut slab.$column
            }
        })*
    };
}
side_columns! {
    path_segments: crate::StructuralPathSegment,
    canonical_paths: semantic_vocabulary::CanonicalStructuralPathSegment,
    value_ids: semantic_vocabulary::ValueId,
    structural_args: crate::StructuralArgument,
    scalar_terms: semantic_vocabulary::ScalarTerm,
    proof_terms: semantic_vocabulary::ProofTerm,
    claim_transfers: crate::ClaimTransfer,
    crash_buckets: crate::CrashRouteBucket,
    obligations: semantic_vocabulary::ObligationId,
    evidence: crate::OutcomeSpecificCallEvidence,
    receipts: crate::CompletionReceipt,
    cleanup: crate::TerminalAffineCleanupAction,
    claims: semantic_vocabulary::ClaimId,
    cases: crate::StructuralCaseSuccessorEdge,
    returned_claims: crate::StructuralResultClaimBinding,
    guards: crate::CrashPredicateTerm,
    scalar_fields: crate::ScalarCaseField,
    record_fields: crate::RecordFieldInitializer,
    derivations: crate::ContentTransformationDerivation,
    bytes: u8,
    domains: semantic_vocabulary::StructuralDomainId,
}

/// Appends machines to one wave in the order they are finished. Block and
/// operation order is preserved exactly.
///
/// A producer that fails partway through a machine must discard the builder:
/// the unfinished rows cannot be published or absorbed by another machine.
pub struct WaveBodyBuilder {
    columns: WaveBodySlab,
    /// Where the open machine's rows begin. The lengths stay zero until it ends.
    machine: MachineBodySpan,
    machine_types_start: usize,
    block_ops_start: u32,
}
impl WaveBodyBuilder {
    /// Start an empty wave. Every span it issues carries `slab`.
    pub fn new(slab: u32) -> Self {
        Self::recycle(slab, WaveBodySlab::default())
    }
    /// Start an empty wave in the column capacity of a retired one.
    pub fn recycle(slab: u32, mut columns: WaveBodySlab) -> Self {
        columns.clear();
        columns.index = slab;
        Self {
            columns,
            machine: MachineBodySpan {
                slab,
                blocks_start: 0,
                blocks_len: 0,
                ops_start: 0,
                ops_len: 0,
            },
            machine_types_start: 0,
            block_ops_start: 0,
        }
    }
    /// Check that no earlier machine was left unfinished.
    pub fn begin_machine(&self) {
        assert!(
            self.columns.blocks.len() == self.machine.blocks_start as usize
                && self.columns.ops.len() == self.machine.ops_start as usize,
            "unfinished machine body"
        );
    }
    /// Append one whole machine from its block list.
    pub fn push_blocks(&mut self, blocks: &[Block]) -> MachineBodySpan {
        self.begin_machine();
        self.columns.blocks.reserve(blocks.len());
        self.columns
            .ops
            .reserve(blocks.iter().map(|block| block.operations.len()).sum());
        for block in blocks {
            for operation in &block.operations {
                self.push_operation(operation.into(), &operation.kind);
            }
            let term = self.terminator_row(&block.terminator);
            self.finish_block(
                BlockFields {
                    id: block.id,
                    parameters: &block.parameters,
                    structural_parameters: &block.structural_parameters,
                    erased_scalar_formals: &block.erased_scalar_formals,
                    erased_proof_formals: &block.erased_proof_formals,
                    assembly_exit: block.assembly_exit.as_ref(),
                },
                term,
            );
        }
        self.finish_machine()
    }
    /// Append payload elements and return their span for a payload field.
    pub fn append<Element: SideColumn>(&mut self, elements: &[Element]) -> Span32 {
        append(Element::column(&mut self.columns), elements)
    }
    /// Pack an operation row. Its position is fixed later by [`Self::push_op_row`].
    pub fn operation_row(&mut self, header: OperationHeader<'_>, kind: &OperationKind) -> OpRow {
        let mut row = self.header_row(header);
        row.pack_kind(&mut self.columns, kind);
        row
    }
    /// Pack an operation row whose variable-length fields are already in the wave.
    pub fn payload_operation_row(
        &mut self,
        header: OperationHeader<'_>,
        payload: impl OperationPayload,
    ) -> OpRow {
        let mut row = self.header_row(header);
        row.tag = payload.op_tag() as u8;
        row.operand_a = payload.store(&mut self.columns);
        row
    }
    /// Append a row built by this builder to the open block.
    pub fn push_op_row(&mut self, row: OpRow) {
        assert!(
            row.op_tag().is_some() && row.result_kind <= 2,
            "invalid operation row"
        );
        self.columns.ops.push(row);
    }
    pub fn push_operation(&mut self, header: OperationHeader<'_>, kind: &OperationKind) {
        let row = self.operation_row(header, kind);
        self.push_op_row(row);
    }
    /// Pack a terminator row for [`Self::finish_block`].
    pub fn terminator_row(&mut self, terminator: &Terminator) -> TermRow {
        self.columns.pack_term(terminator)
    }
    /// Pack a terminator row whose variable-length fields are already in the
    /// wave. `primary` is the condition of a conditional, the source place of a
    /// structural case, and the edge of every other terminator.
    pub fn payload_terminator_row(&mut self, primary: u64, payload: TermPayload) -> TermRow {
        assert_ne!(primary, 0, "terminator identity");
        self.columns.pack_term_payload(primary, payload)
    }
    /// End the open block. It owns every operation pushed since the previous block.
    pub fn finish_block(&mut self, fields: BlockFields<'_>, mut term: TermRow) {
        assert!(
            term.term_tag().is_some() && term.flags & (EXTENDED_COUNTS | WIDE_BLOCK) == 0,
            "invalid terminator row"
        );
        let columns = &mut self.columns;
        let wave_block = offset(columns.blocks.len());
        let scalars = append(&mut columns.block_scalar_params, fields.parameters);
        let structural = append(
            &mut columns.block_struct_params,
            fields.structural_parameters,
        );
        if !fields.erased_scalar_formals.is_empty() || !fields.erased_proof_formals.is_empty() {
            let erased = (
                append(&mut columns.erased_scalars, fields.erased_scalar_formals),
                append(&mut columns.erased_proofs, fields.erased_proof_formals),
            );
            columns.block_erased_formals.push((wave_block, erased));
        }
        if let Some(exit) = fields.assembly_exit {
            columns.block_asm_exits.push((wave_block, exit.clone()));
        }
        let id = match u32::try_from(fields.id.get()) {
            Ok(raw) => raw,
            Err(_) => {
                term.flags |= WIDE_BLOCK;
                push(&mut columns.wide_ids, fields.id.get())
            }
        };
        // Both counts escape together when either one exceeds its narrow field.
        let (params_len, struct_params_len) =
            match (u16::try_from(scalars.len), u16::try_from(structural.len)) {
                (Ok(scalar), Ok(structural)) => (scalar, structural),
                _ => {
                    term.flags |= EXTENDED_COUNTS;
                    columns
                        .oversized_blocks
                        .push((wave_block, (scalars.len, structural.len)));
                    (0, 0)
                }
            };
        let ops_end = offset(columns.ops.len());
        columns.blocks.push(BlockRow {
            id,
            ops_start: self.block_ops_start,
            ops_len: ops_end - self.block_ops_start,
            params_start: scalars.start,
            params_len,
            struct_params_len,
            struct_params_start: structural.start,
            term,
        });
        self.block_ops_start = ops_end;
    }
    /// End the open machine. It owns every block finished since the previous machine.
    pub fn finish_machine(&mut self) -> MachineBodySpan {
        let blocks_end = offset(self.columns.blocks.len());
        let ops_end = offset(self.columns.ops.len());
        assert_eq!(self.block_ops_start, ops_end, "unfinished block");
        let span = MachineBodySpan {
            blocks_len: blocks_end - self.machine.blocks_start,
            ops_len: ops_end - self.machine.ops_start,
            ..self.machine
        };
        self.machine.blocks_start = blocks_end;
        self.machine.ops_start = ops_end;
        self.machine_types_start = self.columns.wide_scalar_types.len();
        span
    }
    /// Publish the wave.
    pub fn finish(self) -> WaveBodySlab {
        self.begin_machine();
        self.columns
    }
    /// Pack everything except the kind. The tag stays invalid until the caller fills it in.
    fn header_row(&mut self, header: OperationHeader<'_>) -> OpRow {
        let columns = &mut self.columns;
        let mut row = OpRow {
            id: 0,
            tag: u8::MAX,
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
                    &mut columns.cold_op_meta,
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
                row.result_id = columns.narrow(value.id.get(), &mut row.flags, WIDE_RESULT);
                row.result_meta = columns
                    .pack_scalar(value.scalar_type, self.machine_types_start)
                    .0;
                if value.secrecy.is_secret() {
                    row.flags |= SECRET_RESULT;
                }
                if !value.qualifications.is_empty() {
                    row.flags |= QUALIFIED;
                    row.result_id =
                        push(&mut columns.op_quals, (row.result_id, value.qualifications));
                }
            }
            ResultFields::Structural(value) => {
                row.result_kind = 2;
                row.result_id = columns.narrow(value.place.get(), &mut row.flags, WIDE_RESULT);
                row.result_meta = push(&mut columns.structural_results, value.into_owned());
            }
        }
        row
    }
}
