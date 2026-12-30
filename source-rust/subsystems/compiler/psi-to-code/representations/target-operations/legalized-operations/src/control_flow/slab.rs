//! Function-local legalized operations. IDs in the hot row are the low
//! words of semantic IDs. The cold metadata preserves their full width.
//! cold_meta_idx precedes the aligned payload to avoid two padding holes.
use super::*;
use operation_evidence::provenance::{EffectLink, OwnershipEvent};
use semantic_vocabulary::{IntegerValue, OperationId, ValueId};
use std::{ops::Range, sync::Arc};
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegalizedOp32 {
    pub operation_id: u32,
    pub op_tag: u16,
    pub flags: u16,
    pub result_vreg_or_val: u32,
    pub args_start: u32,
    pub args_len: u16,
    pub cold_idx: u16,
    pub cold_meta_idx: u32,
    pub payload_or_imm: u64,
}
const _: () =
    assert!(std::mem::size_of::<LegalizedOp32>() == 32 && !std::mem::needs_drop::<LegalizedOp32>());

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedOpMeta {
    pub operation: OperationId,
    pub definition_site: Option<LegalizedValueDefinition>,
    pub effect: EffectLink,
    pub work_range: Range<u32>,
    pub ownership_range: Range<u32>,
    args_end: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LegalizedSlab {
    // Block declarations, terminators and contracts. Instruction vectors
    // are empty while the columns own the body.
    header: Option<LegalizedScalarFunction>,
    comparisons: Vec<(
        LegalizedScalarComparison,
        semantic_vocabulary::ClosedScalarType,
        semantic_vocabulary::ClosedScalarType,
    )>,
    exact: Vec<(
        crate::LegalizedExactIntegerOperator,
        semantic_vocabulary::ObligationId,
        optimization_core::AcceptedObligationFactIdentity,
    )>,
    pub has_float_result: bool,
    pub has_unsigned_power_of_two: bool,
    pub has_interrupt_install: bool,
    pub has_constants: bool,
    pub has_conversion_candidate: bool,
    pub has_packed_op: bool,
    pub ops: Vec<LegalizedOp32>,
    pub block_ranges: Vec<Range<u32>>,
    pub args: Vec<ValueId>,
    pub op_meta: Vec<LegalizedOpMeta>,
    pub work_pool: Vec<WorkSettlement>,
    pub ownership_pool: Vec<OwnershipEvent>,
    pub cold_calls: Vec<Arc<LegalizedScalarCall>>,
    pub cold_foreign_calls: Vec<Arc<LegalizedNormalizedForeignCall>>,
    pub cold_structural: Vec<LegalizedScalarInstructionKind>,
    pub wide_constants: Vec<IntegerValue>,
}

fn offset(length: usize) -> u32 {
    u32::try_from(length).expect("legalized column exceeds u32")
}
fn append<T: Clone>(pool: &mut Vec<T>, values: &[T]) -> Range<u32> {
    let start = offset(pool.len());
    pool.extend_from_slice(values);
    start..offset(pool.len())
}
use LegalizedScalarInstructionKind as Kind;

// One tag per source variant. New variants must choose a storage class.
macro_rules! legalized_tags {
    ($($structural:ident),*) => {
        #[repr(u16)]
        #[derive(Clone, Copy)]
        enum Tag {
            Constant, Call, NormalizedForeignCall, BooleanNot, BitwiseNot,
            WrappingAdd, WrappingSubtract, WrappingMultiply, WrappingShiftLeft,
            WrappingShiftRight, BitwiseAnd, BitwiseOr, BitwiseXor,
            Compare, ExactBinary, BoundarySettlement, $($structural),*
        }

        fn tag(kind: &Kind) -> Tag {
            match kind {
                Kind::Constant(_) => Tag::Constant,
                Kind::Call(_) => Tag::Call,
                Kind::NormalizedForeignCall(_) => Tag::NormalizedForeignCall,
                Kind::BooleanNot { .. } => Tag::BooleanNot,
                Kind::BitwiseNot { .. } => Tag::BitwiseNot,
                Kind::WrappingAdd { .. } => Tag::WrappingAdd,
                Kind::WrappingSubtract { .. } => Tag::WrappingSubtract,
                Kind::WrappingMultiply { .. } => Tag::WrappingMultiply,
                Kind::WrappingShiftLeft { .. } => Tag::WrappingShiftLeft,
                Kind::WrappingShiftRight { .. } => Tag::WrappingShiftRight,
                Kind::BitwiseAnd { .. } => Tag::BitwiseAnd,
                Kind::BitwiseOr { .. } => Tag::BitwiseOr,
                Kind::BitwiseXor { .. } => Tag::BitwiseXor,
                Kind::Compare { .. } => Tag::Compare,
                Kind::ExactBinary { .. } => Tag::ExactBinary,
                Kind::BoundarySettlement(_) => Tag::BoundarySettlement,
                $(Kind::$structural { .. } => Tag::$structural,)*
            }
        }
    }
}

impl LegalizedSlab {
    fn encode(&mut self, kind: Kind) -> (Tag, u64, u16) {
        let opcode = tag(&kind);
        let (payload, flags) = if let Kind::Constant(value) = kind {
            match value {
                IntegerValue::Signed(number) if i64::try_from(number).is_ok() => (number as u64, 1),
                IntegerValue::Unsigned(number) if u64::try_from(number).is_ok() => {
                    (number as u64, 2)
                }
                IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => {
                    self.wide_constants.push(value);
                    ((self.wide_constants.len() - 1) as u64, 3)
                }
            }
        } else if let Kind::Call(call) = kind {
            self.cold_calls.push(call);
            ((self.cold_calls.len() - 1) as u64, 0)
        } else if let Kind::NormalizedForeignCall(call) = kind {
            self.cold_foreign_calls.push(call);
            ((self.cold_foreign_calls.len() - 1) as u64, 0)
        } else if let Kind::Compare {
            predicate,
            operand_type,
            right_operand_type,
            ..
        } = kind
        {
            self.comparisons
                .push((predicate, operand_type, right_operand_type));
            ((self.comparisons.len() - 1) as u64, 0)
        } else if let Kind::ExactBinary {
            operator,
            obligation,
            accepted_fact,
            ..
        } = kind
        {
            self.exact.push((operator, obligation, accepted_fact));
            ((self.exact.len() - 1) as u64, 0)
        } else if opcode as u16 >= Tag::BoundarySettlement as u16 {
            self.cold_structural.push(kind);
            ((self.cold_structural.len() - 1) as u64, 0)
        } else {
            (0, 0)
        };
        (opcode, payload, flags)
    }
}

legalized_tags!(
    InstallStaticInterrupt,
    StaticInterrupt,
    AccessLifecycle,
    EstablishActivationClaim,
    ReleaseActivationClaim,
    SplitActivationClaim,
    MergeActivationClaim,
    CoreResidentStore,
    CoreResidentLoad,
    CoreResidentProject,
    EstablishNativeCodeLayout,
    ProgramImageAddress,
    MachineAddress,
    ObserveStorageLocation,
    ActivateTaskRegister,
    ReloadSegmentDescriptors,
    ReadSegmentSelector,
    ReadTaskRegister,
    GlobalDescriptorTable,
    FxState,
    RegisterAccess,
    PortWrite,
    AccessorScalarAccess,
    AtomicFence,
    SelectMachine,
    FloatResultPolicy,
    AtomicAccess,
    IeeeFloatCompare,
    IeeeFloatClassify,
    NearestIeeeFloatArithmetic,
    EstablishByteSequenceConcatenation,
    PackedIntegerUnary,
    PackedIntegerBinary,
    PackedFloatUnary,
    PackedFloatBinary,
    PackedIntegerTernary,
    PackedFloatTernary,
    EstablishStructuralArray,
    EstablishScalarArray,
    EstablishRecord,
    EstablishZeroedStructural,
    EstablishStructuralLocal,
    EstablishCase,
    EstablishAccessReference,
    ElementViewFixedArray,
    BorrowAt,
    UpgradeMutability,
    EstablishReference,
    ReleaseReference,
    EstablishPrimitiveLocal,
    PrimitiveLocalStore,
    PrimitiveScalarRead,
    StructuralScalarFieldRead,
    StructuralByteSequenceFieldRead,
    StructuralByteSequenceFieldLength,
    ByteSequenceStore,
    StructuralByteSequenceFieldStore,
    StructuralByteViewFieldStore,
    StructuralByteSequenceFieldByteStore,
    StructuralCaseMembership,
    StructuralLeafCopy,
    StoreStructuralField,
    DecomposeStructuralValue,
    EstablishTrivialAffineLocal,
    WriteOnlyPrimitiveStore,
    HostedWriteByteI32,
    AlphaConsoleReadByte,
    AlphaConsoleWriteByte,
    StructuralScalarFieldStore,
    EstablishByteSequenceLiteral,
    ByteSequenceSubslice,
    ByteSequenceWrite,
    ByteSequenceRead,
    ByteSequenceLength,
    ByteSequencePredicate,
    ByteSequenceEqual,
    EstablishElementView,
    ElementViewWrite,
    ElementViewSubslice,
    ElementViewRead,
    ElementViewLength,
    IntegerWiden,
    ScalarRepresentationView,
    IntegerExactCast,
    SaturatingBinary,
    TrappingBinary,
    TrappingConvert,
    WrappingRemainder,
    WrappingDivide,
    ExactShiftLeft,
    ExactShiftRight,
    BitOp
);

impl LegalizedSlab {
    pub fn header(&self) -> &LegalizedScalarFunction {
        self.header
            .as_ref()
            .expect("missing legalized function header")
    }

    pub fn with_capacity(blocks: usize, operations: usize) -> Self {
        Self {
            ops: Vec::with_capacity(operations),
            op_meta: Vec::with_capacity(operations),
            block_ranges: Vec::with_capacity(blocks),
            ..Self::default()
        }
    }

    pub fn finish_block(&mut self) {
        let start = self.block_ranges.last().map_or(0, |range| range.end);
        self.block_ranges.push(start..offset(self.ops.len()));
    }

    pub fn finish(mut self, header: LegalizedScalarFunction) -> Self {
        assert!(self.header.is_none());
        assert_eq!(header.blocks.len(), self.block_ranges.len());
        assert_eq!(
            self.block_ranges.last().map_or(0, |range| range.end),
            offset(self.ops.len())
        );
        assert!(
            header
                .blocks
                .iter()
                .all(|block| block.instructions.is_empty())
        );
        self.header = Some(header);
        self
    }

    pub fn from_function(function: &LegalizedScalarFunction) -> Self {
        Self::take_function(function.clone())
    }

    /// Transfer a finished worker body without duplicating structural payloads.
    pub fn take_function(mut function: LegalizedScalarFunction) -> Self {
        let count = function
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let mut slab = Self::with_capacity(function.blocks.len(), count);
        for block in &mut function.blocks {
            for instruction in std::mem::take(&mut block.instructions) {
                slab.push_owned(instruction);
            }
            slab.finish_block();
        }
        slab.finish(function)
    }

    /// Restore the existing stage interface once, in canonical block order.
    pub fn into_function(mut self) -> LegalizedScalarFunction {
        let mut function = self
            .header
            .take()
            .expect("missing legalized function header");
        assert_eq!(function.blocks.len(), self.block_ranges.len());
        let mut structural = std::mem::take(&mut self.cold_structural)
            .into_iter()
            .enumerate();
        // Share one empty work/ownership slice per function instead of allocating
        // two empty `Arc` headers on the heap for every single legalized operation.
        let empty_work: Arc<[WorkSettlement]> = Arc::from([]);
        let empty_ownership: Arc<[OwnershipEvent]> = Arc::from([]);
        for (block, range) in function.blocks.iter_mut().zip(&self.block_ranges) {
            let count = (range.end - range.start) as usize;
            let mut instructions = Vec::with_capacity(count);
            for index in range.start..range.end {
                instructions.push(self.view(index as usize).decode_with_empty(
                    &empty_work,
                    &empty_ownership,
                    |expected| {
                        let (actual, kind) =
                            structural.next().expect("missing structural operation");
                        assert_eq!(actual, expected);
                        kind
                    },
                ));
            }
            block.instructions = instructions;
        }
        assert_eq!(structural.len(), 0);
        function
    }

    pub fn push(&mut self, instruction: &LegalizedScalarInstruction) {
        self.push_owned(instruction.clone());
    }

    pub fn push_owned(&mut self, instruction: LegalizedScalarInstruction) {
        let args_start = offset(self.args.len());
        instruction.visit_scalar_operands(|value| self.args.push(value));
        let args_end = offset(self.args.len());
        let (tag, payload_or_imm, flags) = self.encode(instruction.kind);
        self.has_interrupt_install |= matches!(tag, Tag::InstallStaticInterrupt);
        self.has_constants |= matches!(tag, Tag::Constant);
        self.has_conversion_candidate |= matches!(
            tag,
            Tag::IntegerWiden
                | Tag::IntegerExactCast
                | Tag::StructuralScalarFieldRead
                | Tag::PrimitiveScalarRead
                | Tag::ByteSequenceLength
                | Tag::ElementViewLength
        );
        self.has_packed_op |= matches!(
            tag,
            Tag::PackedIntegerUnary
                | Tag::PackedIntegerBinary
                | Tag::PackedIntegerTernary
                | Tag::PackedFloatUnary
                | Tag::PackedFloatBinary
                | Tag::PackedFloatTernary
        );
        if let Some(result) = instruction.result {
            self.has_float_result |= matches!(
                result.scalar_type,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
            );
            self.has_unsigned_power_of_two |=
                matches!(tag, Tag::Constant) && flags == 2 && payload_or_imm.is_power_of_two();
        }
        let cold_meta_idx = offset(self.op_meta.len());
        self.op_meta.push(LegalizedOpMeta {
            operation: instruction.operation,
            definition_site: instruction.result,
            effect: instruction.effect,
            work_range: append(&mut self.work_pool, &instruction.work),
            ownership_range: append(&mut self.ownership_pool, &instruction.ownership),
            args_end,
        });
        self.ops.push(LegalizedOp32 {
            operation_id: instruction.operation.get() as u32,
            op_tag: tag as u16,
            flags,
            result_vreg_or_val: instruction
                .result
                .map_or(0, |result| result.value.get() as u32),
            args_start,
            args_len: u16::try_from(args_end - args_start).unwrap_or(u16::MAX),
            cold_idx: u16::try_from(payload_or_imm).unwrap_or(u16::MAX),
            payload_or_imm,
            cold_meta_idx,
        });
    }
    /// Release operation pools and move deferred contracts to the selected function.
    pub fn into_header(self) -> Option<LegalizedScalarFunction> {
        self.header
    }

    /// Check the partition and all handles before any worker follows them.
    pub fn checked_header(&self) -> Option<&LegalizedScalarFunction> {
        let header = self.header.as_ref()?;
        if self.block_ranges.len() != header.blocks.len() || self.ops.len() != self.op_meta.len() {
            return None;
        }
        let mut next = 0;
        for range in &self.block_ranges {
            if range.start != next || range.end < next {
                return None;
            }
            next = range.end;
        }
        if next as usize != self.ops.len() {
            return None;
        }
        let mut args_start = 0;
        let mut structural = 0;
        for (position, row) in self.ops.iter().enumerate() {
            let meta = self.op_meta.get(row.cold_meta_idx as usize)?;
            let args = self
                .args
                .get(row.args_start as usize..meta.args_end as usize)?;
            if row.cold_meta_idx as usize != position
                || row.args_start != args_start
                || row.args_len != u16::try_from(args.len()).unwrap_or(u16::MAX)
                || meta.work_range.start > meta.work_range.end
                || meta.work_range.end as usize > self.work_pool.len()
                || meta.ownership_range.start > meta.ownership_range.end
                || meta.ownership_range.end as usize > self.ownership_pool.len()
            {
                return None;
            }
            args_start = meta.args_end;
            let opcode = row.op_tag;
            let index = if opcode == Tag::Constant as u16 && matches!(row.flags, 1 | 2) {
                // Inline literals are full-width even on narrow hosts.
                0
            } else {
                usize::try_from(row.payload_or_imm).ok()?
            };
            if opcode == Tag::Constant as u16 {
                if !args.is_empty()
                    || !(matches!(row.flags, 1 | 2)
                        || (row.flags == 3 && index < self.wide_constants.len()))
                {
                    return None;
                }
            } else if opcode == Tag::Call as u16 {
                self.cold_calls.get(index)?;
            } else if opcode == Tag::NormalizedForeignCall as u16 {
                self.cold_foreign_calls.get(index)?;
            } else if opcode >= Tag::BoundarySettlement as u16 {
                if index != structural || tag(self.cold_structural.get(index)?) as u16 != opcode {
                    return None;
                }
                structural += 1;
            } else {
                let arity = if opcode <= Tag::BitwiseNot as u16 {
                    1
                } else {
                    2
                };
                if args.len() != arity
                    || (opcode == Tag::Compare as u16 && index >= self.comparisons.len())
                    || (opcode == Tag::ExactBinary as u16 && index >= self.exact.len())
                {
                    return None;
                }
            }
        }
        (args_start as usize == self.args.len() && structural == self.cold_structural.len())
            .then_some(header)
    }

    pub fn block_ops(&self, block: usize) -> &[LegalizedOp32] {
        let range = &self.block_ranges[block];
        &self.ops[range.start as usize..range.end as usize]
    }

    #[inline]
    pub fn block_op_range(&self, block: usize) -> Range<usize> {
        let range = &self.block_ranges[block];
        range.start as usize..range.end as usize
    }

    #[inline]
    pub fn block_op_count(&self, block: usize) -> usize {
        let range = &self.block_ranges[block];
        (range.end - range.start) as usize
    }

    #[inline]
    pub fn op_meta(&self, row: &LegalizedOp32) -> &LegalizedOpMeta {
        &self.op_meta[row.cold_meta_idx as usize]
    }

    #[inline]
    pub fn op_args(&self, row: &LegalizedOp32) -> &[ValueId] {
        let meta = &self.op_meta[row.cold_meta_idx as usize];
        &self.args[row.args_start as usize..meta.args_end as usize]
    }

    pub fn structural(&self, row: &LegalizedOp32) -> Option<&LegalizedScalarInstructionKind> {
        (row.op_tag >= Tag::BoundarySettlement as u16)
            .then(|| &self.cold_structural[row.payload_or_imm as usize])
    }

    pub fn call(&self, row: &LegalizedOp32) -> Option<&LegalizedScalarCall> {
        (row.op_tag == Tag::Call as u16)
            .then(|| self.cold_calls[row.payload_or_imm as usize].as_ref())
    }

    pub fn constant(&self, row: &LegalizedOp32) -> Option<IntegerValue> {
        (row.op_tag == Tag::Constant as u16).then(|| match row.flags {
            1 => IntegerValue::Signed(row.payload_or_imm as i64 as i128),
            2 => IntegerValue::Unsigned(row.payload_or_imm as u128),
            3 => self.wide_constants[row.payload_or_imm as usize],
            invalid => panic!("invalid constant format {invalid}"),
        })
    }

    pub fn view(&self, index: usize) -> LegalizedOpView<'_> {
        let row = &self.ops[index];
        let meta = &self.op_meta[row.cold_meta_idx as usize];
        let slice = |range: &Range<u32>| range.start as usize..range.end as usize;
        LegalizedOpView {
            row,
            meta,
            args: &self.args[row.args_start as usize..meta.args_end as usize],
            work: &self.work_pool[slice(&meta.work_range)],
            ownership: &self.ownership_pool[slice(&meta.ownership_range)],
            slab: self,
        }
    }
}
pub struct LegalizedOpView<'a> {
    pub row: &'a LegalizedOp32,
    pub meta: &'a LegalizedOpMeta,
    pub args: &'a [ValueId],
    pub work: &'a [WorkSettlement],
    pub ownership: &'a [OwnershipEvent],
    slab: &'a LegalizedSlab,
}
impl LegalizedOpView<'_> {
    pub fn materialize(&self) -> LegalizedScalarInstruction {
        self.decode(|index| self.slab.cold_structural[index].clone())
    }

    fn decode(&self, structural: impl FnOnce(usize) -> Kind) -> LegalizedScalarInstruction {
        let empty_work: Arc<[WorkSettlement]> = Arc::from([]);
        let empty_ownership: Arc<[OwnershipEvent]> = Arc::from([]);
        self.decode_with_empty(&empty_work, &empty_ownership, structural)
    }

    fn decode_with_empty(
        &self,
        empty_work: &Arc<[WorkSettlement]>,
        empty_ownership: &Arc<[OwnershipEvent]>,
        structural: impl FnOnce(usize) -> Kind,
    ) -> LegalizedScalarInstruction {
        let kind = self.decode_kind(structural);
        LegalizedScalarInstruction {
            operation: self.meta.operation,
            result: self.meta.definition_site,
            kind,
            effect: self.meta.effect,
            work: if self.work.is_empty() {
                Arc::clone(empty_work)
            } else {
                self.work.into()
            },
            ownership: if self.ownership.is_empty() {
                Arc::clone(empty_ownership)
            } else {
                self.ownership.into()
            },
        }
    }

    fn decode_kind(&self, structural: impl FnOnce(usize) -> Kind) -> Kind {
        let payload = self.row.payload_or_imm;
        let index = payload as usize;
        match self.row.op_tag {
            tag if tag == Tag::Constant as u16 => {
                Kind::Constant(self.slab.constant(self.row).expect("constant tag"))
            }
            tag if tag == Tag::Call as u16 => Kind::Call(self.slab.cold_calls[index].clone()),
            tag if tag == Tag::NormalizedForeignCall as u16 => {
                Kind::NormalizedForeignCall(self.slab.cold_foreign_calls[index].clone())
            }
            tag if tag == Tag::BooleanNot as u16 => Kind::BooleanNot {
                operand: self.args[0],
            },
            tag if tag == Tag::BitwiseNot as u16 => Kind::BitwiseNot {
                operand: self.args[0],
            },
            tag if tag == Tag::WrappingAdd as u16 => Kind::WrappingAdd {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::WrappingSubtract as u16 => Kind::WrappingSubtract {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::WrappingMultiply as u16 => Kind::WrappingMultiply {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::WrappingShiftLeft as u16 => Kind::WrappingShiftLeft {
                value: self.args[0],
                count: self.args[1],
            },
            tag if tag == Tag::WrappingShiftRight as u16 => Kind::WrappingShiftRight {
                value: self.args[0],
                count: self.args[1],
            },
            tag if tag == Tag::BitwiseAnd as u16 => Kind::BitwiseAnd {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::BitwiseOr as u16 => Kind::BitwiseOr {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::BitwiseXor as u16 => Kind::BitwiseXor {
                left: self.args[0],
                right: self.args[1],
            },
            tag if tag == Tag::Compare as u16 => {
                let (predicate, operand_type, right_operand_type) = self.slab.comparisons[index];
                Kind::Compare {
                    predicate,
                    operand_type,
                    right_operand_type,
                    left: self.args[0],
                    right: self.args[1],
                }
            }
            tag if tag == Tag::ExactBinary as u16 => {
                let (operator, obligation, accepted_fact) = self.slab.exact[index];
                Kind::ExactBinary {
                    operator,
                    obligation,
                    accepted_fact,
                    left: self.args[0],
                    right: self.args[1],
                }
            }
            opcode => {
                let kind = structural(index);
                assert_eq!(tag(&kind) as u16, opcode);
                kind
            }
        }
    }
}

/// Random access to a block without allocating instruction storage.
#[derive(Clone, Copy)]
pub enum NativeRows<'a> {
    Source(&'a [LegalizedScalarInstruction]),
    Slab(&'a LegalizedSlab, &'a [LegalizedOp32]),
}

impl<'a> NativeRows<'a> {
    pub fn len(self) -> usize {
        match self {
            Self::Source(rows) => rows.len(),
            Self::Slab(_, rows) => rows.len(),
        }
    }
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    pub fn slice(self, range: std::ops::Range<usize>) -> Self {
        match self {
            Self::Source(rows) => Self::Source(&rows[range]),
            Self::Slab(slab, rows) => Self::Slab(slab, &rows[range]),
        }
    }
    pub fn at(self, index: usize) -> NativeRow<'a> {
        match self {
            Self::Source(rows) => NativeRow::from(&rows[index]),
            Self::Slab(slab, rows) => {
                let row = &rows[index];
                let meta = slab.op_meta(row);
                NativeRow {
                    operation: meta.operation,
                    result: meta.definition_site,
                    effect: meta.effect,
                    work: &slab.work_pool
                        [meta.work_range.start as usize..meta.work_range.end as usize],
                    ownership: &slab.ownership_pool
                        [meta.ownership_range.start as usize..meta.ownership_range.end as usize],
                    input: Input::Slab(slab, row),
                }
            }
        }
    }
    pub fn iter(self) -> impl DoubleEndedIterator<Item = NativeRow<'a>> + ExactSizeIterator {
        (0..self.len()).map(move |index| self.at(index))
    }
}

#[derive(Clone, Copy)]
enum Input<'a> {
    Source(&'a LegalizedScalarInstruction),
    Slab(&'a LegalizedSlab, &'a LegalizedOp32),
}

#[derive(Clone, Copy)]
pub struct NativeRow<'a> {
    input: Input<'a>,
    pub operation: OperationId,
    pub result: Option<LegalizedValueDefinition>,
    pub effect: EffectLink,
    pub work: &'a [WorkSettlement],
    pub ownership: &'a [OwnershipEvent],
}

impl<'a> From<&'a LegalizedScalarInstruction> for NativeRow<'a> {
    fn from(row: &'a LegalizedScalarInstruction) -> Self {
        Self {
            input: Input::Source(row),
            operation: row.operation,
            result: row.result,
            effect: row.effect,
            work: &row.work,
            ownership: &row.ownership,
        }
    }
}

impl<'a> From<&NativeRow<'a>> for NativeRow<'a> {
    fn from(row: &NativeRow<'a>) -> Self {
        *row
    }
}
/// Shared empty evidence for the leaf emitters that require an owned row.
#[derive(Default)]
pub struct EmissionScratch {
    work: Arc<[WorkSettlement]>,
    ownership: Arc<[OwnershipEvent]>,
}
impl<'a> NativeRow<'a> {
    pub fn call(self) -> Option<&'a LegalizedScalarCall> {
        match self.input {
            Input::Source(row) => {
                if let Kind::Call(call) = &row.kind {
                    Some(call)
                } else {
                    None
                }
            }
            Input::Slab(slab, row) => slab.call(row),
        }
    }
    pub fn instruction(
        self,
        scratch: &EmissionScratch,
    ) -> std::borrow::Cow<'a, LegalizedScalarInstruction> {
        match self.input {
            Input::Source(row) => std::borrow::Cow::Borrowed(row),
            Input::Slab(slab, row) => {
                std::borrow::Cow::Owned(slab.view(row.cold_meta_idx as usize).decode_with_empty(
                    &scratch.work,
                    &scratch.ownership,
                    |index| slab.cold_structural[index].clone(),
                ))
            }
        }
    }
    pub fn structural_result(self) -> Option<&'a terminal_psi::StructuralOperationResult> {
        match self.input {
            Input::Source(row) => row.kind.get_structural_result(),
            Input::Slab(slab, row) if row.op_tag == Tag::Call as u16 => {
                slab.call(row)?.structural_result.as_ref()
            }
            Input::Slab(slab, row) if row.op_tag == Tag::NormalizedForeignCall as u16 => slab
                .cold_foreign_calls[row.payload_or_imm as usize]
                .result
                .structural_home()?
                .operation_result()
                .map(|(_, result)| result),
            Input::Slab(slab, row) => slab.structural(row)?.get_structural_result(),
        }
    }

    pub fn constant(self) -> Option<IntegerValue> {
        match self.input {
            Input::Source(row) => {
                if let Kind::Constant(value) = row.kind {
                    Some(value)
                } else {
                    None
                }
            }
            Input::Slab(slab, row) => slab.constant(row),
        }
    }

    pub fn structural(self) -> Option<&'a Kind> {
        match self.input {
            Input::Source(row) => {
                (tag(&row.kind) as u16 >= Tag::BoundarySettlement as u16).then_some(&row.kind)
            }
            Input::Slab(slab, row) => slab.structural(row),
        }
    }
    pub fn kind(self) -> std::borrow::Cow<'a, Kind> {
        use std::borrow::Cow;
        match self.input {
            Input::Source(row) => Cow::Borrowed(&row.kind),
            Input::Slab(slab, row) => match slab.structural(row) {
                Some(kind) => Cow::Borrowed(kind),
                None => Cow::Owned(
                    slab.view(row.cold_meta_idx as usize)
                        .decode_kind(|_| unreachable!("structural kind already borrowed")),
                ),
            },
        }
    }
    pub fn visit_scalar_operands(self, mut visit: impl FnMut(ValueId)) {
        match self.input {
            Input::Source(row) => row.visit_scalar_operands(visit),
            Input::Slab(slab, row) => slab.op_args(row).iter().copied().for_each(&mut visit),
        }
    }
    pub fn references_value(self, value: ValueId) -> bool {
        match self.input {
            Input::Source(row) => row.references_value(value),
            Input::Slab(slab, row) => slab.op_args(row).contains(&value),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn function_round_trip_preserves_calls_and_contracts() {
        for plan in [
            crate::tests::call_aware_plan(),
            crate::tests::scalar_call_unit_plan(),
        ] {
            for function in plan.scalar_functions {
                let slab = LegalizedSlab::from_function(&function);
                for (index, block) in function.blocks.iter().enumerate() {
                    let rows = slab.block_ops(index);
                    assert_eq!(slab.checked_header(), Some(slab.header()));
                    for (view, original) in NativeRows::Slab(&slab, rows)
                        .iter()
                        .zip(&block.instructions)
                    {
                        assert_eq!(
                            view.structural_result(),
                            original.kind.get_structural_result()
                        );
                        assert_eq!(view.kind().as_ref(), &original.kind);
                        assert_eq!(view.work, original.work.as_ref());
                        assert_eq!(view.ownership, original.ownership.as_ref());
                    }
                    assert_eq!(rows.len(), block.instructions.len());
                    for (row, original) in rows.iter().zip(&block.instructions) {
                        let call = if let Kind::Call(call) = &original.kind {
                            Some(call.as_ref())
                        } else {
                            None
                        };
                        assert_eq!(slab.call(row), call);
                        assert_eq!(
                            slab.view(row.cold_meta_idx as usize).materialize(),
                            *original
                        );
                    }
                }
                assert_eq!(slab.into_function(), function);
            }
        }
    }

    #[test]
    fn ordered_operands_effects_and_wide_literals() {
        let operation = OperationId::new(1).unwrap();
        let left = ValueId::new(2).unwrap();
        let right = ValueId::new(3).unwrap();
        let mut slab = LegalizedSlab::default();
        for kind in [
            Kind::WrappingSubtract { left, right },
            Kind::WrappingShiftRight {
                value: left,
                count: right,
            },
            Kind::Constant(IntegerValue::Unsigned(u128::MAX)),
            Kind::Constant(IntegerValue::Signed(-7)),
        ] {
            let instruction = LegalizedScalarInstruction {
                operation,
                result: None,
                kind,
                work: Arc::from([WorkSettlement {
                    site: operation.into(),
                    units: 11,
                }]),
                effect: EffectLink {
                    input: 4,
                    output: 5,
                },
                ownership: Arc::from([]),
            };
            slab.push(&instruction);
            assert_eq!(slab.view(slab.ops.len() - 1).materialize(), instruction);
        }
        assert_eq!(slab.view(0).args, &[left, right]);
    }
}
