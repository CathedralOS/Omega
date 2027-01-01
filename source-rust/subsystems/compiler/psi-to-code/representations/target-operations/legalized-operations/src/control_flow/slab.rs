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
    pub has_float_param: bool,
    pub has_unsigned_power_of_two: bool,
    pub has_interrupt_install: bool,
    pub has_constants: bool,
    pub has_conversion_candidate: bool,
    pub has_packed_op: bool,
    pub has_byte_slice_op: bool,
    pub has_establish_scalar_array: bool,
    pub has_byte_sequence_read: bool,
    pub has_scalar_field_read: bool,
    pub has_byte_bound_op: bool,
    pub has_compare: bool,
    pub has_ranged_scalar_result: bool,
    pub has_ranged_scalar_param: bool,
    pub has_conditional_terminator: bool,
    pub has_invoke_or_cleanup_terminator: bool,
    pub has_structural_place: bool,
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
    /// Secret scalar identities and packed lane types retained for selection.
    pub secret_values: operation_operands::values::SecretValues,
}

impl LegalizedSlab {
    #[inline]
    pub fn has_secret_values(&self) -> bool {
        !self.secret_values.is_empty()
    }

    #[inline]
    pub fn is_secret_value(&self, value: ValueId) -> bool {
        self.secret_values.scalars.binary_search(&value).is_ok()
    }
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

        impl<'a> NativeOpKind<'a> {
            #[inline]
            pub fn from_kind(kind: &'a LegalizedScalarInstructionKind) -> Self {
                match kind {
                    Kind::Constant(value) => Self::Constant(*value),
                    Kind::Call(call) => Self::Call(call.as_ref()),
                    Kind::NormalizedForeignCall(call) => Self::NormalizedForeignCall(call.as_ref()),
                    Kind::BooleanNot { operand } => Self::BooleanNot { operand: *operand },
                    Kind::BitwiseNot { operand } => Self::BitwiseNot { operand: *operand },
                    Kind::WrappingAdd { left, right } => Self::WrappingAdd {
                        left: *left,
                        right: *right,
                    },
                    Kind::WrappingSubtract { left, right } => Self::WrappingSubtract {
                        left: *left,
                        right: *right,
                    },
                    Kind::WrappingMultiply { left, right } => Self::WrappingMultiply {
                        left: *left,
                        right: *right,
                    },
                    Kind::WrappingShiftLeft { value, count } => Self::WrappingShiftLeft {
                        value: *value,
                        count: *count,
                    },
                    Kind::WrappingShiftRight { value, count } => Self::WrappingShiftRight {
                        value: *value,
                        count: *count,
                    },
                    Kind::BitwiseAnd { left, right } => Self::BitwiseAnd {
                        left: *left,
                        right: *right,
                    },
                    Kind::BitwiseOr { left, right } => Self::BitwiseOr {
                        left: *left,
                        right: *right,
                    },
                    Kind::BitwiseXor { left, right } => Self::BitwiseXor {
                        left: *left,
                        right: *right,
                    },
                    Kind::Compare {
                        predicate,
                        operand_type,
                        right_operand_type,
                        left,
                        right,
                    } => Self::Compare {
                        predicate: *predicate,
                        operand_type,
                        right_operand_type,
                        left: *left,
                        right: *right,
                    },
                    Kind::ExactBinary {
                        operator,
                        left,
                        right,
                        obligation,
                        accepted_fact,
                    } => Self::ExactBinary {
                        operator: *operator,
                        left: *left,
                        right: *right,
                        obligation: *obligation,
                        accepted_fact,
                    },
                    Kind::BoundarySettlement(_) $(| Kind::$structural { .. })* => {
                        Self::Structural(kind)
                    }
                }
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
    ScalarSelect,
    ScalarClassify,
    ScalarDeclassify,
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
    BitOp,
    WideIntegerConstant
);

impl LegalizedSlab {
    pub fn header(&self) -> &LegalizedScalarFunction {
        self.header
            .as_ref()
            .expect("missing legalized function header")
    }

    pub fn header_mut(&mut self) -> &mut LegalizedScalarFunction {
        self.header
            .as_mut()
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
        self.has_structural_place = header.structural.is_some();
        for parameter in &header.parameters {
            if matches!(
                parameter.scalar_type,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
            ) {
                self.has_float_param = true;
            }
            if is_ranged_scalar_type(parameter.scalar_type) {
                self.has_ranged_scalar_param = true;
            }
        }
        for block in &header.blocks {
            for parameter in &block.parameters {
                if matches!(
                    parameter.scalar_type,
                    semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
                ) {
                    self.has_float_param = true;
                }
                if is_ranged_scalar_type(parameter.scalar_type) {
                    self.has_ranged_scalar_param = true;
                }
            }
            match &block.terminator {
                LegalizedScalarTerminator::Conditional { .. } => {
                    self.has_conditional_terminator = true;
                }
                LegalizedScalarTerminator::InvokeNoNormal { .. }
                | LegalizedScalarTerminator::ExternalCompletion { .. }
                | LegalizedScalarTerminator::ReturnCleanup { .. } => {
                    self.has_invoke_or_cleanup_terminator = true;
                }
                LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                    if !self.has_ranged_scalar_param {
                        self.has_ranged_scalar_param = cases.iter().any(|case| {
                            case.payloads
                                .iter()
                                .any(|payload| is_ranged_scalar_type(payload.parameter.scalar_type))
                        });
                    }
                }
                LegalizedScalarTerminator::Jump { .. }
                | LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit { .. }
                | LegalizedScalarTerminator::Return(_) => {}
            }
        }
        self.header = Some(header);
        self
    }

    #[inline]
    pub fn has_structural_ops(&self) -> bool {
        !self.cold_structural.is_empty()
    }

    #[inline]
    pub fn op_count(&self) -> usize {
        self.ops.len()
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
        self.has_byte_slice_op |= matches!(
            tag,
            Tag::EstablishByteSequenceLiteral
                | Tag::EstablishByteSequenceConcatenation
                | Tag::ByteSequenceSubslice
                | Tag::ByteSequenceWrite
                | Tag::ByteSequenceRead
                | Tag::ByteSequenceLength
                | Tag::ByteSequencePredicate
                | Tag::ByteSequenceEqual
                | Tag::ByteSequenceStore
                | Tag::StructuralByteSequenceFieldRead
                | Tag::StructuralByteSequenceFieldLength
                | Tag::StructuralByteSequenceFieldStore
                | Tag::StructuralByteViewFieldStore
                | Tag::StructuralByteSequenceFieldByteStore
        );
        self.has_establish_scalar_array |= matches!(tag, Tag::EstablishScalarArray);
        self.has_byte_sequence_read |= matches!(tag, Tag::ByteSequenceRead);
        self.has_scalar_field_read |= matches!(
            tag,
            Tag::StructuralScalarFieldRead | Tag::PrimitiveScalarRead
        );
        self.has_byte_bound_op |= matches!(
            tag,
            Tag::ByteSequenceRead
                | Tag::ByteSequenceWrite
                | Tag::StructuralByteSequenceFieldRead
                | Tag::StructuralByteSequenceFieldByteStore
                | Tag::ByteSequenceLength
        );
        self.has_compare |= matches!(tag, Tag::Compare);
        if let Some(result) = instruction.result {
            self.has_float_result |= matches!(
                result.scalar_type,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
            );
            self.has_ranged_scalar_result |= is_ranged_scalar_type(result.scalar_type);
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
        LegalizedScalarInstruction {
            operation: self.meta.operation,
            result: self.meta.definition_site,
            kind: self.decode_kind(|index| self.slab.cold_structural[index].clone()),
            effect: self.meta.effect,
            work: self.work.into(),
            ownership: self.ownership.into(),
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
pub struct NativeRows<'a>(pub(crate) &'a LegalizedSlab, pub(crate) &'a [LegalizedOp32]);
impl<'a> NativeRows<'a> {
    pub fn len(self) -> usize {
        self.1.len()
    }
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
    pub fn slice(self, range: std::ops::Range<usize>) -> Self {
        Self(self.0, &self.1[range])
    }
    pub fn at(self, index: usize) -> NativeRow<'a> {
        let Self(slab, rows) = self;
        let row = &rows[index];
        let meta = slab.op_meta(row);
        NativeRow {
            operation: meta.operation,
            result: meta.definition_site,
            effect: meta.effect,
            work: &slab.work_pool[meta.work_range.start as usize..meta.work_range.end as usize],
            ownership: &slab.ownership_pool
                [meta.ownership_range.start as usize..meta.ownership_range.end as usize],
            slab,
            row,
        }
    }
    #[inline]
    pub fn slab(self) -> &'a LegalizedSlab {
        self.0
    }
    pub fn iter(self) -> impl DoubleEndedIterator<Item = NativeRow<'a>> + ExactSizeIterator {
        (0..self.len()).map(move |index| self.at(index))
    }
}

#[inline]
fn is_ranged_scalar_type(scalar_type: semantic_vocabulary::ClosedScalarType) -> bool {
    match scalar_type {
        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
        | semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ) => true,
        semantic_vocabulary::ClosedScalarType::Integer(integer) => {
            integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed && integer.bits() <= 64
        }
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
        | semantic_vocabulary::ClosedScalarType::Callable(_) => false,
    }
}

/// Zero-decode, `Copy` view over a legalized operation's kind.
/// Inline scalar variants carry operands directly from `LegalizedOp32` and side
/// tables without cloning `Arc` calls or materializing a full `Kind` enum;
/// structural variants borrow directly from `LegalizedSlab::cold_structural`.
#[derive(Clone, Copy)]
pub enum NativeOpKind<'a> {
    Constant(IntegerValue),
    Call(&'a LegalizedScalarCall),
    NormalizedForeignCall(&'a LegalizedNormalizedForeignCall),
    BooleanNot {
        operand: ValueId,
    },
    BitwiseNot {
        operand: ValueId,
    },
    WrappingAdd {
        left: ValueId,
        right: ValueId,
    },
    WrappingSubtract {
        left: ValueId,
        right: ValueId,
    },
    WrappingMultiply {
        left: ValueId,
        right: ValueId,
    },
    WrappingShiftLeft {
        value: ValueId,
        count: ValueId,
    },
    WrappingShiftRight {
        value: ValueId,
        count: ValueId,
    },
    BitwiseAnd {
        left: ValueId,
        right: ValueId,
    },
    BitwiseOr {
        left: ValueId,
        right: ValueId,
    },
    BitwiseXor {
        left: ValueId,
        right: ValueId,
    },
    Compare {
        predicate: LegalizedScalarComparison,
        operand_type: &'a semantic_vocabulary::ClosedScalarType,
        right_operand_type: &'a semantic_vocabulary::ClosedScalarType,
        left: ValueId,
        right: ValueId,
    },
    ExactBinary {
        operator: crate::LegalizedExactIntegerOperator,
        left: ValueId,
        right: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: &'a optimization_core::AcceptedObligationFactIdentity,
    },
    Structural(&'a LegalizedScalarInstructionKind),
}

const _: () = assert!(
    !std::mem::needs_drop::<NativeOpKind<'_>>() && std::mem::size_of::<NativeOpKind<'_>>() <= 48
);

#[derive(Clone, Copy)]
pub struct NativeRow<'a> {
    slab: &'a LegalizedSlab,
    row: &'a LegalizedOp32,
    pub operation: OperationId,
    pub result: Option<LegalizedValueDefinition>,
    pub effect: EffectLink,
    pub work: &'a [WorkSettlement],
    pub ownership: &'a [OwnershipEvent],
}

impl<'a> From<&NativeRow<'a>> for NativeRow<'a> {
    fn from(row: &NativeRow<'a>) -> Self {
        *row
    }
}
impl<'a> NativeRow<'a> {
    #[inline]
    pub fn op_tag(self) -> u16 {
        self.row.op_tag
    }
    #[inline]
    pub fn is_call(self) -> bool {
        self.op_tag() == Tag::Call as u16
    }
    #[inline]
    pub fn is_constant(self) -> bool {
        self.op_tag() == Tag::Constant as u16
    }
    #[inline]
    pub fn is_compare(self) -> bool {
        self.op_tag() == Tag::Compare as u16
    }
    #[inline]
    pub fn is_const(self) -> bool {
        self.is_constant()
    }
    #[inline]
    pub fn is_foreign_call(self) -> bool {
        self.op_tag() == Tag::NormalizedForeignCall as u16
    }
    #[inline]
    pub fn is_structural(self) -> bool {
        self.op_tag() >= Tag::BoundarySettlement as u16
    }
    #[inline]
    pub fn scalar_result(self) -> Option<LegalizedValueDefinition> {
        self.result
    }
    #[inline]
    pub fn args(self) -> &'a [ValueId] {
        self.slab.op_args(self.row)
    }
    #[inline]
    pub fn imm_u64(self) -> Option<u64> {
        (self.row.op_tag == Tag::Constant as u16 && self.row.flags == 2)
            .then_some(self.row.payload_or_imm)
    }
    #[inline]
    pub fn imm_u64_nonnegative(self) -> Option<u64> {
        if self.row.op_tag != Tag::Constant as u16 {
            return None;
        }
        match self.row.flags {
            1 => u64::try_from(self.row.payload_or_imm as i64).ok(),
            2 => Some(self.row.payload_or_imm),
            3 => match self.slab.wide_constants[self.row.payload_or_imm as usize] {
                IntegerValue::Unsigned(value) => u64::try_from(value).ok(),
                IntegerValue::Signed(value) => u64::try_from(value).ok(),
            },
            _ => None,
        }
    }
    #[inline]
    pub fn boolean_not_operand(self) -> Option<ValueId> {
        (self.row.op_tag == Tag::BooleanNot as u16).then(|| self.args()[0])
    }
    #[inline]
    pub fn compare(
        self,
    ) -> Option<(
        LegalizedScalarComparison,
        semantic_vocabulary::ClosedScalarType,
        semantic_vocabulary::ClosedScalarType,
        ValueId,
        ValueId,
    )> {
        if self.row.op_tag != Tag::Compare as u16 {
            return None;
        }
        let (predicate, operand_type, right_operand_type) =
            self.slab.comparisons[self.row.payload_or_imm as usize];
        let args = self.args();
        Some((
            predicate,
            operand_type,
            right_operand_type,
            args[0],
            args[1],
        ))
    }
    #[inline]
    pub fn exact_binary(
        self,
    ) -> Option<(
        crate::LegalizedExactIntegerOperator,
        ValueId,
        ValueId,
        semantic_vocabulary::ObligationId,
        optimization_core::AcceptedObligationFactIdentity,
    )> {
        if self.row.op_tag != Tag::ExactBinary as u16 {
            return None;
        }
        let (operator, obligation, accepted_fact) =
            self.slab.exact[self.row.payload_or_imm as usize];
        let args = self.args();
        Some((operator, args[0], args[1], obligation, accepted_fact))
    }
    #[inline]
    pub fn bitwise_and_or_xor(self) -> Option<(ValueId, ValueId, bool)> {
        let tag = self.row.op_tag;
        if tag == Tag::BitwiseAnd as u16 {
            let args = self.args();
            Some((args[0], args[1], true))
        } else if tag == Tag::BitwiseOr as u16 || tag == Tag::BitwiseXor as u16 {
            let args = self.args();
            Some((args[0], args[1], false))
        } else {
            None
        }
    }
    #[inline]
    pub fn is_packed_op(self) -> bool {
        (Tag::PackedIntegerUnary as u16..=Tag::PackedFloatTernary as u16).contains(&self.op_tag())
    }
    #[inline]
    pub fn is_byte_sequence_length(self) -> bool {
        self.op_tag() == Tag::ByteSequenceLength as u16
    }
    #[inline]
    pub fn is_byte_sequence_read(self) -> bool {
        self.op_tag() == Tag::ByteSequenceRead as u16
    }
    #[inline]
    pub fn is_scalar_field_read(self) -> bool {
        let tag = self.op_tag();
        tag == Tag::StructuralScalarFieldRead as u16 || tag == Tag::PrimitiveScalarRead as u16
    }
    #[inline]
    pub fn is_exact_or_wrapping_div_rem(self) -> bool {
        let tag = self.op_tag();
        tag == Tag::ExactBinary as u16
            || tag == Tag::ExactShiftLeft as u16
            || tag == Tag::ExactShiftRight as u16
            || tag == Tag::WrappingDivide as u16
            || tag == Tag::WrappingRemainder as u16
    }
    #[inline]
    pub fn is_pure_alu_or_indexed_read(self) -> bool {
        let tag = self.op_tag();
        (Tag::BitwiseNot as u16..=Tag::Compare as u16).contains(&tag)
            || tag == Tag::BitOp as u16
            || tag == Tag::SaturatingBinary as u16
            || tag == Tag::TrappingBinary as u16
            || tag == Tag::IntegerWiden as u16
            || tag == Tag::IntegerExactCast as u16
            || tag == Tag::PrimitiveScalarRead as u16
            || tag == Tag::StructuralScalarFieldRead as u16
            || tag == Tag::ByteSequenceRead as u16
            || tag == Tag::StructuralByteSequenceFieldRead as u16
            || tag == Tag::ElementViewRead as u16
    }
    /// Conservative check for whether this row can mutate pre-existing memory or
    /// invoke a callee. Fails closed (returns `true`) for any unrecognized tag.
    #[inline]
    pub fn is_mem_or_call(self) -> bool {
        let opcode = self.row.op_tag;
        // Fast path for inline scalar ops (`Constant`..=`ExactBinary`).
        if opcode < Tag::BoundarySettlement as u16 {
            return opcode == Tag::Call as u16 || opcode == Tag::NormalizedForeignCall as u16;
        }
        // Exhaustive over every structural `Kind` variant so any new variant
        // must be explicitly classified at compile time.
        let Some(kind) = self.structural() else {
            return true;
        };
        match kind {
            Kind::ProgramImageAddress { .. }
            | Kind::MachineAddress { .. }
            | Kind::ReadSegmentSelector { .. }
            | Kind::ReadTaskRegister { .. }
            | Kind::SelectMachine { .. }
            | Kind::FloatResultPolicy { .. }
            | Kind::IeeeFloatCompare { .. }
            | Kind::NearestIeeeFloatArithmetic { .. }
            | Kind::IeeeFloatClassify { .. }
            | Kind::BoundarySettlement(_)
            | Kind::Constant(_)
            | Kind::WideIntegerConstant { .. }
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. }
            | Kind::ScalarRepresentationView { .. }
            | Kind::ScalarSelect { .. }
            | Kind::ScalarClassify { .. }
            | Kind::ScalarDeclassify { .. }
            | Kind::IntegerExactCast { .. }
            | Kind::SaturatingBinary { .. }
            | Kind::TrappingBinary { .. }
            | Kind::TrappingConvert { .. }
            | Kind::WrappingRemainder { .. }
            | Kind::WrappingDivide { .. }
            | Kind::WrappingAdd { .. }
            | Kind::WrappingSubtract { .. }
            | Kind::WrappingMultiply { .. }
            | Kind::WrappingShiftLeft { .. }
            | Kind::WrappingShiftRight { .. }
            | Kind::ExactShiftLeft { .. }
            | Kind::ExactShiftRight { .. }
            | Kind::ExactBinary { .. }
            | Kind::BitwiseAnd { .. }
            | Kind::BitwiseOr { .. }
            | Kind::BitwiseXor { .. }
            | Kind::BitwiseNot { .. }
            | Kind::BitOp { .. }
            | Kind::Compare { .. }
            | Kind::StructuralScalarFieldRead { .. }
            | Kind::PrimitiveScalarRead { .. }
            | Kind::StructuralCaseMembership { .. }
            | Kind::StructuralByteSequenceFieldRead { .. }
            | Kind::StructuralByteSequenceFieldLength { .. }
            | Kind::ByteSequenceRead { .. }
            | Kind::ByteSequenceLength { .. }
            | Kind::ByteSequenceEqual { .. }
            | Kind::ByteSequencePredicate { .. }
            | Kind::ElementViewRead { .. }
            | Kind::ElementViewLength { .. }
            | Kind::StructuralLeafCopy { .. }
            | Kind::EstablishRecord { .. }
            | Kind::EstablishCase { .. }
            | Kind::EstablishStructuralArray { .. }
            | Kind::EstablishScalarArray { .. }
            | Kind::EstablishZeroedStructural { .. }
            | Kind::EstablishStructuralLocal { .. }
            | Kind::EstablishPrimitiveLocal { .. }
            | Kind::EstablishByteSequenceLiteral { .. }
            | Kind::EstablishByteSequenceConcatenation { .. }
            | Kind::EstablishTrivialAffineLocal { .. }
            | Kind::EstablishNativeCodeLayout { .. }
            | Kind::PackedIntegerUnary { .. }
            | Kind::PackedFloatUnary { .. }
            | Kind::PackedIntegerBinary { .. }
            | Kind::PackedFloatBinary { .. }
            | Kind::PackedIntegerTernary { .. }
            | Kind::PackedFloatTernary { .. } => false,
            Kind::Call(_)
            | Kind::NormalizedForeignCall(_)
            | Kind::StoreStructuralField { .. }
            | Kind::StructuralScalarFieldStore { .. }
            | Kind::WriteOnlyPrimitiveStore { .. }
            | Kind::PrimitiveLocalStore { .. }
            | Kind::ByteSequenceStore { .. }
            | Kind::StructuralByteSequenceFieldStore { .. }
            | Kind::StructuralByteViewFieldStore { .. }
            | Kind::StructuralByteSequenceFieldByteStore { .. }
            | Kind::ByteSequenceWrite { .. }
            | Kind::ElementViewWrite { .. }
            | Kind::EstablishReference { .. }
            | Kind::EstablishAccessReference { .. }
            | Kind::ElementViewFixedArray { .. }
            | Kind::UpgradeMutability { .. }
            | Kind::ByteSequenceSubslice { .. }
            | Kind::ElementViewSubslice { .. }
            | Kind::SplitActivationClaim { .. }
            | Kind::CoreResidentStore { .. }
            | Kind::CoreResidentLoad { .. }
            | Kind::CoreResidentProject { .. }
            | Kind::EstablishElementView { .. }
            | Kind::BorrowAt { .. }
            | Kind::EstablishActivationClaim { .. }
            | Kind::HostedWriteByteI32 { .. }
            | Kind::AlphaConsoleReadByte { .. }
            | Kind::AlphaConsoleWriteByte { .. }
            | Kind::MergeActivationClaim { .. }
            | Kind::ReleaseActivationClaim { .. }
            | Kind::ReleaseReference { .. }
            | Kind::ObserveStorageLocation { .. }
            | Kind::GlobalDescriptorTable { .. }
            | Kind::FxState { .. }
            | Kind::DecomposeStructuralValue { .. }
            | Kind::InstallStaticInterrupt { .. }
            | Kind::StaticInterrupt { .. }
            | Kind::AccessLifecycle { .. }
            | Kind::ActivateTaskRegister { .. }
            | Kind::ReloadSegmentDescriptors { .. }
            | Kind::AccessorScalarAccess { .. }
            | Kind::AtomicAccess { .. }
            | Kind::AtomicFence { .. }
            | Kind::RegisterAccess { .. }
            | Kind::PortWrite { .. } => true,
        }
    }
    #[inline]
    pub fn op_kind(self) -> NativeOpKind<'a> {
        let Self { slab, row, .. } = self;
        let opcode = row.op_tag;
        if opcode >= Tag::BoundarySettlement as u16 {
            return NativeOpKind::Structural(&slab.cold_structural[row.payload_or_imm as usize]);
        }
        let index = row.payload_or_imm as usize;
        match opcode {
            tag if tag == Tag::Constant as u16 => {
                NativeOpKind::Constant(slab.constant(row).expect("constant tag"))
            }
            tag if tag == Tag::Call as u16 => NativeOpKind::Call(slab.cold_calls[index].as_ref()),
            tag if tag == Tag::NormalizedForeignCall as u16 => {
                NativeOpKind::NormalizedForeignCall(slab.cold_foreign_calls[index].as_ref())
            }
            tag if tag == Tag::BooleanNot as u16 => NativeOpKind::BooleanNot {
                operand: self.args()[0],
            },
            tag if tag == Tag::BitwiseNot as u16 => NativeOpKind::BitwiseNot {
                operand: self.args()[0],
            },
            tag if tag == Tag::WrappingAdd as u16 => {
                let args = self.args();
                NativeOpKind::WrappingAdd {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::WrappingSubtract as u16 => {
                let args = self.args();
                NativeOpKind::WrappingSubtract {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::WrappingMultiply as u16 => {
                let args = self.args();
                NativeOpKind::WrappingMultiply {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::WrappingShiftLeft as u16 => {
                let args = self.args();
                NativeOpKind::WrappingShiftLeft {
                    value: args[0],
                    count: args[1],
                }
            }
            tag if tag == Tag::WrappingShiftRight as u16 => {
                let args = self.args();
                NativeOpKind::WrappingShiftRight {
                    value: args[0],
                    count: args[1],
                }
            }
            tag if tag == Tag::BitwiseAnd as u16 => {
                let args = self.args();
                NativeOpKind::BitwiseAnd {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::BitwiseOr as u16 => {
                let args = self.args();
                NativeOpKind::BitwiseOr {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::BitwiseXor as u16 => {
                let args = self.args();
                NativeOpKind::BitwiseXor {
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::Compare as u16 => {
                let (predicate, ref operand_type, ref right_operand_type) = slab.comparisons[index];
                let args = self.args();
                NativeOpKind::Compare {
                    predicate,
                    operand_type,
                    right_operand_type,
                    left: args[0],
                    right: args[1],
                }
            }
            tag if tag == Tag::ExactBinary as u16 => {
                let (operator, obligation, ref accepted_fact) = slab.exact[index];
                let args = self.args();
                NativeOpKind::ExactBinary {
                    operator,
                    left: args[0],
                    right: args[1],
                    obligation,
                    accepted_fact,
                }
            }
            invalid => panic!("invalid legalized op tag {invalid}"),
        }
    }
    #[inline]
    pub fn is_elidable_pure_scalar(self) -> bool {
        use semantic_vocabulary::ClosedScalarType;
        if !self.ownership.is_empty() || !self.result.is_some_and(|result|
            !matches!(result.scalar_type, ClosedScalarType::Integer(integer) if integer.bits() > 64)) {
            return false;
        }
        let tag = self.op_tag();
        self.is_constant()
            || (Tag::BooleanNot as u16..=Tag::Compare as u16).contains(&tag)
            || tag == Tag::BitOp as u16
            || tag == Tag::SaturatingBinary as u16
            || tag == Tag::IntegerWiden as u16
            || tag == Tag::ScalarRepresentationView as u16
    }
    /// The selected contract outlives its source slab and owns one strong reference.
    pub fn call_contract(self) -> Option<&'a Arc<LegalizedScalarCall>> {
        self.is_call()
            .then(|| &self.slab.cold_calls[self.row.payload_or_imm as usize])
    }
    pub fn call_ref(self) -> Option<&'a LegalizedScalarCall> {
        self.slab.call(self.row)
    }
    pub fn call(self) -> Option<&'a LegalizedScalarCall> {
        self.call_ref()
    }
    pub fn foreign_call(self) -> Option<&'a LegalizedNormalizedForeignCall> {
        (self.op_tag() == Tag::NormalizedForeignCall as u16)
            .then(|| self.slab.cold_foreign_calls[self.row.payload_or_imm as usize].as_ref())
    }
    pub fn structural_result(self) -> Option<&'a terminal_psi::StructuralOperationResult> {
        let Self { slab, row, .. } = self;
        if let Some(call) = slab.call(row) {
            return call.structural_result.as_ref();
        }
        if row.op_tag == Tag::NormalizedForeignCall as u16 {
            return slab.cold_foreign_calls[row.payload_or_imm as usize]
                .result
                .structural_home()?
                .operation_result()
                .map(|(_, result)| result);
        }
        self.structural()?.get_structural_result()
    }
    pub fn constant(self) -> Option<IntegerValue> {
        self.slab.constant(self.row)
    }
    pub fn structural(self) -> Option<&'a Kind> {
        self.slab.structural(self.row)
    }
    pub fn kind(self) -> std::borrow::Cow<'a, Kind> {
        use std::borrow::Cow;
        let Self { slab, row, .. } = self;
        match slab.structural(row) {
            Some(kind) => Cow::Borrowed(kind),
            None => Cow::Owned(
                slab.view(row.cold_meta_idx as usize)
                    .decode_kind(|_| unreachable!("structural kind already borrowed")),
            ),
        }
    }
    pub fn visit_scalar_operands(self, visit: impl FnMut(ValueId)) {
        self.slab.op_args(self.row).iter().copied().for_each(visit)
    }
    pub fn references_value(self, value: ValueId) -> bool {
        self.slab.op_args(self.row).contains(&value)
    }
}

impl LegalizedSlab {
    pub fn rows(&self, block: usize) -> NativeRows<'_> {
        NativeRows(self, self.block_ops(block))
    }
    pub fn instructions(&self) -> impl Iterator<Item = NativeRow<'_>> {
        NativeRows(self, &self.ops).iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn slab_rows_preserve_calls_and_contracts() {
        for function in [
            crate::tests::call_aware_fixture(),
            crate::tests::scalar_call_unit_fixture(),
        ] {
            let slab = crate::tests::fixture_slab(function.clone());
            for (index, block) in function.blocks.iter().enumerate() {
                let rows = slab.block_ops(index);
                assert_eq!(slab.checked_header(), Some(slab.header()));
                for (view, original) in slab.rows(index).iter().zip(&block.instructions) {
                    assert_eq!(
                        view.structural_result(),
                        original.kind.get_structural_result()
                    );
                    assert_eq!(
                        view.is_constant(),
                        matches!(original.kind, Kind::Constant(_))
                    );
                    assert_eq!(
                        view.is_compare(),
                        matches!(original.kind, Kind::Compare { .. })
                    );
                    assert_eq!(view.is_call(), matches!(original.kind, Kind::Call(_)));
                    if let Kind::Call(call) = &original.kind {
                        let count = Arc::strong_count(call);
                        assert!(std::ptr::eq(view.call_ref().unwrap(), call.as_ref()));
                        assert!(Arc::ptr_eq(view.call_contract().unwrap(), call));
                        assert_eq!(Arc::strong_count(call), count);
                    }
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
            assert_eq!(slab.header().call_plan, function.call_plan);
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
            Kind::WideIntegerConstant {
                limbs: Arc::from([u64::MAX, 0, 1, 1u64 << 63]),
            },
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

    #[test]
    fn zero_decode_queries_and_body_facts_match_materialized_rows() {
        for function in [
            crate::tests::call_aware_fixture(),
            crate::tests::scalar_call_unit_fixture(),
        ] {
            let slab = crate::tests::fixture_slab(function.clone());
            assert_eq!(slab.has_structural_place, function.structural.is_some());
            assert_eq!(
                slab.has_conditional_terminator,
                function.blocks.iter().any(|block| matches!(
                    block.terminator,
                    LegalizedScalarTerminator::Conditional { .. }
                ))
            );
            assert_eq!(
                slab.has_invoke_or_cleanup_terminator,
                function.blocks.iter().any(|block| matches!(
                    block.terminator,
                    LegalizedScalarTerminator::InvokeNoNormal { .. }
                        | LegalizedScalarTerminator::ExternalCompletion { .. }
                        | LegalizedScalarTerminator::ReturnCleanup { .. }
                ))
            );
            for (block_index, block) in function.blocks.iter().enumerate() {
                let rows = slab.rows(block_index);
                assert!(std::ptr::eq(rows.slab(), &slab));
                for (row, original) in rows.iter().zip(&block.instructions) {
                    assert_eq!(row.scalar_result(), original.result);
                    assert_eq!(row.is_const(), matches!(original.kind, Kind::Constant(_)));
                    assert_eq!(
                        row.is_mem_or_call(),
                        matches!(
                            original.kind,
                            Kind::Call(_) | Kind::NormalizedForeignCall(_)
                        ) || (row.is_structural() && row.is_mem_or_call())
                    );
                    match (row.op_kind(), &original.kind) {
                        (NativeOpKind::Constant(got), Kind::Constant(expected)) => {
                            assert_eq!(got, *expected);
                            let expected_u64 = match expected {
                                IntegerValue::Unsigned(value) => u64::try_from(*value).ok(),
                                IntegerValue::Signed(_) => None,
                            };
                            assert_eq!(row.imm_u64(), expected_u64);
                        }
                        (NativeOpKind::Call(got), Kind::Call(expected)) => {
                            assert!(std::ptr::eq(got, expected.as_ref()));
                            assert!(row.is_mem_or_call());
                        }
                        (
                            NativeOpKind::Compare {
                                predicate,
                                operand_type,
                                right_operand_type,
                                left,
                                right,
                            },
                            Kind::Compare {
                                predicate: exp_pred,
                                operand_type: exp_lhs_ty,
                                right_operand_type: exp_rhs_ty,
                                left: exp_left,
                                right: exp_right,
                            },
                        ) => {
                            assert!(slab.has_compare);
                            assert_eq!(
                                row.compare(),
                                Some((*exp_pred, *exp_lhs_ty, *exp_rhs_ty, *exp_left, *exp_right))
                            );
                            assert_eq!(
                                (predicate, operand_type, right_operand_type, left, right),
                                (*exp_pred, exp_lhs_ty, exp_rhs_ty, *exp_left, *exp_right)
                            );
                        }
                        (NativeOpKind::Structural(got), expected) => {
                            assert!(slab.has_structural_ops());
                            assert_eq!(got, expected);
                        }
                        (got_op, expected) => {
                            assert_eq!(
                                std::mem::discriminant(&got_op),
                                std::mem::discriminant(&NativeOpKind::from_kind(expected))
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn inline_scalar_queries_cover_bitwise_compare_exact_and_fail_closed_header() {
        let operation = OperationId::new(1).unwrap();
        let left = ValueId::new(2).unwrap();
        let right = ValueId::new(3).unwrap();
        let u64_type = semantic_vocabulary::ClosedScalarType::Integer(
            semantic_vocabulary::ClosedIntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .unwrap(),
        );
        let bool_type = semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        );
        let obligation = semantic_vocabulary::ObligationId::new(7).unwrap();
        let accepted_fact =
            optimization_core::AcceptedObligationFactIdentity::from_bytes([7u8; 32]);

        let mut slab = LegalizedSlab::default();
        for (idx, kind) in [
            Kind::Constant(IntegerValue::Unsigned(42)),
            Kind::Constant(IntegerValue::Signed(-5)),
            Kind::BooleanNot { operand: left },
            Kind::BitwiseAnd { left, right },
            Kind::BitwiseOr { left, right },
            Kind::BitwiseXor { left, right },
            Kind::Compare {
                predicate: LegalizedScalarComparison::LessThan,
                operand_type: u64_type,
                right_operand_type: u64_type,
                left,
                right,
            },
            Kind::ExactBinary {
                operator: crate::LegalizedExactIntegerOperator::Add,
                left,
                right,
                obligation,
                accepted_fact,
            },
        ]
        .into_iter()
        .enumerate()
        {
            slab.push_owned(LegalizedScalarInstruction {
                operation: OperationId::new((idx + 1) as u64).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: ValueId::new((idx + 10) as u64).unwrap(),
                    scalar_type: if idx == 2 || idx == 6 {
                        bool_type
                    } else {
                        u64_type
                    },
                    definition_site: operation_evidence::provenance::ValueDefinitionSite::Node {
                        block: semantic_vocabulary::BlockId::new(1).unwrap(),
                        node: idx as u32,
                    },
                }),
                kind,
                effect: EffectLink {
                    input: idx as u64,
                    output: (idx + 1) as u64,
                },
                work: Arc::from([]),
                ownership: Arc::from([]),
            });
        }
        slab.finish_block();
        let rows = slab.rows(0);
        assert_eq!(rows.at(0).imm_u64(), Some(42));
        assert_eq!(rows.at(0).imm_u64_nonnegative(), Some(42));
        assert!(!rows.at(0).is_mem_or_call());
        assert_eq!(rows.at(1).imm_u64(), None);
        assert_eq!(rows.at(1).imm_u64_nonnegative(), None);
        assert_eq!(rows.at(2).boolean_not_operand(), Some(left));
        assert_eq!(rows.at(3).bitwise_and_or_xor(), Some((left, right, true)));
        assert_eq!(rows.at(4).bitwise_and_or_xor(), Some((left, right, false)));
        assert_eq!(rows.at(5).bitwise_and_or_xor(), Some((left, right, false)));
        assert_eq!(
            rows.at(6).compare(),
            Some((
                LegalizedScalarComparison::LessThan,
                u64_type,
                u64_type,
                left,
                right,
            ))
        );
        assert_eq!(
            rows.at(7).exact_binary(),
            Some((
                crate::LegalizedExactIntegerOperator::Add,
                left,
                right,
                obligation,
                accepted_fact,
            ))
        );
        assert!(rows.at(7).is_exact_or_wrapping_div_rem());
        assert!(!rows.at(7).is_mem_or_call());
        assert!(slab.has_constants);
        assert!(slab.has_compare);
        assert!(slab.has_ranged_scalar_result);
        assert!(!slab.has_structural_ops());
        assert!(!slab.has_establish_scalar_array);
        assert!(!slab.has_byte_sequence_read);
        assert!(!slab.has_scalar_field_read);
        // Fail-closed negative twin: a slab without finish(header) must refuse checked_header.
        assert!(slab.checked_header().is_none());
        let _ = operation;
    }
}
