// Public query surface over `ScopedValueRanges` and `BooleanGuards` for runtime demand and instruction selection.

use super::relations::{OrderComparison, ordering};
use super::{
    ClosedScalarType, LegalizedScalarInstructionKind, OperationId, ScopedValueRanges, ValueId,
    ValueRange, fixed_integer_word,
};

impl ScopedValueRanges {
    pub(crate) fn nonnegative_at(&self, operation: OperationId, value: ValueId) -> bool {
        self.range_at_operation(operation, value)
            .is_some_and(ValueRange::is_non_negative)
    }

    /// Read the Boolean established at the comparison's definition. A later
    /// branch that tests this result cannot justify folding its own condition.
    pub(crate) fn decided_comparison<'row>(
        &self,
        instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    ) -> Option<bool> {
        let instruction = instruction.into();
        let LegalizedScalarInstructionKind::Compare {
            operand_type,
            right_operand_type,
            ..
        } = *instruction.kind()
        else {
            return None;
        };
        let result = instruction.result?;
        if result.scalar_type
            != ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        {
            return None;
        }
        if !super::is_ranged_scalar(operand_type) || !super::is_ranged_scalar(right_operand_type) {
            return None;
        }
        let range = self.def_range(result.value)?;
        match (range.min, range.max) {
            (0, 0) => Some(false),
            (1, 1) => Some(true),
            _ => None,
        }
    }

    /// Establish the identity at the exact use, before demanding operands.
    pub(crate) fn unchanged_bitwise_operand<'row>(
        &self,
        instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    ) -> Option<ValueId> {
        let instruction = instruction.into();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let (left, right, intersection) = match *instruction.kind() {
            LegalizedScalarInstructionKind::BitwiseAnd { left, right } => (left, right, true),
            LegalizedScalarInstructionKind::BitwiseOr { left, right }
            | LegalizedScalarInstructionKind::BitwiseXor { left, right } => (left, right, false),
            _ => return None,
        };
        fixed_integer_word(instruction.result?.scalar_type)?;
        for (mask, source) in [(right, left), (left, right)] {
            let Some(bits) = self
                .range_at_operation(instruction.operation, mask)
                .filter(|range| range.min == range.max)
                .and_then(|range| u64::try_from(range.min).ok())
            else {
                continue;
            };
            // OR and XOR preserve every bit with a zero operand. For AND,
            // every bit excluded by the mask must already be zero.
            if !intersection {
                if bits == 0 {
                    return Some(source);
                }
                continue;
            }
            if self
                .range_at_operation(instruction.operation, source)
                .is_some_and(|range| range.masked_bits_are_zero(i128::from(!bits)))
            {
                return Some(source);
            }
        }
        None
    }
}

/// A Boolean pattern such as `match predicate { true -> ... }` lowers to
/// equality with a literal. Resolve that literal once for both CFG analysis
/// and branch selection. Rows are keyed by the comparison's operation.
#[derive(Default, Debug, Clone)]
pub(crate) struct BooleanGuards {
    rows: Vec<(OperationId, BooleanGuard)>,
    /// Integer comparisons whose result may have been folded away by selection.
    pub(super) comparisons: Box<[OrderComparison]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct BooleanGuard {
    pub(crate) operand: ValueId,
    pub(crate) constant: ValueId,
    pub(crate) invert: bool,
    pub(crate) constant_operation: OperationId,
}

impl BooleanGuards {
    pub(crate) fn analyze(source: &legalized_operations::native_geometry::NativeBody<'_>) -> Self {
        let mut literals = Vec::new();
        let mut candidate_compares = Vec::new();
        let mut comparisons = Vec::new();
        for (block_index, block) in source.blocks.iter().enumerate() {
            for instruction in block.instructions.iter() {
                if !instruction.ownership.is_empty() {
                    continue;
                }
                let Some(result) = instruction.result else {
                    continue;
                };
                if result.scalar_type
                    != ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                {
                    continue;
                }
                match *instruction.kind() {
                    LegalizedScalarInstructionKind::Constant(
                        semantic_vocabulary::IntegerValue::Unsigned(raw @ 0..=1),
                    ) => {
                        literals.push((result.value, raw == 0, instruction.operation));
                    }
                    LegalizedScalarInstructionKind::Compare {
                        predicate: super::LegalizedScalarComparison::Equal,
                        operand_type:
                            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        right_operand_type:
                            ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        left,
                        right,
                    } if left != right => {
                        candidate_compares.push((instruction.operation, left, right));
                    }
                    LegalizedScalarInstructionKind::Compare {
                        predicate,
                        operand_type,
                        right_operand_type,
                        left,
                        right,
                    } if left != right
                        && fixed_integer_word(operand_type).is_some()
                        && fixed_integer_word(right_operand_type).is_some() =>
                    {
                        comparisons.push(OrderComparison {
                            result: result.value,
                            block_index,
                            order: ordering(predicate),
                            left,
                            right,
                        });
                    }
                    LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                    | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                    | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                    | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                    | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                    | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                    | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                    | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                    | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                    | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                    | LegalizedScalarInstructionKind::MachineAddress { .. }
                    | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                    | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                    | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                    | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                    | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                    | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                    | LegalizedScalarInstructionKind::FxState { .. }
                    | LegalizedScalarInstructionKind::RegisterAccess { .. }
                    | LegalizedScalarInstructionKind::PortWrite { .. }
                    | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                    | LegalizedScalarInstructionKind::AtomicFence { .. }
                    | LegalizedScalarInstructionKind::SelectMachine { .. }
                    | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                    | LegalizedScalarInstructionKind::AtomicAccess { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                    | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                    | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
                    | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                    | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                    | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                    | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                    | LegalizedScalarInstructionKind::EstablishRecord { .. }
                    | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                    | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                    | LegalizedScalarInstructionKind::EstablishCase { .. }
                    | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                    | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                    | LegalizedScalarInstructionKind::BorrowAt { .. }
                    | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                    | LegalizedScalarInstructionKind::EstablishReference { .. }
                    | LegalizedScalarInstructionKind::ReleaseReference { .. }
                    | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                    | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                    | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                    | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                    | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                    | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                    | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                    | LegalizedScalarInstructionKind::EstablishElementView { .. }
                    | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                    | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                    | LegalizedScalarInstructionKind::ElementViewRead { .. }
                    | LegalizedScalarInstructionKind::ElementViewLength { .. }
                    | LegalizedScalarInstructionKind::Constant(_)
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                    | LegalizedScalarInstructionKind::WrappingDivide { .. }
                    | LegalizedScalarInstructionKind::WrappingAdd { .. }
                    | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                    | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                    | LegalizedScalarInstructionKind::ExactBinary { .. }
                    | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                    | LegalizedScalarInstructionKind::BitwiseOr { .. }
                    | LegalizedScalarInstructionKind::BitwiseXor { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
            }
        }
        if !comparisons.is_sorted_by_key(|row| row.result) {
            comparisons.sort_unstable_by_key(|row| row.result);
        }
        let comparisons = comparisons.into_boxed_slice();
        if literals.is_empty() || candidate_compares.is_empty() {
            return Self {
                rows: Vec::new(),
                comparisons,
            };
        }
        if !literals.is_sorted_by_key(|entry| entry.0) {
            literals.sort_unstable_by_key(|entry| entry.0);
        }
        let mut rows = Vec::with_capacity(candidate_compares.len());
        for (operation, left, right) in candidate_compares {
            for (operand, constant) in [(left, right), (right, left)] {
                if let Ok(index) = literals.binary_search_by_key(&constant, |entry| entry.0) {
                    let (_, invert, constant_operation) = literals[index];
                    rows.push((
                        operation,
                        BooleanGuard {
                            operand,
                            constant,
                            invert,
                            constant_operation,
                        },
                    ));
                    break;
                }
            }
        }
        if !rows.is_sorted_by_key(|entry| entry.0) {
            rows.sort_unstable_by_key(|entry| entry.0);
        }
        Self { rows, comparisons }
    }

    pub(crate) fn get<'row>(
        &self,
        instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    ) -> Option<BooleanGuard> {
        let instruction = instruction.into();
        if self.rows.is_empty() {
            return None;
        }
        let index = self
            .rows
            .binary_search_by_key(&instruction.operation, |entry| entry.0)
            .ok()?;
        Some(self.rows[index].1)
    }
}
