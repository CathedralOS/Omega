// Defines the constant `SelectedInstructionPairRule` table entries for immediate folding,
// algebraic identities, annihilators, and fault-discharged arithmetic rewrites.

use super::*;

impl SelectedInstructionPairRule {
    pub(crate) const EXACT_ADD_IMMEDIATE_U12: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::ExactAddI64,
        rewritten: MachineSemanticKind::ExactAddI64Immediate,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::Encoding(4095),
        result: PairResultDisposition::ScalarRegister,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    pub(crate) const EXACT_ADD_LEFT_IMMEDIATE_U12: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::EXACT_ADD_IMMEDIATE_U12
    };
    pub(crate) const EXACT_SUBTRACT_IMMEDIATE_U12: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::ExactSubtractI64,
        rewritten: MachineSemanticKind::ExactSubtractI64Immediate,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::Encoding(4095),
        result: PairResultDisposition::ScalarRegister,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    // Excludes zero so `COMPARE_ZERO` exclusively handles the dedicated zero-compare form.
    pub(crate) const COMPARE_IMMEDIATE_U12: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::CompareI64,
        rewritten: MachineSemanticKind::CompareI64Immediate,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::EncodingNonZero(4095),
        result: PairResultDisposition::ImplicitUnits,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    pub(crate) const COMPARE_LEFT_IMMEDIATE_U12: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_OPERAND_SWAP,
        machine_effects: PairMachineEffects::OPERAND_SWAPPED_UNIT_DEFS,
        ..Self::COMPARE_IMMEDIATE_U12
    };
    pub(crate) const COMPARE_ZERO: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::CompareI64,
        rewritten: MachineSemanticKind::CompareI64Zero,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::Exactly(0),
        result: PairResultDisposition::ImplicitUnits,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    pub(crate) const COMPARE_LEFT_ZERO: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_OPERAND_SWAP,
        machine_effects: PairMachineEffects::OPERAND_SWAPPED_UNIT_DEFS,
        ..Self::COMPARE_ZERO
    };

    const UNARY_MATERIALIZE_FOLD: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::MaterializeI64,
        rewritten: MachineSemanticKind::MaterializeI64,
        operand_shape: PairOperandShape::UNARY_LITERAL,
        immediate_bound: PairImmediateBound::Encoding(u64::MAX),
        result: PairResultDisposition::ScalarRegister,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    pub(crate) const ZERO_EXTEND_U8_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::ZeroExtendU8,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const ZERO_EXTEND_U16_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::ZeroExtendU16,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const ZERO_EXTEND_U32_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::ZeroExtendU32,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const SIGN_EXTEND_I8_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::SignExtendI8,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const SIGN_EXTEND_I16_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::SignExtendI16,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const SIGN_EXTEND_I32_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::SignExtendI32,
        ..Self::UNARY_MATERIALIZE_FOLD
    };
    pub(crate) const EXTENSION_LITERAL_FOLDS: [Self; 6] = [
        Self::ZERO_EXTEND_U8_LITERAL_FOLD,
        Self::ZERO_EXTEND_U16_LITERAL_FOLD,
        Self::ZERO_EXTEND_U32_LITERAL_FOLD,
        Self::SIGN_EXTEND_I8_LITERAL_FOLD,
        Self::SIGN_EXTEND_I16_LITERAL_FOLD,
        Self::SIGN_EXTEND_I32_LITERAL_FOLD,
    ];

    pub(crate) const COPY_LITERAL_FOLD: Self = Self {
        consumer: MachineSemanticKind::CopyI64,
        ..Self::UNARY_MATERIALIZE_FOLD
    };

    pub(crate) const LOAD8_INDEXED_U12: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::Load8Indexed,
            rewritten: MachineSemanticKind::Load8,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
            immediate_bound: PairImmediateBound::Encoding(4095),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::ISOLATED,
            machine_effects: PairMachineEffects::indexed_pointer_read_fold(1),
        };
        assert!(
            matches!(
                rule.machine_effects.non_unit,
                PairNonUnitSurface::IndexedPointerRead { index_operand }
                    if index_operand == rule.victim_operand()
            ),
            "the folded operand is the indexed read's index operand"
        );
        rule
    };

    pub(crate) const BYTE_VIEW_ADDRESS_OFFSET_U12: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::ByteViewAddress,
        rewritten: MachineSemanticKind::AddressOffset,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::Encoding(4095),
        result: PairResultDisposition::ScalarRegister,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };
    pub(crate) const BYTE_VIEW_ADDRESS_BACKING_U12: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::BYTE_VIEW_ADDRESS_OFFSET_U12
    };

    pub(crate) const EXACT_DIVIDE_ONE_COPY: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::ExactDivideU64,
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_AUXILIARY_USES,
            immediate_bound: PairImmediateBound::Exactly(1),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(1)),
            "the fault discharge holds only for the divisor literal one"
        );
        rule
    };

    // Folding `0 / d` to `0` is only valid because the checked program's proof obligation
    // already rules out `d == 0`, discharging the architectural divide-by-zero fault.
    pub(crate) const EXACT_DIVIDE_ZERO_DIVIDEND_MATERIALIZE: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::ExactDivideU64,
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT_AUXILIARY_USES,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the obligation discharge holds only for the dividend literal zero"
        );
        rule
    };

    pub(crate) const WRAPPING_REMAINDER_ONE_MATERIALIZE: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::WrappingRemainderI64,
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(1),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(1)),
            "the fault discharge holds only for the divisor literal one"
        );
        rule
    };

    pub(crate) const WRAPPING_REMAINDER_MINUS_ONE_MATERIALIZE: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::WrappingRemainderI64,
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(u64::MAX),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(u64::MAX)),
            "the fault discharge holds only for the divisor literal minus one"
        );
        rule
    };

    pub(crate) const WRAPPING_REMAINDER_ZERO_DIVIDEND_MATERIALIZE: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::WrappingRemainderI64,
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the obligation discharge holds only for the dividend literal zero"
        );
        rule
    };

    pub(crate) const BITWISE_AND_ZERO_MATERIALIZE: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::BitwiseAndI64,
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::ISOLATED,
            machine_effects: PairMachineEffects::ISOLATED,
        };
        assert!(
            matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the annihilator fold holds only for the literal zero"
        );
        rule
    };

    pub(crate) const BITWISE_AND_ZERO_LEFT_MATERIALIZE: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT,
        ..Self::BITWISE_AND_ZERO_MATERIALIZE
    };

    pub(crate) const BITWISE_AND_ZERO_FOLDS: [Self; 2] = [
        Self::BITWISE_AND_ZERO_MATERIALIZE,
        Self::BITWISE_AND_ZERO_LEFT_MATERIALIZE,
    ];

    const ISOLATED_ZERO_IDENTITY_COPY: Self = Self {
        producer: MachineSemanticKind::MaterializeI64,
        consumer: MachineSemanticKind::MaterializeI64,
        rewritten: MachineSemanticKind::CopyI64,
        operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
        immediate_bound: PairImmediateBound::Exactly(0),
        result: PairResultDisposition::ScalarRegister,
        unit_effects: PairUnitEffects::ISOLATED,
        machine_effects: PairMachineEffects::ISOLATED,
    };

    pub(crate) const BITWISE_XOR_ZERO_COPY: Self = Self {
        consumer: MachineSemanticKind::BitwiseXorI64,
        ..Self::ISOLATED_ZERO_IDENTITY_COPY
    };

    pub(crate) const BITWISE_XOR_ZERO_LEFT_COPY: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::BITWISE_XOR_ZERO_COPY
    };

    pub(crate) const BITWISE_XOR_ZERO_COPIES: [Self; 2] = [
        Self::BITWISE_XOR_ZERO_COPY,
        Self::BITWISE_XOR_ZERO_LEFT_COPY,
    ];

    pub(crate) const WRAPPING_ADD_ZERO_COPY: Self = Self {
        consumer: MachineSemanticKind::WrappingAddI64,
        ..Self::ISOLATED_ZERO_IDENTITY_COPY
    };

    pub(crate) const WRAPPING_ADD_ZERO_LEFT_COPY: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::WRAPPING_ADD_ZERO_COPY
    };

    pub(crate) const WRAPPING_ADD_ZERO_COPIES: [Self; 2] = [
        Self::WRAPPING_ADD_ZERO_COPY,
        Self::WRAPPING_ADD_ZERO_LEFT_COPY,
    ];

    pub(crate) const BITWISE_AND_ONES_COPY: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::BitwiseAndI64,
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
            immediate_bound: PairImmediateBound::Exactly(u64::MAX),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::ISOLATED,
            machine_effects: PairMachineEffects::ISOLATED,
        };
        assert!(
            matches!(rule.immediate_bound, PairImmediateBound::Exactly(u64::MAX)),
            "the identity fold holds only for the all-ones literal"
        );
        rule
    };

    pub(crate) const BITWISE_AND_ONES_LEFT_COPY: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::BITWISE_AND_ONES_COPY
    };

    pub(crate) const BITWISE_AND_ONES_COPIES: [Self; 2] = [
        Self::BITWISE_AND_ONES_COPY,
        Self::BITWISE_AND_ONES_LEFT_COPY,
    ];

    pub(crate) const SATURATING_ADD_ZERO_COPY: Self = {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingAdd(SaturatingCarrier::U64),
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the identity fold holds only for the literal zero"
        );
        rule
    };

    pub(crate) const SATURATING_ADD_ZERO_LEFT_COPY: Self = Self {
        operand_shape: PairOperandShape::BINARY_LEFT_LITERAL,
        ..Self::SATURATING_ADD_ZERO_COPY
    };

    const fn saturating_add_zero_clamped(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingAdd(carrier),
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_SCRATCH_DEFS,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            !matches!(carrier, SaturatingCarrier::U64)
                && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the clamped identity fold holds only for a non-u64 carrier's zero literal"
        );
        rule
    }

    const fn saturating_add_zero_clamped_left(carrier: SaturatingCarrier) -> Self {
        Self {
            operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_SCRATCH_DEFS,
            ..Self::saturating_add_zero_clamped(carrier)
        }
    }

    pub(crate) const SATURATING_ADD_ZERO_COPIES: [Self; 16] = [
        Self::SATURATING_ADD_ZERO_COPY,
        Self::SATURATING_ADD_ZERO_LEFT_COPY,
        Self::saturating_add_zero_clamped(SaturatingCarrier::I8),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::I8),
        Self::saturating_add_zero_clamped(SaturatingCarrier::I16),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::I16),
        Self::saturating_add_zero_clamped(SaturatingCarrier::I32),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::I32),
        Self::saturating_add_zero_clamped(SaturatingCarrier::I64),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::I64),
        Self::saturating_add_zero_clamped(SaturatingCarrier::U8),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::U8),
        Self::saturating_add_zero_clamped(SaturatingCarrier::U16),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::U16),
        Self::saturating_add_zero_clamped(SaturatingCarrier::U32),
        Self::saturating_add_zero_clamped_left(SaturatingCarrier::U32),
    ];

    const fn saturating_add_upper_bound(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingAdd(carrier),
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(carrier.maximum_bits()),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            !carrier.is_signed()
                && matches!(
                    rule.immediate_bound,
                    PairImmediateBound::Exactly(bound) if bound == carrier.maximum_bits()
                ),
            "the upper-bound fold holds only for an unsigned carrier's maximum literal"
        );
        rule
    }

    const fn saturating_add_upper_bound_left(carrier: SaturatingCarrier) -> Self {
        Self {
            operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT,
            ..Self::saturating_add_upper_bound(carrier)
        }
    }

    pub(crate) const SATURATING_ADD_UPPER_BOUND_MATERIALIZATIONS: [Self; 8] = [
        Self::saturating_add_upper_bound(SaturatingCarrier::U8),
        Self::saturating_add_upper_bound_left(SaturatingCarrier::U8),
        Self::saturating_add_upper_bound(SaturatingCarrier::U16),
        Self::saturating_add_upper_bound_left(SaturatingCarrier::U16),
        Self::saturating_add_upper_bound(SaturatingCarrier::U32),
        Self::saturating_add_upper_bound_left(SaturatingCarrier::U32),
        Self::saturating_add_upper_bound(SaturatingCarrier::U64),
        Self::saturating_add_upper_bound_left(SaturatingCarrier::U64),
    ];

    const fn saturating_subtract_zero_unsigned(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingSubtract(carrier),
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            !carrier.is_signed() && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the unsigned identity fold holds only for an unsigned carrier's zero literal"
        );
        rule
    }

    const fn saturating_subtract_zero_clamped(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingSubtract(carrier),
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_SCRATCH_DEFS,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            carrier.is_signed() && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the clamped identity fold holds only for a signed carrier's zero literal"
        );
        rule
    }

    pub(crate) const SATURATING_SUBTRACT_ZERO_COPIES: [Self; 8] = [
        Self::saturating_subtract_zero_unsigned(SaturatingCarrier::U8),
        Self::saturating_subtract_zero_unsigned(SaturatingCarrier::U16),
        Self::saturating_subtract_zero_unsigned(SaturatingCarrier::U32),
        Self::saturating_subtract_zero_unsigned(SaturatingCarrier::U64),
        Self::saturating_subtract_zero_clamped(SaturatingCarrier::I8),
        Self::saturating_subtract_zero_clamped(SaturatingCarrier::I16),
        Self::saturating_subtract_zero_clamped(SaturatingCarrier::I32),
        Self::saturating_subtract_zero_clamped(SaturatingCarrier::I64),
    ];

    const fn saturating_subtract_zero_minuend(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingSubtract(carrier),
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            !carrier.is_signed() && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the zero-minuend fold holds only for an unsigned carrier's zero literal"
        );
        rule
    }

    pub(crate) const SATURATING_SUBTRACT_ZERO_MINUEND_MATERIALIZATIONS: [Self; 4] = [
        Self::saturating_subtract_zero_minuend(SaturatingCarrier::U8),
        Self::saturating_subtract_zero_minuend(SaturatingCarrier::U16),
        Self::saturating_subtract_zero_minuend(SaturatingCarrier::U32),
        Self::saturating_subtract_zero_minuend(SaturatingCarrier::U64),
    ];

    const fn saturating_subtract_upper_bound(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingSubtract(carrier),
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_CONSTANT_RESULT,
            immediate_bound: PairImmediateBound::Exactly(carrier.maximum_bits()),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::DEAD_CONSUMER_UNIT_DEFS,
        };
        assert!(
            !carrier.is_signed()
                && matches!(
                    rule.immediate_bound,
                    PairImmediateBound::Exactly(bound) if bound == carrier.maximum_bits()
                ),
            "the upper-bound subtrahend fold holds only for an unsigned carrier's maximum literal"
        );
        rule
    }

    pub(crate) const SATURATING_SUBTRACT_UPPER_BOUND_MATERIALIZATIONS: [Self; 4] = [
        Self::saturating_subtract_upper_bound(SaturatingCarrier::U8),
        Self::saturating_subtract_upper_bound(SaturatingCarrier::U16),
        Self::saturating_subtract_upper_bound(SaturatingCarrier::U32),
        Self::saturating_subtract_upper_bound(SaturatingCarrier::U64),
    ];

    const fn saturating_divide_one(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingDivide(carrier),
            rewritten: MachineSemanticKind::CopyI64,
            operand_shape: PairOperandShape::BINARY_RIGHT_LITERAL_AUXILIARY_USES_OR_SCRATCH_DEFS,
            immediate_bound: PairImmediateBound::Exactly(1),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_LITERAL_DEAD_UNIT_DEFS,
        };
        assert!(
            matches!(rule.immediate_bound, PairImmediateBound::Exactly(1)),
            "the fault discharge holds only for the divisor literal one"
        );
        rule
    }

    pub(crate) const SATURATING_DIVIDE_ONE_COPIES: [Self; 8] = [
        Self::saturating_divide_one(SaturatingCarrier::U8),
        Self::saturating_divide_one(SaturatingCarrier::U16),
        Self::saturating_divide_one(SaturatingCarrier::U32),
        Self::saturating_divide_one(SaturatingCarrier::U64),
        Self::saturating_divide_one(SaturatingCarrier::I8),
        Self::saturating_divide_one(SaturatingCarrier::I16),
        Self::saturating_divide_one(SaturatingCarrier::I32),
        Self::saturating_divide_one(SaturatingCarrier::I64),
    ];

    const fn saturating_divide_zero_dividend(carrier: SaturatingCarrier) -> Self {
        let rule = Self {
            producer: MachineSemanticKind::MaterializeI64,
            consumer: MachineSemanticKind::SaturatingDivide(carrier),
            rewritten: MachineSemanticKind::MaterializeI64,
            operand_shape:
                PairOperandShape::BINARY_LEFT_LITERAL_CONSTANT_RESULT_AUXILIARY_USES_OR_SCRATCH_DEFS,
            immediate_bound: PairImmediateBound::Exactly(0),
            result: PairResultDisposition::ScalarRegister,
            unit_effects: PairUnitEffects::BOUND_EARLY_CLOBBER_CONSUMER_OPERANDS,
            machine_effects: PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION_DEAD_UNIT_DEFS,
        };
        assert!(
            matches!(
                rule.machine_effects,
                PairMachineEffects::FAULT_DISCHARGED_BY_OBLIGATION_DEAD_UNIT_DEFS
            ) && matches!(rule.immediate_bound, PairImmediateBound::Exactly(0)),
            "the obligation discharge holds only for the dividend literal zero"
        );
        rule
    }

    pub(crate) const SATURATING_DIVIDE_ZERO_DIVIDEND_MATERIALIZATIONS: [Self; 8] = [
        Self::saturating_divide_zero_dividend(SaturatingCarrier::U8),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::U16),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::U32),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::U64),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::I8),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::I16),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::I32),
        Self::saturating_divide_zero_dividend(SaturatingCarrier::I64),
    ];
}
