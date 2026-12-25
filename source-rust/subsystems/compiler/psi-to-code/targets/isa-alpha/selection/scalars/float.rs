// Software IEEE 754 binary32 and binary64 arithmetic, comparisons,
// classification, and integer/format conversions for Alpha, which has no
// hardware FPU or bitwise shift instructions.

use calling_conventions::ConventionalSumLayout;
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatComparisonOperation as Relation, IeeeFloatFormat, IntegerSign,
    PlaceId, StructuralTypeId,
};
use target_vocabulary::{
    IeeeFloatArithmeticOperation as Op, IeeeFloatBinaryOperation, IeeeFloatIntegerCarrier,
    IeeeFloatRoundingDirection, IeeeFloatToIntegerDomain, NearestIeeeFloatArithmeticRealization,
};

use super::{
    AUXILIARY, Fixed, Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3,
    TEMP4, TEMP5, TEMP6, TEMP7, Value, ValueId,
};

// Scratch registers outside Alpha's allocatable window (`R16..R31`) and
// parallel-copy staging bank (`R128..R255`), used for exact software FMA.
const FMA_SC: Register = Fixed(32);
const FMA_ABSC: Register = Fixed(33);
const FMA_EC: Register = Fixed(34);
const FMA_PLO: Register = Fixed(35);
const FMA_CLO: Register = Fixed(36);
const FMA_SP: Register = Fixed(37);
const FMA_PHI: Register = Fixed(38);
const FMA_EP: Register = Fixed(39);
// Dedicated single-definition output/intermediate registers so every selected
// float operation defines `Value(destination)` exactly once for live-range SSA.
const FLOAT_OUT: Register = Fixed(43);
const FLOAT_TMP: Register = Fixed(44);

#[derive(Clone, Copy, PartialEq, Eq)]
enum AlphaRounding {
    NearestEven,
    TowardZero,
    TowardPositive,
    TowardNegative,
}

impl From<IeeeFloatRoundingDirection> for AlphaRounding {
    fn from(direction: IeeeFloatRoundingDirection) -> Self {
        match direction {
            IeeeFloatRoundingDirection::TowardZero => Self::TowardZero,
            IeeeFloatRoundingDirection::TowardPositive => Self::TowardPositive,
            IeeeFloatRoundingDirection::TowardNegative => Self::TowardNegative,
        }
    }
}

impl Selector<'_> {
    pub(super) fn emit_split_ieee_float(
        &mut self,
        source: Register,
        format: IeeeFloatFormat,
        sign_dst: Register,
        abs_dst: Register,
        masked_dst: Option<Register>,
    ) {
        match format {
            IeeeFloatFormat::Binary32 => {
                let fix_neg = self.label();
                let nonneg = self.label();
                let split_done = self.label();
                // Alpha's `Mod` is signed and keeps the dividend's sign, so
                // adding 2^63 clears bit 63 first without changing bits 0..31.
                self.code.extend([
                    Instruction::Mov(SCRATCH, source),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::JumpLess(SCRATCH, AUXILIARY, fix_neg),
                    Instruction::Jump(nonneg),
                    Instruction::Label(fix_neg),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(nonneg),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                ]);
                if let Some(masked) = masked_dst {
                    self.code.push(Instruction::Mov(masked, SCRATCH));
                }
                self.code.extend([
                    Instruction::Imm(sign_dst, 0),
                    Instruction::Mov(abs_dst, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x8000_0000u64),
                    Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, split_done),
                    Instruction::Imm(sign_dst, 1),
                    Instruction::Sub(abs_dst, RIGHT_SCRATCH),
                    Instruction::Label(split_done),
                ]);
            }
            IeeeFloatFormat::Binary64 => {
                let is_neg = self.label();
                let split_done = self.label();
                if let Some(masked) = masked_dst {
                    self.code.push(Instruction::Mov(masked, source));
                }
                self.code.extend([
                    Instruction::Imm(sign_dst, 0),
                    Instruction::Mov(abs_dst, source),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::JumpLess(source, AUXILIARY, is_neg),
                    Instruction::Jump(split_done),
                    Instruction::Label(is_neg),
                    Instruction::Imm(sign_dst, 1),
                    Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                    Instruction::Add(abs_dst, RIGHT_SCRATCH),
                    Instruction::Label(split_done),
                ]);
            }
        }
    }

    // IEEE 754 round-to-nearest-even increment on non-negative `destination`, given
    // non-negative `remainder` and positive `half`. Clobbers only `SCRATCH` and
    // `RIGHT_SCRATCH`.
    fn emit_round_nearest_even(
        &mut self,
        destination: Register,
        remainder: Register,
        half: Register,
    ) {
        let tie = self.label();
        let round_up = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpLess(half, remainder, round_up),
            Instruction::JumpEqual(remainder, half, tie),
            Instruction::Jump(done),
            Instruction::Label(tie),
            Instruction::Mov(SCRATCH, destination),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, done),
            Instruction::Label(round_up),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(destination, SCRATCH),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_ieee_float_compare_split(
        &mut self,
        destination: Register,
        comparison: Relation,
        format: IeeeFloatFormat,
        mut left_sign: Register,
        mut left_abs: Register,
        mut right_sign: Register,
        mut right_abs: Register,
    ) {
        if matches!(comparison, Relation::Greater | Relation::GreaterOrEqual) {
            std::mem::swap(&mut left_sign, &mut right_sign);
            std::mem::swap(&mut left_abs, &mut right_abs);
        }
        let inf = match format {
            IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        let unordered = self.label();
        let equal_label = self.label();
        let done = self.label();
        // Either operand NaN (`inf < abs`) -> unordered.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, left_abs, unordered),
            Instruction::JumpLess(SCRATCH, right_abs, unordered),
        ]);
        // Both ordered: check `-0.0 == +0.0` or identical `(sign, abs)`.
        let check_right_zero = self.label();
        let check_same = self.label();
        let same_sign = self.label();
        let not_equal = self.label();
        self.code.extend([
            Instruction::JumpZero(left_abs, check_right_zero),
            Instruction::Jump(check_same),
            Instruction::Label(check_right_zero),
            Instruction::JumpZero(right_abs, equal_label),
            Instruction::Label(check_same),
            Instruction::JumpEqual(left_sign, right_sign, same_sign),
            Instruction::Jump(not_equal),
            Instruction::Label(same_sign),
            Instruction::JumpEqual(left_abs, right_abs, equal_label),
            Instruction::Label(not_equal),
        ]);
        match comparison {
            Relation::Equal => {
                self.code.extend([
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 0),
                    Instruction::Label(done),
                ]);
            }
            Relation::NotEqual => {
                self.code.extend([
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 1),
                    Instruction::Label(done),
                ]);
            }
            Relation::Less
            | Relation::LessOrEqual
            | Relation::Greater
            | Relation::GreaterOrEqual => {
                let non_strict =
                    matches!(comparison, Relation::LessOrEqual | Relation::GreaterOrEqual);
                let same_sign_ord = self.label();
                let both_pos = self.label();
                let is_less = self.label();
                self.code.extend([
                    Instruction::JumpEqual(left_sign, right_sign, same_sign_ord),
                    // Opposite signs and not both zero: left < right iff left_sign == 1.
                    Instruction::Mov(destination, left_sign),
                    Instruction::Jump(done),
                    Instruction::Label(same_sign_ord),
                    Instruction::JumpZero(left_sign, both_pos),
                    // Both negative: left < right iff right_abs < left_abs.
                    Instruction::JumpLess(right_abs, left_abs, is_less),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(both_pos),
                    // Both positive: left < right iff left_abs < right_abs.
                    Instruction::JumpLess(left_abs, right_abs, is_less),
                    Instruction::Imm(destination, 0),
                    Instruction::Jump(done),
                    Instruction::Label(is_less),
                    Instruction::Imm(destination, 1),
                    Instruction::Jump(done),
                    Instruction::Label(equal_label),
                    Instruction::Imm(destination, u64::from(non_strict)),
                    Instruction::Jump(done),
                    Instruction::Label(unordered),
                    Instruction::Imm(destination, 0),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    pub(super) fn ieee_float_compare(
        &mut self,
        destination: ValueId,
        comparison: Relation,
        format: IeeeFloatFormat,
        left: ValueId,
        right: ValueId,
    ) -> Result<(), String> {
        let expected_float = ClosedScalarType::IeeeFloat(format);
        for operand in [left, right] {
            if let Ok(type_index) = self
                .value_types
                .binary_search_by_key(&operand, |&(id, _)| id)
                && self.value_types[type_index].1 != expected_float
            {
                return Err("Alpha IeeeFloatCompare operand type mismatch".into());
            }
        }
        if let Ok(type_index) = self
            .value_types
            .binary_search_by_key(&destination, |&(id, _)| id)
            && self.value_types[type_index].1 != ClosedScalarType::Boolean
        {
            return Err("Alpha IeeeFloatCompare result must be Boolean".into());
        }
        self.emit_split_ieee_float(Value(left), format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(Value(right), format, TEMP3, TEMP4, None);
        self.emit_ieee_float_compare_split(
            FLOAT_OUT, comparison, format, TEMP1, TEMP2, TEMP3, TEMP4,
        );
        self.code
            .push(Instruction::Mov(Value(destination), FLOAT_OUT));
        Ok(())
    }

    fn emit_ieee_float_classify_word(
        &mut self,
        format: IeeeFloatFormat,
        argument: ValueId,
        destination: Register,
    ) {
        let (min_normal, inf) = match format {
            IeeeFloatFormat::Binary32 => (0x0080_0000u64, 0x7f80_0000u64),
            IeeeFloatFormat::Binary64 => (0x0010_0000_0000_0000u64, 0x7ff0_0000_0000_0000u64),
        };
        // TEMP3 = sign (0 or 1), TEMP4 = abs_bits (0 <= abs_bits <= 0x7fff_ffff_ffff_ffff).
        self.emit_split_ieee_float(Value(argument), format, TEMP3, TEMP4, None);
        let is_zero = self.label();
        let is_subnormal = self.label();
        let is_normal = self.label();
        let is_inf = self.label();
        let pack_signed = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpZero(TEMP4, is_zero),
            Instruction::Imm(SCRATCH, min_normal),
            Instruction::JumpLess(TEMP4, SCRATCH, is_subnormal),
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(TEMP4, SCRATCH, is_normal),
            Instruction::JumpEqual(TEMP4, SCRATCH, is_inf),
            // NaN: tag 0, upper 32 bits 0 (no sign payload).
            Instruction::Imm(destination, 0),
            Instruction::Jump(done),
            Instruction::Label(is_zero),
            Instruction::Imm(destination, 4),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_subnormal),
            Instruction::Imm(destination, 3),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_normal),
            Instruction::Imm(destination, 2),
            Instruction::Jump(pack_signed),
            Instruction::Label(is_inf),
            Instruction::Imm(destination, 1),
            Instruction::Label(pack_signed),
            Instruction::Imm(SCRATCH, 1u64 << 32),
            Instruction::Mul(TEMP3, SCRATCH),
            Instruction::Add(destination, TEMP3),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn ieee_float_classify(
        &mut self,
        destination: PlaceId,
        result_type: StructuralTypeId,
        format: IeeeFloatFormat,
        argument: ValueId,
        layout: &ConventionalSumLayout,
    ) -> Result<(), String> {
        let valid_layout = layout.shape == calling_conventions::ValueShape::integer(8, 4)
            && layout.tag_byte_offset == 0
            && layout.tag_shape == calling_conventions::ValueShape::integer(4, 4)
            && layout.has_ordinal_case_tags()
            && layout.cases.len() == 5
            && layout.cases[0].fields.is_empty()
            && layout.cases[1..].iter().all(|case| {
                matches!(
                    case.fields.as_slice(),
                    [field]
                        if field.byte_offset == 4
                            && field.shape == calling_conventions::ValueShape::integer(1, 1)
                )
            });
        if !valid_layout {
            return Err("Alpha IeeeFloatClassify layout does not match fixed 5-case ABI".into());
        }
        if let Some(resolver) = self.resolver.as_ref() {
            let decl = resolver
                .declaration(result_type)
                .map_err(|error| format!("unknown Alpha IeeeFloatClassify type: {error:?}"))?;
            if target_vocabulary::conventional_float_class_layout(decl).as_ref() != Some(layout) {
                return Err("Alpha IeeeFloatClassify declaration does not match FloatClass".into());
            }
        }
        if let Ok(type_index) = self
            .value_types
            .binary_search_by_key(&argument, |&(id, _)| id)
            && self.value_types[type_index].1 != ClosedScalarType::IeeeFloat(format)
        {
            return Err("Alpha IeeeFloatClassify argument type mismatch".into());
        }
        self.emit_ieee_float_classify_word(format, argument, TEMP5);
        self.store_place_u64(destination, 0, TEMP5)
    }

    pub(super) fn float_result_policy(
        &mut self,
        destination: ValueId,
        format: IeeeFloatFormat,
        policy: terminal_psi::FloatResultPolicy,
    ) -> Result<(), String> {
        let expected_float = ClosedScalarType::IeeeFloat(format);
        let raw_result = policy.raw_result();
        for value in [raw_result, destination] {
            if let Ok(type_index) = self.value_types.binary_search_by_key(&value, |&(id, _)| id)
                && self.value_types[type_index].1 != expected_float
            {
                return Err("Alpha FloatResultPolicy float operand/result type mismatch".into());
            }
        }
        let inf = match format {
            IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        // TEMP3 = sign, TEMP4 = abs, TEMP5 = masked raw bits.
        self.emit_split_ieee_float(Value(raw_result), format, TEMP3, TEMP4, Some(TEMP5));
        match policy {
            terminal_psi::FloatResultPolicy::Trapping { .. } => {
                let finite = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, inf),
                    Instruction::JumpLess(TEMP4, SCRATCH, finite),
                    Instruction::Trap,
                    Instruction::Label(finite),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
            terminal_psi::FloatResultPolicy::Saturating { eligible, .. } => {
                if let Ok(type_index) = self
                    .value_types
                    .binary_search_by_key(&eligible, |&(id, _)| id)
                    && self.value_types[type_index].1 != ClosedScalarType::Boolean
                {
                    return Err(
                        "Alpha FloatResultPolicy saturating eligibility must be Boolean".into(),
                    );
                }
                let check_inf = self.label();
                let saturate = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(Value(eligible), done),
                    Instruction::Label(check_inf),
                    Instruction::Imm(SCRATCH, inf),
                    Instruction::JumpEqual(TEMP4, SCRATCH, saturate),
                    Instruction::Jump(done),
                    Instruction::Label(saturate),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(TEMP5, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
        }
        Ok(())
    }

    fn check_scalar_type(
        &self,
        value: ValueId,
        expected: ClosedScalarType,
        msg: &str,
    ) -> Result<(), String> {
        if let Ok(type_index) = self.value_types.binary_search_by_key(&value, |&(id, _)| id)
            && self.value_types[type_index].1 != expected
        {
            return Err(msg.to_string());
        }
        Ok(())
    }

    fn check_integer_carrier_type(
        &self,
        value: ValueId,
        carrier: IeeeFloatIntegerCarrier,
        msg: &str,
    ) -> Result<(), String> {
        let expected_sign = if carrier.is_signed() {
            IntegerSign::Signed
        } else {
            IntegerSign::Unsigned
        };
        if let Ok(type_index) = self.value_types.binary_search_by_key(&value, |&(id, _)| id) {
            let matches = matches!(
                self.value_types[type_index].1,
                ClosedScalarType::Integer(int)
                    if int.sign() == expected_sign && int.bits() == carrier.bits()
            );
            if !matches {
                return Err(msg.to_string());
            }
        }
        Ok(())
    }

    fn emit_convert_format(
        &mut self,
        destination: ValueId,
        target_format: IeeeFloatFormat,
        argument: ValueId,
    ) {
        match target_format {
            // Widen `f32 -> f64`.
            IeeeFloatFormat::Binary64 => {
                self.emit_split_ieee_float(
                    Value(argument),
                    IeeeFloatFormat::Binary32,
                    TEMP1,
                    TEMP2,
                    None,
                );
                let is_zero = self.label();
                let is_subnormal = self.label();
                let is_normal = self.label();
                let is_inf = self.label();
                let quiet_nan = self.label();
                let build_nan = self.label();
                let apply_sign = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(TEMP2, is_zero),
                    Instruction::Imm(SCRATCH, 0x0080_0000u64),
                    Instruction::JumpLess(TEMP2, SCRATCH, is_subnormal),
                    Instruction::Imm(SCRATCH, 0x7f80_0000u64),
                    Instruction::JumpLess(TEMP2, SCRATCH, is_normal),
                    Instruction::JumpEqual(TEMP2, SCRATCH, is_inf),
                    // NaN: quiet sNaN payloads and widen fraction by 29 bits.
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Sub(TEMP4, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x0040_0000u64),
                    Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, quiet_nan),
                    Instruction::Jump(build_nan),
                    Instruction::Label(quiet_nan),
                    Instruction::Add(TEMP4, RIGHT_SCRATCH),
                    Instruction::Label(build_nan),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP4, SCRATCH),
                    Instruction::Imm(TEMP5, 0x7ff0_0000_0000_0000u64),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_inf),
                    Instruction::Imm(TEMP5, 0x7ff0_0000_0000_0000u64),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_zero),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_normal),
                    Instruction::Mov(TEMP5, TEMP2),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP5, SCRATCH),
                    Instruction::Imm(SCRATCH, 896u64 << 52),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Jump(apply_sign),
                    // Subnormal f32 -> normal f64.
                    Instruction::Label(is_subnormal),
                    Instruction::Imm(TEMP3, 897),
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Imm(AUXILIARY, 0x0080_0000u64),
                ]);
                self.emit_normalize_up(TEMP4, TEMP3, 0x0080_0000u64, None, RIGHT_SCRATCH);
                self.code.extend([
                    Instruction::Sub(TEMP4, AUXILIARY),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mul(TEMP4, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Mov(TEMP5, TEMP3),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Label(apply_sign),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::Imm(SCRATCH, 1u64 << 63),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
            // Narrow `f64 -> f32` with IEEE 754 round-to-nearest-even.
            IeeeFloatFormat::Binary32 => {
                self.emit_split_ieee_float(
                    Value(argument),
                    IeeeFloatFormat::Binary64,
                    TEMP1,
                    TEMP2,
                    None,
                );
                let is_zero = self.label();
                let is_nonfinite = self.label();
                let is_inf = self.label();
                let quiet_nan = self.label();
                let build_nan = self.label();
                let is_subnormal = self.label();
                let apply_sign = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(TEMP2, is_zero),
                    Instruction::Mov(TEMP3, TEMP2),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Mov(TEMP4, TEMP2),
                    Instruction::Mod(TEMP4, SCRATCH),
                    Instruction::Imm(SCRATCH, 2047),
                    Instruction::JumpEqual(TEMP3, SCRATCH, is_nonfinite),
                    Instruction::Imm(SCRATCH, 1150),
                    Instruction::JumpLess(SCRATCH, TEMP3, is_inf),
                    Instruction::Imm(SCRATCH, 873),
                    Instruction::JumpLess(TEMP3, SCRATCH, is_zero),
                    Instruction::Imm(SCRATCH, 897),
                    Instruction::JumpLess(TEMP3, SCRATCH, is_subnormal),
                    // Normal f32 (`897 <= exp64 <= 1150`).
                    Instruction::Imm(SCRATCH, 896),
                    Instruction::Sub(TEMP3, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 23),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Mov(TEMP5, TEMP4),
                    Instruction::Div(TEMP5, SCRATCH),
                    Instruction::Add(TEMP5, TEMP3),
                    Instruction::Mov(TEMP6, TEMP4),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Imm(TEMP7, 1u64 << 28),
                ]);
                self.emit_round_nearest_even(TEMP5, TEMP6, TEMP7);
                self.code.extend([
                    Instruction::Jump(apply_sign),
                    // Subnormal f32 (`873 <= exp64 <= 896`, divisor = 2^(926 - exp64)).
                    Instruction::Label(is_subnormal),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Add(TEMP4, SCRATCH),
                    Instruction::Imm(TEMP6, 1u64 << 30),
                    Instruction::Imm(TEMP7, 896),
                    Instruction::Sub(TEMP7, TEMP3),
                ]);
                self.emit_pow2_scale(TEMP6, TEMP7, RIGHT_SCRATCH, 23);
                self.code.extend([
                    Instruction::Mov(TEMP5, TEMP4),
                    Instruction::Div(TEMP5, TEMP6),
                    Instruction::Mod(TEMP4, TEMP6),
                    Instruction::Mov(TEMP7, TEMP6),
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Div(TEMP7, SCRATCH),
                ]);
                self.emit_round_nearest_even(TEMP5, TEMP4, TEMP7);
                self.code.extend([
                    Instruction::Jump(apply_sign),
                    // Inf / NaN.
                    Instruction::Label(is_nonfinite),
                    Instruction::JumpZero(TEMP4, is_inf),
                    Instruction::Imm(SCRATCH, 1u64 << 29),
                    Instruction::Div(TEMP4, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 0x0040_0000u64),
                    Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, quiet_nan),
                    Instruction::Jump(build_nan),
                    Instruction::Label(quiet_nan),
                    Instruction::Add(TEMP4, RIGHT_SCRATCH),
                    Instruction::Label(build_nan),
                    Instruction::Imm(TEMP5, 0x7f80_0000u64),
                    Instruction::Add(TEMP5, TEMP4),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_inf),
                    Instruction::Imm(TEMP5, 0x7f80_0000u64),
                    Instruction::Jump(apply_sign),
                    Instruction::Label(is_zero),
                    Instruction::Imm(TEMP5, 0),
                    Instruction::Label(apply_sign),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::Imm(SCRATCH, 0x8000_0000u64),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), TEMP5),
                ]);
            }
        }
    }

    fn emit_from_integer(
        &mut self,
        destination: ValueId,
        format: IeeeFloatFormat,
        source: IeeeFloatIntegerCarrier,
        argument: ValueId,
    ) {
        self.emit_from_integer_reg(Value(destination), format, source, Value(argument));
    }

    pub(super) fn emit_from_integer_reg(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        source: IeeeFloatIntegerCarrier,
        argument: Register,
    ) {
        let (prec, bias, sign_bit, i64_min_bits) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 127u64, 0x8000_0000u64, 0xdf00_0000u64),
            IeeeFloatFormat::Binary64 => (52u32, 1023u64, 1u64 << 63, 0xc3e0_0000_0000_0000u64),
        };
        let implicit = 1u64 << prec;
        let two_implicit = implicit << 1;

        let is_zero = self.label();
        let have_mag = self.label();
        let exact_path = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Mov(TEMP2, argument),
            Instruction::Imm(TEMP1, 0),
            Instruction::JumpZero(TEMP2, is_zero),
        ]);
        if source.is_signed() {
            let is_neg = self.label();
            let is_i64_min = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(TEMP2, SCRATCH, is_neg),
                Instruction::Jump(have_mag),
                Instruction::Label(is_neg),
                Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
                Instruction::JumpEqual(TEMP2, RIGHT_SCRATCH, is_i64_min),
                Instruction::Imm(TEMP1, 1),
                Instruction::Sub(SCRATCH, TEMP2),
                Instruction::Mov(TEMP2, SCRATCH),
                Instruction::Jump(have_mag),
                Instruction::Label(is_i64_min),
                Instruction::Imm(FLOAT_OUT, i64_min_bits),
                Instruction::Jump(done),
            ]);
        } else if source.bits() == 64 {
            let u64_high = self.label();
            let shift = 63 - prec;
            let div = 1u64 << shift;
            let half = 1u64 << (shift - 1);
            let base_exp = (bias + 63) << prec;
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(TEMP2, SCRATCH, u64_high),
                Instruction::Jump(have_mag),
                Instruction::Label(u64_high),
                // `TEMP2 = 2^63 + low63` -> `low63 = TEMP2 + (1 << 63)` in `[0, 2^63 - 1]`.
                Instruction::Imm(SCRATCH, 1u64 << 63),
                Instruction::Add(TEMP2, SCRATCH),
                Instruction::Imm(SCRATCH, div),
                Instruction::Mov(TEMP5, TEMP2),
                Instruction::Div(TEMP5, SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, base_exp),
                Instruction::Add(TEMP5, RIGHT_SCRATCH),
                Instruction::Mov(TEMP6, TEMP2),
                Instruction::Mod(TEMP6, SCRATCH),
                Instruction::Imm(TEMP7, half),
            ]);
            self.emit_round_nearest_even(TEMP5, TEMP6, TEMP7);
            self.code
                .extend([Instruction::Mov(FLOAT_OUT, TEMP5), Instruction::Jump(done)]);
        }
        // Positive magnitude `1 <= TEMP2 <= 2^63 - 1`, `TEMP1` in `{0, 1}`.
        self.code.extend([
            Instruction::Label(have_mag),
            Instruction::Imm(AUXILIARY, two_implicit),
            Instruction::JumpLess(TEMP2, AUXILIARY, exact_path),
            // `TEMP2 >= 2 * implicit`: shift right and round to nearest even via O(log n) steps.
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Imm(TEMP3, bias + u64::from(prec)),
            Instruction::Imm(TEMP6, 1),
        ]);
        self.emit_normalize_down_with_div(TEMP4, TEMP3, TEMP6, prec, RIGHT_SCRATCH);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP3, SCRATCH),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, TEMP6),
            Instruction::Mov(TEMP7, TEMP6),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Div(TEMP7, SCRATCH),
        ]);
        self.emit_round_nearest_even(TEMP5, TEMP4, TEMP7);
        self.code.extend([
            Instruction::Jump(apply_sign),
            // `1 <= TEMP2 < 2 * implicit`: exact left normalization via O(log n) binary search.
            Instruction::Label(exact_path),
            Instruction::Imm(TEMP3, bias + u64::from(prec)),
            Instruction::Imm(AUXILIARY, implicit),
        ]);
        self.emit_normalize_up(TEMP2, TEMP3, implicit, None, RIGHT_SCRATCH);
        self.code.extend([
            Instruction::Sub(TEMP2, AUXILIARY),
            Instruction::Mul(TEMP3, AUXILIARY),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Add(TEMP5, TEMP2),
            Instruction::Label(apply_sign),
            Instruction::Mov(FLOAT_OUT, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(FLOAT_OUT, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(is_zero),
            Instruction::Imm(FLOAT_OUT, 0),
            Instruction::Label(done),
            Instruction::Mov(destination, FLOAT_OUT),
        ]);
    }

    // Scales `value_reg` by `2^count_reg` (`0 <= count_reg < 64`) in O(log n)
    // binary exponentiation steps, consuming `count_reg` and clobbering `tmp_reg`.
    fn emit_pow2_scale(
        &mut self,
        value_reg: Register,
        count_reg: Register,
        tmp_reg: Register,
        max_shift: u32,
    ) {
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if shift > max_shift {
                continue;
            }
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(tmp_reg, u64::from(shift)),
                Instruction::JumpLess(count_reg, tmp_reg, skip),
                Instruction::Sub(count_reg, tmp_reg),
                Instruction::Imm(tmp_reg, 1u64 << shift),
                Instruction::Mul(value_reg, tmp_reg),
                Instruction::Label(skip),
            ]);
        }
    }

    // Normalizes non-zero `sig_reg < target` (where `target = 2^P`) upward by
    // binary search so `sig_reg` reaches `[target, 2 * target)`, decrementing
    // `exp_reg` by the exact shift count. When `min_exp` is `Some(floor)`,
    // stops once `exp_reg == floor`. Clobbers `tmp_reg`.
    fn emit_normalize_up(
        &mut self,
        sig_reg: Register,
        exp_reg: Register,
        target: u64,
        min_exp: Option<u64>,
        tmp_reg: Register,
    ) {
        let target_bits = target.trailing_zeros();
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if shift > target_bits {
                continue;
            }
            let threshold = (target >> (shift - 1)) - 1;
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(tmp_reg, threshold),
                Instruction::JumpLess(tmp_reg, sig_reg, skip),
            ]);
            if let Some(floor) = min_exp {
                self.code.extend([
                    Instruction::Imm(tmp_reg, floor + u64::from(shift)),
                    Instruction::JumpLess(exp_reg, tmp_reg, skip),
                ]);
            }
            self.code.extend([
                Instruction::Imm(tmp_reg, 1u64 << shift),
                Instruction::Mul(sig_reg, tmp_reg),
                Instruction::Imm(tmp_reg, u64::from(shift)),
                Instruction::Sub(exp_reg, tmp_reg),
                Instruction::Label(skip),
            ]);
        }
    }

    // Normalizes `val_reg >= 2^(prec + 1)` downward into `[2^prec, 2^(prec + 1))`
    // in O(log n) binary steps, accumulating the divisor `2^s` in `div_reg`
    // (initialized to `1`) and adding `s` to `exp_reg`. Clobbers `tmp_reg`.
    fn emit_normalize_down_with_div(
        &mut self,
        val_reg: Register,
        exp_reg: Register,
        div_reg: Register,
        prec: u32,
        tmp_reg: Register,
    ) {
        for shift in [32u32, 16, 8, 4, 2, 1] {
            if prec + shift > 62 {
                continue;
            }
            let threshold = 1u64 << (prec + shift);
            let factor = 1u64 << shift;
            let skip = self.label();
            self.code.extend([
                Instruction::Imm(tmp_reg, threshold),
                Instruction::JumpLess(val_reg, tmp_reg, skip),
                Instruction::Imm(tmp_reg, factor),
                Instruction::Div(val_reg, tmp_reg),
                Instruction::Mul(div_reg, tmp_reg),
                Instruction::Imm(tmp_reg, u64::from(shift)),
                Instruction::Add(exp_reg, tmp_reg),
                Instruction::Label(skip),
            ]);
        }
    }

    fn emit_truncate_to_integer(
        &mut self,
        destination: ValueId,
        format: IeeeFloatFormat,
        target: IeeeFloatIntegerCarrier,
        domain: IeeeFloatToIntegerDomain,
        argument: ValueId,
    ) {
        self.emit_truncate_to_integer_reg(
            Value(destination),
            format,
            target,
            domain,
            Value(argument),
        );
    }

    pub(super) fn emit_truncate_to_integer_reg(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        target: IeeeFloatIntegerCarrier,
        domain: IeeeFloatToIntegerDomain,
        argument: Register,
    ) {
        let (prec, bias, inf_exp) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 127u64, 255u64),
            IeeeFloatFormat::Binary64 => (52u32, 1023u64, 2047u64),
        };
        let implicit = 1u64 << prec;
        let signed = target.is_signed();
        let bits = target.bits();
        let saturating = domain == IeeeFloatToIntegerDomain::Saturating;
        let min_val: u64 = if signed {
            (-1i64 << (bits - 1)) as u64
        } else {
            0
        };
        let max_val: u64 = if signed {
            (1u64 << (bits - 1)) - 1
        } else if bits == 64 {
            u64::MAX
        } else {
            (1u64 << bits) - 1
        };

        self.emit_split_ieee_float(argument, format, TEMP1, TEMP2, None);
        let is_nonfinite = self.label();
        let is_inf = self.label();
        let is_zero = self.label();
        let underflow = self.label();
        let overflow = self.label();
        let in_range = self.label();
        let shift_left = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Div(TEMP3, SCRATCH),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, SCRATCH),
            Instruction::Imm(SCRATCH, inf_exp),
            Instruction::JumpEqual(TEMP3, SCRATCH, is_nonfinite),
            // `|x| < 1.0` truncates to exact `0` for every signed and unsigned carrier.
            Instruction::Imm(SCRATCH, bias),
            Instruction::JumpLess(TEMP3, SCRATCH, is_zero),
            Instruction::Sub(TEMP3, SCRATCH),
        ]);
        if !signed {
            // Unsigned: `|x| >= 1.0` with negative sign is `<= -1` (underflow);
            // positive `e >= bits` is `>= 2^bits` (overflow).
            let pos_unsigned = self.label();
            self.code.extend([
                Instruction::JumpZero(TEMP1, pos_unsigned),
                Instruction::Jump(underflow),
                Instruction::Label(pos_unsigned),
                Instruction::Imm(SCRATCH, u64::from(bits - 1)),
                Instruction::JumpLess(SCRATCH, TEMP3, overflow),
                Instruction::Jump(in_range),
            ]);
        } else {
            let limit = u64::from(bits - 1);
            let exact_min = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, limit),
                Instruction::JumpLess(TEMP3, SCRATCH, in_range),
                // `e >= bits - 1`: positive always overflows `2^(bits-1) - 1`.
                Instruction::JumpZero(TEMP1, overflow),
                // Negative `e > bits - 1` always underflows `-2^(bits-1)`.
                Instruction::JumpLess(SCRATCH, TEMP3, underflow),
            ]);
            // Negative `e == bits - 1`: truncates to exact `min_val` iff the
            // fractional tail contributes `< 1`.
            if u32::from(bits - 1) <= prec {
                let frac_limit = 1u64 << (prec - u32::from(bits - 1));
                self.code.extend([
                    Instruction::Imm(SCRATCH, frac_limit),
                    Instruction::JumpLess(TEMP4, SCRATCH, exact_min),
                    Instruction::Jump(underflow),
                ]);
            } else {
                self.code.extend([
                    Instruction::JumpZero(TEMP4, exact_min),
                    Instruction::Jump(underflow),
                ]);
            }
            self.code.extend([
                Instruction::Label(exact_min),
                Instruction::Imm(FLOAT_OUT, min_val),
                Instruction::Jump(done),
            ]);
        }

        // In-range magnitude extraction (`0 <= e <= 63`).
        self.code.extend([
            Instruction::Label(in_range),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Imm(SCRATCH, u64::from(prec)),
            Instruction::JumpLess(SCRATCH, TEMP3, shift_left),
            // `e <= prec`: divide `sig` by `2^(prec - e)` via O(log n) binary scaling.
            Instruction::Mov(TEMP5, SCRATCH),
            Instruction::Sub(TEMP5, TEMP3),
            Instruction::Imm(TEMP6, 1),
        ]);
        self.emit_pow2_scale(TEMP6, TEMP5, RIGHT_SCRATCH, prec);
        self.code.extend([
            Instruction::Div(TEMP4, TEMP6),
            Instruction::Jump(apply_sign),
            // `e > prec`: scale `sig` by `2^(e - prec)` (wrapping u64 bit 63 is exact for u64).
            Instruction::Label(shift_left),
            Instruction::Mov(TEMP5, TEMP3),
            Instruction::Sub(TEMP5, SCRATCH),
        ]);
        self.emit_pow2_scale(TEMP4, TEMP5, RIGHT_SCRATCH, u32::from(bits) - prec);
        self.code.push(Instruction::Label(apply_sign));
        if signed {
            self.code.extend([
                Instruction::Mov(FLOAT_OUT, TEMP4),
                Instruction::JumpZero(TEMP1, done),
                Instruction::Imm(FLOAT_OUT, 0),
                Instruction::Sub(FLOAT_OUT, TEMP4),
                Instruction::Jump(done),
            ]);
        } else {
            self.code
                .extend([Instruction::Mov(FLOAT_OUT, TEMP4), Instruction::Jump(done)]);
        }

        // Non-finite, zero, underflow, and overflow handlers.
        self.code.push(Instruction::Label(is_nonfinite));
        if saturating {
            self.code.extend([
                Instruction::JumpZero(TEMP4, is_inf),
                // NaN saturates to `0`.
                Instruction::Imm(FLOAT_OUT, 0),
                Instruction::Jump(done),
                Instruction::Label(is_inf),
                Instruction::JumpZero(TEMP1, overflow),
                Instruction::Label(underflow),
                Instruction::Imm(FLOAT_OUT, min_val),
                Instruction::Jump(done),
                Instruction::Label(overflow),
                Instruction::Imm(FLOAT_OUT, max_val),
                Instruction::Jump(done),
            ]);
        } else {
            self.code.extend([
                Instruction::Label(is_inf),
                Instruction::Label(underflow),
                Instruction::Label(overflow),
                Instruction::Trap,
            ]);
        }
        self.code.extend([
            Instruction::Label(is_zero),
            Instruction::Imm(FLOAT_OUT, 0),
            Instruction::Label(done),
            Instruction::Mov(destination, FLOAT_OUT),
        ]);
    }

    // Unpacks a non-zero finite float magnitude (`1 <= abs_reg < inf`) into
    // signed biased exponent `exp_dst` and normalized significand `sig_dst` in
    // `[implicit, 2 * implicit - 1]`. Clobbers only `SCRATCH`, `RIGHT_SCRATCH`,
    // `exp_dst`, and `sig_dst`.
    fn emit_unpack_normalized(
        &mut self,
        abs_reg: Register,
        format: IeeeFloatFormat,
        exp_dst: Register,
        sig_dst: Register,
    ) {
        let implicit = match format {
            IeeeFloatFormat::Binary32 => 1u64 << 23,
            IeeeFloatFormat::Binary64 => 1u64 << 52,
        };
        let is_sub = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(exp_dst, abs_reg),
            Instruction::Div(exp_dst, SCRATCH),
            Instruction::Mov(sig_dst, abs_reg),
            Instruction::Mod(sig_dst, SCRATCH),
            Instruction::JumpZero(exp_dst, is_sub),
            Instruction::Add(sig_dst, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(is_sub),
            Instruction::Imm(exp_dst, 1),
        ]);
        self.emit_normalize_up(sig_dst, exp_dst, implicit, None, RIGHT_SCRATCH);
        self.code.push(Instruction::Label(done));
    }

    // Rounds `mant_reg` according to `rounding`, sign `sign_reg` (`0` = `+`,
    // `1` = `-`), remainder `rem_reg`, and half-way threshold `half_reg`.
    // Clobbers `SCRATCH` and `RIGHT_SCRATCH`.
    fn emit_round_mantissa(
        &mut self,
        mant_reg: Register,
        sign_reg: Register,
        rem_reg: Register,
        half_reg: Register,
        rounding: AlphaRounding,
    ) {
        match rounding {
            AlphaRounding::NearestEven => {
                self.emit_round_nearest_even(mant_reg, rem_reg, half_reg);
            }
            AlphaRounding::TowardZero => {}
            AlphaRounding::TowardPositive => {
                let inc = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(rem_reg, done),
                    Instruction::JumpZero(sign_reg, inc),
                    Instruction::Jump(done),
                    Instruction::Label(inc),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(mant_reg, SCRATCH),
                    Instruction::Label(done),
                ]);
            }
            AlphaRounding::TowardNegative => {
                let done = self.label();
                self.code.extend([
                    Instruction::JumpZero(rem_reg, done),
                    Instruction::JumpZero(sign_reg, done),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(mant_reg, SCRATCH),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    // Loads the IEEE 754 finite-overflow magnitude into `destination` (either `inf` or
    // `MAX_FINITE = inf - 1`) according to `rounding` and `sign_reg`.
    fn emit_load_overflow_magnitude(
        &mut self,
        destination: Register,
        sign_reg: Register,
        inf: u64,
        rounding: AlphaRounding,
    ) {
        match rounding {
            AlphaRounding::NearestEven => {
                self.code.push(Instruction::Imm(destination, inf));
            }
            AlphaRounding::TowardZero => {
                self.code.push(Instruction::Imm(destination, inf - 1));
            }
            AlphaRounding::TowardPositive => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(destination, inf),
                    Instruction::JumpZero(sign_reg, done),
                    Instruction::Imm(destination, inf - 1),
                    Instruction::Label(done),
                ]);
            }
            AlphaRounding::TowardNegative => {
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(destination, inf - 1),
                    Instruction::JumpZero(sign_reg, done),
                    Instruction::Imm(destination, inf),
                    Instruction::Label(done),
                ]);
            }
        }
    }

    // Rounds and packs `(sign_reg = TEMP1, exp_reg = TEMP5, sig_reg = TEMP2)`
    // with `sig_reg` in `[8 * implicit, 16 * implicit - 1]` (exact G, R, S bits
    // in bits 2..0) into IEEE 754 `destination`, handling subnormal underflow with
    // sticky preservation, rounding under `rounding`, carry propagation, and
    // directed overflow handling.
    fn emit_pack_rounded_float(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        rounding: AlphaRounding,
    ) {
        let (prec, inf_exp, inf, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (23u32, 255u64, 0x7f80_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (52u32, 2047u64, 0x7ff0_0000_0000_0000u64, 1u64 << 63),
        };
        let implicit = 1u64 << prec;

        let is_sub = self.label();
        let sub_underflow = self.label();
        let sub_sticky = self.label();
        let ready_round = self.label();
        let check_ovf = self.label();
        let pack_sub = self.label();
        let pack_ovf = self.label();
        let apply_sign = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Imm(SCRATCH, 1),
            Instruction::JumpLess(TEMP5, SCRATCH, is_sub),
            Instruction::Jump(ready_round),
            // Subnormal / underflow: shift right by `1 - res_exp` with sticky bit 0.
            Instruction::Label(is_sub),
            Instruction::Mov(TEMP6, SCRATCH),
            Instruction::Sub(TEMP6, TEMP5),
            Instruction::Imm(TEMP5, 1),
            Instruction::Imm(SCRATCH, u64::from(prec) + 3),
            Instruction::JumpLess(SCRATCH, TEMP6, sub_underflow),
            Instruction::Imm(TEMP7, 1),
        ]);
        self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, prec + 3);
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mod(SCRATCH, TEMP7),
            Instruction::Div(TEMP2, TEMP7),
            Instruction::JumpZero(SCRATCH, ready_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, sub_sticky),
            Instruction::Jump(ready_round),
            Instruction::Label(sub_sticky),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Jump(ready_round),
            Instruction::Label(sub_underflow),
            Instruction::Imm(TEMP2, 1),
            // Round (`mant = sig / 8`, `grs = sig % 8`, `half = 4`).
            Instruction::Label(ready_round),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Mov(TEMP6, TEMP2),
            Instruction::Mod(TEMP6, SCRATCH),
            Instruction::Imm(TEMP7, 4),
        ]);
        self.emit_round_mantissa(TEMP4, TEMP1, TEMP6, TEMP7, rounding);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit << 1),
            Instruction::JumpLess(TEMP4, SCRATCH, check_ovf),
            Instruction::Imm(TEMP4, implicit),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP5, SCRATCH),
            Instruction::Label(check_ovf),
            Instruction::Imm(SCRATCH, inf_exp - 1),
            Instruction::JumpLess(SCRATCH, TEMP5, pack_ovf),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::JumpLess(TEMP4, SCRATCH, pack_sub),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP5, SCRATCH),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_sub),
            Instruction::Mov(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_ovf),
        ]);
        self.emit_load_overflow_magnitude(TEMP5, TEMP1, inf, rounding);
        self.code.extend([
            Instruction::Label(apply_sign),
            Instruction::Mov(destination, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Label(done),
        ]);
    }

    fn emit_add_sub(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        subtract: bool,
        rounding: AlphaRounding,
    ) {
        let (prec, inf_exp, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                255u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                2047u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        let implicit = 1u64 << prec;

        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        if subtract {
            self.code.extend([
                Instruction::Imm(SCRATCH, 1),
                Instruction::Sub(SCRATCH, TEMP3),
                Instruction::Mov(TEMP3, SCRATCH),
            ]);
        }

        let return_nan = self.label();
        let do_swap = self.label();
        let ordered = self.label();
        let a_is_inf = self.label();
        let both_inf = self.label();
        let both_zero = self.label();
        let return_a = self.label();
        let set_same = self.label();
        let got_same = self.label();
        let a_sub = self.label();
        let a_unpacked = self.label();
        let b_sub = self.label();
        let b_unpacked = self.label();
        let sticky_only = self.label();
        let set_sticky = self.label();
        let aligned = self.label();
        let do_sub = self.label();
        let add_sticky = self.label();
        let pack_round = self.label();
        let check_ovf = self.label();
        let pack_sub = self.label();
        let pack_ovf = self.label();
        let return_inf = self.label();
        let apply_sign = self.label();
        let return_cancel_zero = self.label();
        let done = self.label();

        // NaN check before ordering.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            // Order so `TEMP2 >= TEMP4` (`|a| >= |b|`).
            Instruction::JumpLess(TEMP2, TEMP4, do_swap),
            Instruction::Jump(ordered),
            Instruction::Label(do_swap),
            Instruction::Mov(SCRATCH, TEMP1),
            Instruction::Mov(TEMP1, TEMP3),
            Instruction::Mov(TEMP3, SCRATCH),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mov(TEMP2, TEMP4),
            Instruction::Mov(TEMP4, SCRATCH),
            Instruction::Label(ordered),
            // Special cases: Infinity and Zero.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_is_inf),
            Instruction::JumpZero(TEMP2, both_zero),
            Instruction::JumpZero(TEMP4, return_a),
            // Record `TEMP3 = (s_a == s_b ? 1 : 0)`, keeping `TEMP1 = res_sign = s_a`.
            Instruction::JumpEqual(TEMP1, TEMP3, set_same),
            Instruction::Imm(TEMP3, 0),
            Instruction::Jump(got_same),
            Instruction::Label(set_same),
            Instruction::Imm(TEMP3, 1),
            Instruction::Label(got_same),
            // Unpack `a` into `TEMP5 = exp_a (>= 1)`, `TEMP2 = sig_a * 8`.
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(TEMP5, TEMP2),
            Instruction::Div(TEMP5, SCRATCH),
            Instruction::Mod(TEMP2, SCRATCH),
            Instruction::JumpZero(TEMP5, a_sub),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Jump(a_unpacked),
            Instruction::Label(a_sub),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(a_unpacked),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mul(TEMP2, SCRATCH),
            // Unpack `b` into `TEMP6 = exp_b (>= 1)`, `TEMP4 = sig_b * 8`.
            Instruction::Imm(SCRATCH, implicit),
            Instruction::Mov(TEMP6, TEMP4),
            Instruction::Div(TEMP6, SCRATCH),
            Instruction::Mod(TEMP4, SCRATCH),
            Instruction::JumpZero(TEMP6, b_sub),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Jump(b_unpacked),
            Instruction::Label(b_sub),
            Instruction::Imm(TEMP6, 1),
            Instruction::Label(b_unpacked),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mul(TEMP4, SCRATCH),
            // Align `b` by `diff = exp_a - exp_b` (`TEMP6`) with sticky bit in bit 0.
            Instruction::Mov(SCRATCH, TEMP5),
            Instruction::Sub(SCRATCH, TEMP6),
            Instruction::Mov(TEMP6, SCRATCH),
            Instruction::JumpZero(TEMP6, aligned),
            Instruction::Imm(SCRATCH, u64::from(prec) + 2),
            Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
            Instruction::Imm(TEMP7, 1),
        ]);
        self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, prec + 2);
        self.code.extend([
            Instruction::Mov(SCRATCH, TEMP4),
            Instruction::Mod(SCRATCH, TEMP7),
            Instruction::Div(TEMP4, TEMP7),
            Instruction::JumpZero(SCRATCH, aligned),
            Instruction::Mov(SCRATCH, TEMP4),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, set_sticky),
            Instruction::Jump(aligned),
            Instruction::Label(set_sticky),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Jump(aligned),
            Instruction::Label(sticky_only),
            Instruction::Imm(TEMP4, 1),
            Instruction::Label(aligned),
            // Combine significands.
            Instruction::JumpZero(TEMP3, do_sub),
            // Same sign: add and handle 1-bit right-shift carry with sticky.
            Instruction::Add(TEMP2, TEMP4),
            Instruction::Imm(SCRATCH, implicit << 4),
            Instruction::JumpLess(TEMP2, SCRATCH, pack_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::Div(TEMP2, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, 1),
            Instruction::Add(TEMP5, AUXILIARY),
            Instruction::JumpZero(SCRATCH, pack_round),
            Instruction::Mov(SCRATCH, TEMP2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, add_sticky),
            Instruction::Jump(pack_round),
            Instruction::Label(add_sticky),
            Instruction::Add(TEMP2, AUXILIARY),
            Instruction::Jump(pack_round),
            // Opposite signs: subtract and normalize left while `sig < 8 * implicit && exp > 1`.
            Instruction::Label(do_sub),
            Instruction::Sub(TEMP2, TEMP4),
            Instruction::JumpZero(TEMP2, return_cancel_zero),
        ]);
        self.emit_normalize_up(TEMP2, TEMP5, implicit << 3, Some(1), RIGHT_SCRATCH);
        self.code.extend([
            // Pack and round (`mant = sig / 8`, `grs = sig % 8`, `half = 4`).
            Instruction::Label(pack_round),
            Instruction::Imm(SCRATCH, 8),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Mov(TEMP6, TEMP2),
            Instruction::Mod(TEMP6, SCRATCH),
            Instruction::Imm(TEMP7, 4),
        ]);
        self.emit_round_mantissa(TEMP4, TEMP1, TEMP6, TEMP7, rounding);
        self.code.extend([
            Instruction::Imm(SCRATCH, implicit << 1),
            Instruction::JumpLess(TEMP4, SCRATCH, check_ovf),
            Instruction::Imm(TEMP4, implicit),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP5, SCRATCH),
            Instruction::Label(check_ovf),
            Instruction::Imm(SCRATCH, inf_exp - 1),
            Instruction::JumpLess(SCRATCH, TEMP5, pack_ovf),
            Instruction::Imm(SCRATCH, implicit),
            Instruction::JumpLess(TEMP4, SCRATCH, pack_sub),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Mul(TEMP5, SCRATCH),
            Instruction::Add(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_sub),
            Instruction::Mov(TEMP5, TEMP4),
            Instruction::Jump(apply_sign),
            Instruction::Label(pack_ovf),
        ]);
        self.emit_load_overflow_magnitude(TEMP5, TEMP1, inf, rounding);
        self.code.extend([
            Instruction::Jump(apply_sign),
            // Special exits.
            Instruction::Label(a_is_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, both_inf),
            Instruction::Jump(return_inf),
            Instruction::Label(both_inf),
            Instruction::JumpEqual(TEMP1, TEMP3, return_inf),
            Instruction::Jump(return_nan),
            Instruction::Label(both_zero),
            if rounding == AlphaRounding::TowardNegative {
                Instruction::Add(TEMP1, TEMP3)
            } else {
                Instruction::Mul(TEMP1, TEMP3)
            },
            Instruction::Imm(TEMP5, 0),
            Instruction::Jump(apply_sign),
            Instruction::Label(return_a),
            Instruction::Mov(TEMP5, TEMP2),
            Instruction::Jump(apply_sign),
            Instruction::Label(return_inf),
            Instruction::Imm(TEMP5, inf),
            Instruction::Label(apply_sign),
            Instruction::Mov(destination, TEMP5),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Jump(done),
            Instruction::Label(return_cancel_zero),
            Instruction::Imm(
                destination,
                if rounding == AlphaRounding::TowardNegative {
                    sign_bit
                } else {
                    0
                },
            ),
            Instruction::Label(done),
        ]);
    }

    fn emit_multiply(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        rounding: AlphaRounding,
    ) {
        let (bias, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (127u64, 0x7f80_0000u64, 0x7fc0_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);

        let sign_zero = self.label();
        let got_sign = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_inf = self.label();
        let return_inf = self.label();
        let return_zero = self.label();
        let mul_pack = self.label();
        let done = self.label();

        self.code.extend([
            // Result sign `TEMP1 = s_a ^ s_b`.
            Instruction::JumpEqual(TEMP1, TEMP3, sign_zero),
            Instruction::Imm(TEMP1, 1),
            Instruction::Jump(got_sign),
            Instruction::Label(sign_zero),
            Instruction::Imm(TEMP1, 0),
            Instruction::Label(got_sign),
            // Special cases: NaN, Infinity, Zero.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, b_inf),
            Instruction::JumpZero(TEMP2, return_zero),
            Instruction::JumpZero(TEMP4, return_zero),
        ]);

        // Unpack and normalize both finite non-zero significands.
        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Add(TEMP5, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(TEMP5, SCRATCH),
        ]);

        match format {
            IeeeFloatFormat::Binary32 => {
                let no_carry = self.label();
                let norm_ready = self.label();
                let set_sticky = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP2, TEMP3),
                    Instruction::Mul(TEMP2, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 47),
                    Instruction::JumpLess(TEMP2, SCRATCH, no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(TEMP5, RIGHT_SCRATCH),
                    Instruction::Jump(norm_ready),
                    Instruction::Label(no_carry),
                    Instruction::Add(TEMP2, TEMP2),
                    Instruction::Label(norm_ready),
                    Instruction::Imm(SCRATCH, 1u64 << 21),
                    Instruction::Mov(TEMP6, TEMP2),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Div(TEMP2, SCRATCH),
                    Instruction::JumpZero(TEMP6, mul_pack),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, set_sticky),
                    Instruction::Jump(mul_pack),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                ]);
            }
            IeeeFloatFormat::Binary64 => {
                // Exact 106-bit product via 26-bit split (every intermediate < 2^54 < 2^63).
                let no_carry = self.label();
                let sticky_check = self.label();
                let set_sticky = self.label();
                let base26 = 1u64 << 26;
                self.code.extend([
                    Instruction::Imm(SCRATCH, base26),
                    Instruction::Mov(TEMP2, TEMP3),
                    Instruction::Div(TEMP2, SCRATCH), // a_hi
                    Instruction::Mod(TEMP3, SCRATCH), // a_lo
                    Instruction::Mov(TEMP6, TEMP4),
                    Instruction::Div(TEMP6, SCRATCH), // b_hi
                    Instruction::Mod(TEMP4, SCRATCH), // b_lo
                    Instruction::Mov(TEMP7, TEMP3),
                    Instruction::Mul(TEMP7, TEMP4), // p_lo = a_lo * b_lo
                    Instruction::Mul(TEMP4, TEMP2), // a_hi * b_lo
                    Instruction::Mul(TEMP3, TEMP6), // a_lo * b_hi
                    Instruction::Add(TEMP4, TEMP3), // p_mid
                    Instruction::Mul(TEMP2, TEMP6), // p_hi = a_hi * b_hi
                    // Combine `(p_hi, p_mid, p_lo)` into `(hi = TEMP6, lo = TEMP7)` base 2^52.
                    Instruction::Mov(TEMP3, TEMP4),
                    Instruction::Mod(TEMP3, SCRATCH),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Add(TEMP7, TEMP3),
                    Instruction::Div(TEMP4, SCRATCH),
                    Instruction::Mov(TEMP6, TEMP2),
                    Instruction::Add(TEMP6, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP6, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    // Normalize `(hi, lo)` into `TEMP2` (`[2^55, 2^56 - 1]`) with sticky bit 0.
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(TEMP6, SCRATCH, no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(TEMP5, RIGHT_SCRATCH),
                    Instruction::Mov(TEMP2, TEMP6),
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 50),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    Instruction::Jump(sticky_check),
                    Instruction::Label(no_carry),
                    Instruction::Mov(TEMP2, TEMP6),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 49),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    Instruction::Label(sticky_check),
                    Instruction::JumpZero(TEMP7, mul_pack),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, set_sticky),
                    Instruction::Jump(mul_pack),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                ]);
            }
        }
        self.code.push(Instruction::Label(mul_pack));
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(a_inf),
            Instruction::JumpZero(TEMP4, return_nan),
            Instruction::Jump(return_inf),
            Instruction::Label(b_inf),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    fn emit_divide(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        rounding: AlphaRounding,
    ) {
        let (prec, bias, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                127u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);

        let sign_zero = self.label();
        let got_sign = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_zero = self.label();
        let return_inf = self.label();
        let return_zero = self.label();
        let div_scale = self.label();
        let div_loop_init = self.label();
        let div_loop = self.label();
        let div_next = self.label();
        let div_done = self.label();
        let div_pack = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::JumpEqual(TEMP1, TEMP3, sign_zero),
            Instruction::Imm(TEMP1, 1),
            Instruction::Jump(got_sign),
            Instruction::Label(sign_zero),
            Instruction::Imm(TEMP1, 0),
            Instruction::Label(got_sign),
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, return_zero),
            Instruction::JumpZero(TEMP4, b_zero),
            Instruction::JumpZero(TEMP2, return_zero),
        ]);

        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Sub(TEMP5, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Add(TEMP5, SCRATCH),
            // Ensure `1.0 <= sig_a / sig_b < 2.0`.
            Instruction::JumpLess(TEMP3, TEMP4, div_scale),
            Instruction::Jump(div_loop_init),
            Instruction::Label(div_scale),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(TEMP5, SCRATCH),
            // Binary restoring long division for `prec + 3` bits + exact sticky bit.
            Instruction::Label(div_loop_init),
            Instruction::Imm(TEMP2, 0),
            Instruction::Imm(TEMP6, u64::from(prec) + 3),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Label(div_loop),
            Instruction::JumpZero(TEMP6, div_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpLess(TEMP3, TEMP4, div_next),
            Instruction::Sub(TEMP3, TEMP4),
            Instruction::Add(TEMP2, RIGHT_SCRATCH),
            Instruction::Label(div_next),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Sub(TEMP6, RIGHT_SCRATCH),
            Instruction::Jump(div_loop),
            Instruction::Label(div_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpZero(TEMP3, div_pack),
            Instruction::Add(TEMP2, RIGHT_SCRATCH),
            Instruction::Label(div_pack),
        ]);
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, return_nan),
            Instruction::Jump(return_inf),
            Instruction::Label(b_zero),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    fn emit_square_root(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        argument: Register,
        rounding: AlphaRounding,
    ) {
        let (prec, bias, inf, qnan, sign_bit, top_shift) = match format {
            IeeeFloatFormat::Binary32 => (
                23u32,
                127u64,
                0x7f80_0000u64,
                0x7fc0_0000u64,
                0x8000_0000u64,
                1u64 << 24,
            ),
            IeeeFloatFormat::Binary64 => (
                52u32,
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
                1u64 << 52,
            ),
        };
        self.emit_split_ieee_float(argument, format, TEMP1, TEMP2, None);

        let return_nan = self.label();
        let return_zero = self.label();
        let is_pos = self.label();
        let return_inf = self.label();
        let even_exp = self.label();
        let sqrt_loop = self.label();
        let sqrt_next = self.label();
        let sqrt_done = self.label();
        let sqrt_pack = self.label();
        let done = self.label();

        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpZero(TEMP2, return_zero),
            Instruction::JumpZero(TEMP1, is_pos),
            Instruction::Jump(return_nan),
            Instruction::Label(is_pos),
            Instruction::JumpEqual(TEMP2, SCRATCH, return_inf),
        ]);

        // Unpack positive finite non-zero operand; adjust odd unbiased exponent so
        // `1.0 <= m < 4.0` and `res_exp = (u_exp / 2) + bias`.
        self.emit_unpack_normalized(TEMP2, format, TEMP5, TEMP3);
        self.code.extend([
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(TEMP5, SCRATCH),
            Instruction::Mov(SCRATCH, TEMP5),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
            Instruction::JumpZero(SCRATCH, even_exp),
            Instruction::Add(TEMP3, TEMP3),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(TEMP5, SCRATCH),
            Instruction::Label(even_exp),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Div(TEMP5, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Add(TEMP5, SCRATCH),
        ]);
        if format == IeeeFloatFormat::Binary32 {
            // Pad 25-bit significand to even 26 bits (`< 2^26`) for 2-bit pair extraction.
            self.code.push(Instruction::Add(TEMP3, TEMP3));
        }
        // Digit-by-digit binary square root for `prec + 3` bits + exact sticky bit.
        self.code.extend([
            Instruction::Imm(TEMP2, 0),
            Instruction::Imm(TEMP4, 0),
            Instruction::Imm(TEMP6, u64::from(prec) + 3),
            Instruction::Imm(TEMP7, top_shift),
            Instruction::Label(sqrt_loop),
            Instruction::JumpZero(TEMP6, sqrt_done),
            Instruction::Mov(SCRATCH, TEMP3),
            Instruction::Div(SCRATCH, TEMP7),
            Instruction::Mod(TEMP3, TEMP7),
            Instruction::Imm(RIGHT_SCRATCH, 4),
            Instruction::Mul(TEMP3, RIGHT_SCRATCH),
            Instruction::Mul(TEMP4, RIGHT_SCRATCH),
            Instruction::Add(TEMP4, SCRATCH),
            Instruction::Mov(AUXILIARY, TEMP2),
            Instruction::Mul(AUXILIARY, RIGHT_SCRATCH),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(AUXILIARY, SCRATCH),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpLess(TEMP4, AUXILIARY, sqrt_next),
            Instruction::Sub(TEMP4, AUXILIARY),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Label(sqrt_next),
            Instruction::Sub(TEMP6, SCRATCH),
            Instruction::Jump(sqrt_loop),
            Instruction::Label(sqrt_done),
            Instruction::Add(TEMP2, TEMP2),
            Instruction::JumpZero(TEMP4, sqrt_pack),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(TEMP2, SCRATCH),
            Instruction::Label(sqrt_pack),
        ]);
        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            Instruction::Label(return_zero),
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_inf),
            Instruction::Imm(destination, inf),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    // Exact IEEE 754-2019 single-rounding fused multiply-add `round(a * b + c)`
    // across `binary32` (exact 51-bit accumulator) and `binary64` (exact
    // 110-bit 2-limb base-2^55 accumulator) and all four rounding directions.
    fn emit_fma(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        addend: Register,
        rounding: AlphaRounding,
    ) {
        let (bias, inf, qnan, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (127u64, 0x7f80_0000u64, 0x7fc0_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (
                1023u64,
                0x7ff0_0000_0000_0000u64,
                0x7ff8_0000_0000_0000u64,
                1u64 << 63,
            ),
        };

        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        self.emit_split_ieee_float(addend, format, FMA_SC, FMA_ABSC, None);

        let sp_zero = self.label();
        let got_sp = self.label();
        let return_nan = self.label();
        let a_inf = self.label();
        let b_inf = self.label();
        let prod_is_inf = self.label();
        let prod_and_c_inf = self.label();
        let return_prod_inf = self.label();
        let return_c_inf = self.label();
        let prod_zero = self.label();
        let both_zero = self.label();
        let return_cancel_zero = self.label();
        let done = self.label();

        self.code.extend([
            // Product sign `FMA_SP = s_a ^ s_b`.
            Instruction::JumpEqual(TEMP1, TEMP3, sp_zero),
            Instruction::Imm(FMA_SP, 1),
            Instruction::Jump(got_sp),
            Instruction::Label(sp_zero),
            Instruction::Imm(FMA_SP, 0),
            Instruction::Label(got_sp),
            // Special cases in exact IEEE 754-2019 order:
            // 1. Any NaN -> qNaN.
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, return_nan),
            Instruction::JumpLess(SCRATCH, TEMP4, return_nan),
            Instruction::JumpLess(SCRATCH, FMA_ABSC, return_nan),
            // 2. Inf in `a` or `b` (`Inf * 0 + c -> qNaN`, `Inf + (-Inf) -> qNaN`).
            Instruction::JumpEqual(TEMP2, SCRATCH, a_inf),
            Instruction::JumpEqual(TEMP4, SCRATCH, b_inf),
            // 3. Finite `a`, `b` with infinite `c` -> `c`.
            Instruction::JumpEqual(FMA_ABSC, SCRATCH, return_c_inf),
            // 4. Finite `a`, `b`, `c` with `a == 0` or `b == 0`.
            Instruction::JumpZero(TEMP2, prod_zero),
            Instruction::JumpZero(TEMP4, prod_zero),
        ]);

        // Unpack and normalize both finite non-zero factors.
        self.emit_unpack_normalized(TEMP2, format, FMA_EP, TEMP3);
        self.emit_unpack_normalized(TEMP4, format, TEMP6, TEMP4);
        self.code.extend([
            Instruction::Add(FMA_EP, TEMP6),
            Instruction::Imm(SCRATCH, bias),
            Instruction::Sub(FMA_EP, SCRATCH),
        ]);

        match format {
            IeeeFloatFormat::Binary32 => {
                // Exact 51-bit representation (`[2^50, 2^51 - 1]` = 48 exact bits + 3 GRS bits).
                let prod_no_carry = self.label();
                let prod_ready = self.label();
                let f32_pack = self.label();
                let check_mag = self.label();
                let do_swap = self.label();
                let ordered = self.label();
                let align_sticky = self.label();
                let sticky_only = self.label();
                let aligned = self.label();
                let do_add = self.label();
                let do_sub = self.label();
                let add_sticky = self.label();
                let pack_set_sticky = self.label();
                let pack_ready = self.label();

                self.code.extend([
                    Instruction::Mov(FMA_PHI, TEMP3),
                    Instruction::Mul(FMA_PHI, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 47),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, prod_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Jump(prod_ready),
                    Instruction::Label(prod_no_carry),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Label(prod_ready),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(FMA_PHI, SCRATCH),
                    // If `c == 0`, skip addend and round exact product directly.
                    Instruction::JumpZero(FMA_ABSC, f32_pack),
                ]);
                self.emit_unpack_normalized(FMA_ABSC, format, FMA_EC, FMA_ABSC);
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1u64 << 27),
                    Instruction::Mul(FMA_ABSC, SCRATCH),
                    // Order so `P = (FMA_SP, FMA_EP, FMA_PHI) >= C = (FMA_SC, FMA_EC, FMA_ABSC)`.
                    Instruction::JumpLess(FMA_EP, FMA_EC, do_swap),
                    Instruction::JumpEqual(FMA_EP, FMA_EC, check_mag),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_mag),
                    Instruction::JumpLess(FMA_PHI, FMA_ABSC, do_swap),
                    Instruction::Jump(ordered),
                    Instruction::Label(do_swap),
                    Instruction::Mov(SCRATCH, FMA_SP),
                    Instruction::Mov(FMA_SP, FMA_SC),
                    Instruction::Mov(FMA_SC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_EP),
                    Instruction::Mov(FMA_EP, FMA_EC),
                    Instruction::Mov(FMA_EC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mov(FMA_PHI, FMA_ABSC),
                    Instruction::Mov(FMA_ABSC, SCRATCH),
                    Instruction::Label(ordered),
                    // Align `FMA_ABSC` right by `diff = FMA_EP - FMA_EC` (`TEMP6`) with sticky bit 0.
                    Instruction::Mov(TEMP6, FMA_EP),
                    Instruction::Sub(TEMP6, FMA_EC),
                    Instruction::JumpZero(TEMP6, aligned),
                    Instruction::Imm(SCRATCH, 50),
                    Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 50);
                self.code.extend([
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Mod(SCRATCH, TEMP7),
                    Instruction::Div(FMA_ABSC, TEMP7),
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, align_sticky),
                    Instruction::Jump(aligned),
                    Instruction::Label(align_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(FMA_ABSC, SCRATCH),
                    Instruction::Jump(aligned),
                    Instruction::Label(sticky_only),
                    Instruction::Imm(FMA_ABSC, 1),
                    Instruction::Label(aligned),
                    // Combine `FMA_PHI` and `FMA_ABSC`.
                    Instruction::JumpEqual(FMA_SP, FMA_SC, do_add),
                    Instruction::Jump(do_sub),
                    Instruction::Label(do_add),
                    Instruction::Add(FMA_PHI, FMA_ABSC),
                    Instruction::Imm(SCRATCH, 1u64 << 51),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, f32_pack),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Add(FMA_EP, AUXILIARY),
                    Instruction::JumpZero(SCRATCH, f32_pack),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, add_sticky),
                    Instruction::Jump(f32_pack),
                    Instruction::Label(add_sticky),
                    Instruction::Add(FMA_PHI, AUXILIARY),
                    Instruction::Jump(f32_pack),
                    Instruction::Label(do_sub),
                    Instruction::Sub(FMA_PHI, FMA_ABSC),
                    Instruction::JumpZero(FMA_PHI, return_cancel_zero),
                ]);
                self.emit_normalize_up(FMA_PHI, FMA_EP, 1u64 << 50, None, RIGHT_SCRATCH);
                self.code.extend([
                    // Compress `[2^50, 2^51 - 1]` -> `TEMP2` in `[2^26, 2^27 - 1]` with sticky bit 0.
                    Instruction::Label(f32_pack),
                    Instruction::Imm(SCRATCH, 1u64 << 24),
                    Instruction::Mov(TEMP6, FMA_PHI),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::Mov(TEMP2, FMA_PHI),
                    Instruction::Div(TEMP2, SCRATCH),
                    Instruction::JumpZero(TEMP6, pack_ready),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, pack_set_sticky),
                    Instruction::Jump(pack_ready),
                    Instruction::Label(pack_set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                    Instruction::Label(pack_ready),
                    Instruction::Mov(TEMP1, FMA_SP),
                    Instruction::Mov(TEMP5, FMA_EP),
                ]);
            }
            IeeeFloatFormat::Binary64 => {
                // Exact 106-bit product via 26-bit split -> 2-limb base-2^55 accumulator
                // `(FMA_PHI in [2^53, 2^54 - 1], FMA_PLO in [0, 2^55 - 1])`.
                let base26 = 1u64 << 26;
                let base55 = 1u64 << 55;
                let prod_no_carry = self.label();
                let prod_ready = self.label();
                let f64_pack = self.label();
                let check_hi = self.label();
                let check_lo = self.label();
                let do_swap = self.label();
                let ordered = self.label();
                let sticky_only = self.label();
                let shift_small = self.label();
                let med_no_lo = self.label();
                let apply_sticky = self.label();
                let set_sticky = self.label();
                let aligned = self.label();
                let do_add = self.label();
                let add_no_lo_carry = self.label();
                let add_set_sticky = self.label();
                let do_sub = self.label();
                let sub_borrow = self.label();
                let sub_no_borrow = self.label();
                let sub_hi_zero = self.label();
                let sub_norm_loop = self.label();
                let sub_norm_step = self.label();
                let sub_norm_no_carry = self.label();
                let pack_set_sticky = self.label();
                let pack_ready = self.label();

                self.code.extend([
                    Instruction::Imm(SCRATCH, base26),
                    Instruction::Mov(TEMP2, TEMP3),
                    Instruction::Div(TEMP2, SCRATCH), // a_hi
                    Instruction::Mod(TEMP3, SCRATCH), // a_lo
                    Instruction::Mov(TEMP6, TEMP4),
                    Instruction::Div(TEMP6, SCRATCH), // b_hi
                    Instruction::Mod(TEMP4, SCRATCH), // b_lo
                    Instruction::Mov(TEMP7, TEMP3),
                    Instruction::Mul(TEMP7, TEMP4), // p_lo = a_lo * b_lo
                    Instruction::Mul(TEMP4, TEMP2), // a_hi * b_lo
                    Instruction::Mul(TEMP3, TEMP6), // a_lo * b_hi
                    Instruction::Add(TEMP4, TEMP3), // p_mid
                    Instruction::Mul(TEMP2, TEMP6), // p_hi = a_hi * b_hi
                    // Combine `(p_hi, p_mid, p_lo)` into `(TEMP6 = hi, TEMP7 = lo)` base 2^52.
                    Instruction::Mov(TEMP3, TEMP4),
                    Instruction::Mod(TEMP3, SCRATCH),
                    Instruction::Mul(TEMP3, SCRATCH),
                    Instruction::Add(TEMP7, TEMP3),
                    Instruction::Div(TEMP4, SCRATCH),
                    Instruction::Mov(TEMP6, TEMP2),
                    Instruction::Add(TEMP6, TEMP4),
                    Instruction::Imm(SCRATCH, 1u64 << 52),
                    Instruction::Mov(TEMP3, TEMP7),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP6, TEMP3),
                    Instruction::Mod(TEMP7, SCRATCH),
                    // Normalize `(TEMP6, TEMP7)` base 2^52 -> `(FMA_PHI, FMA_PLO)` base 2^55.
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(TEMP6, SCRATCH, prod_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Mov(FMA_PHI, TEMP6),
                    Instruction::Mov(FMA_PLO, TEMP7),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Jump(prod_ready),
                    Instruction::Label(prod_no_carry),
                    Instruction::Mov(FMA_PHI, TEMP6),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Mov(FMA_PLO, TEMP7),
                    Instruction::Imm(SCRATCH, 16),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(FMA_PHI, TEMP3),
                    Instruction::Mod(FMA_PLO, SCRATCH),
                    Instruction::Label(prod_ready),
                    // If `c == 0`, skip addend and round exact product directly.
                    Instruction::JumpZero(FMA_ABSC, f64_pack),
                ]);
                self.emit_unpack_normalized(FMA_ABSC, format, FMA_EC, FMA_ABSC);
                self.code.extend([
                    Instruction::Add(FMA_ABSC, FMA_ABSC), // C_hi in [2^53, 2^54 - 2]
                    Instruction::Imm(FMA_CLO, 0),
                    // Order so `A = (FMA_SP, FMA_EP, FMA_PHI, FMA_PLO) >= B = (FMA_SC, FMA_EC, FMA_ABSC, FMA_CLO)`.
                    Instruction::JumpLess(FMA_EP, FMA_EC, do_swap),
                    Instruction::JumpEqual(FMA_EP, FMA_EC, check_hi),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_hi),
                    Instruction::JumpLess(FMA_PHI, FMA_ABSC, do_swap),
                    Instruction::JumpEqual(FMA_PHI, FMA_ABSC, check_lo),
                    Instruction::Jump(ordered),
                    Instruction::Label(check_lo),
                    Instruction::JumpLess(FMA_PLO, FMA_CLO, do_swap),
                    Instruction::Jump(ordered),
                    Instruction::Label(do_swap),
                    Instruction::Mov(SCRATCH, FMA_SP),
                    Instruction::Mov(FMA_SP, FMA_SC),
                    Instruction::Mov(FMA_SC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_EP),
                    Instruction::Mov(FMA_EP, FMA_EC),
                    Instruction::Mov(FMA_EC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PHI),
                    Instruction::Mov(FMA_PHI, FMA_ABSC),
                    Instruction::Mov(FMA_ABSC, SCRATCH),
                    Instruction::Mov(SCRATCH, FMA_PLO),
                    Instruction::Mov(FMA_PLO, FMA_CLO),
                    Instruction::Mov(FMA_CLO, SCRATCH),
                    Instruction::Label(ordered),
                    // Align `B = (FMA_ABSC, FMA_CLO)` right by `diff = FMA_EP - FMA_EC` (`TEMP6`).
                    Instruction::Mov(TEMP6, FMA_EP),
                    Instruction::Sub(TEMP6, FMA_EC),
                    Instruction::JumpZero(TEMP6, aligned),
                    Instruction::Imm(SCRATCH, 108),
                    Instruction::JumpLess(SCRATCH, TEMP6, sticky_only),
                    Instruction::Imm(SCRATCH, 55),
                    Instruction::JumpLess(TEMP6, SCRATCH, shift_small),
                    // Medium shift (`55 <= diff <= 108`): `k = diff - 55`.
                    Instruction::Sub(TEMP6, SCRATCH),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 53);
                self.code.extend([
                    Instruction::Mov(SCRATCH, FMA_ABSC),
                    Instruction::Mod(SCRATCH, TEMP7),
                    Instruction::JumpZero(FMA_CLO, med_no_lo),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::Label(med_no_lo),
                    Instruction::Mov(FMA_CLO, FMA_ABSC),
                    Instruction::Div(FMA_CLO, TEMP7),
                    Instruction::Imm(FMA_ABSC, 0),
                    Instruction::Jump(apply_sticky),
                    // Small shift (`1 <= diff <= 54`).
                    Instruction::Label(shift_small),
                    Instruction::Imm(TEMP7, 1),
                ]);
                self.emit_pow2_scale(TEMP7, TEMP6, RIGHT_SCRATCH, 54);
                self.code.extend([
                    Instruction::Imm(TEMP4, base55),
                    Instruction::Div(TEMP4, TEMP7), // 2^(55 - diff)
                    Instruction::Mov(SCRATCH, FMA_CLO),
                    Instruction::Mod(SCRATCH, TEMP7), // rem_lo -> sticky
                    Instruction::Div(FMA_CLO, TEMP7),
                    Instruction::Mov(TEMP3, FMA_ABSC),
                    Instruction::Mod(TEMP3, TEMP7),
                    Instruction::Mul(TEMP3, TEMP4), // carry_hi * 2^(55 - diff)
                    Instruction::Add(FMA_CLO, TEMP3),
                    Instruction::Div(FMA_ABSC, TEMP7),
                    Instruction::Label(apply_sticky),
                    Instruction::JumpZero(SCRATCH, aligned),
                    Instruction::Mov(TEMP3, FMA_CLO),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::JumpZero(TEMP3, set_sticky),
                    Instruction::Jump(aligned),
                    Instruction::Label(set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(FMA_CLO, SCRATCH),
                    Instruction::Jump(aligned),
                    Instruction::Label(sticky_only),
                    Instruction::Imm(FMA_ABSC, 0),
                    Instruction::Imm(FMA_CLO, 1),
                    Instruction::Label(aligned),
                    // Combine `A = (FMA_PHI, FMA_PLO)` and `B = (FMA_ABSC, FMA_CLO)`.
                    Instruction::JumpEqual(FMA_SP, FMA_SC, do_add),
                    Instruction::Jump(do_sub),
                    // Same sign: 2-limb add + optional 1-bit right-shift carry with sticky.
                    Instruction::Label(do_add),
                    Instruction::Add(FMA_PLO, FMA_CLO),
                    Instruction::Add(FMA_PHI, FMA_ABSC),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::JumpLess(FMA_PLO, SCRATCH, add_no_lo_carry),
                    Instruction::Sub(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(add_no_lo_carry),
                    Instruction::Imm(SCRATCH, 1u64 << 54),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, f64_pack),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PLO, RIGHT_SCRATCH),
                    Instruction::Mov(TEMP4, FMA_PHI),
                    Instruction::Mod(TEMP4, RIGHT_SCRATCH),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Mul(TEMP4, SCRATCH), // hi_lsb * 2^54
                    Instruction::Add(FMA_PLO, TEMP4),
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Add(FMA_EP, AUXILIARY),
                    Instruction::JumpZero(TEMP3, f64_pack),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Mod(TEMP3, RIGHT_SCRATCH),
                    Instruction::JumpZero(TEMP3, add_set_sticky),
                    Instruction::Jump(f64_pack),
                    Instruction::Label(add_set_sticky),
                    Instruction::Add(FMA_PLO, AUXILIARY),
                    Instruction::Jump(f64_pack),
                    // Opposite sign: 2-limb sub + cancellation check + left-normalization.
                    Instruction::Label(do_sub),
                    Instruction::JumpLess(FMA_PLO, FMA_CLO, sub_borrow),
                    Instruction::Jump(sub_no_borrow),
                    Instruction::Label(sub_borrow),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::Add(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(sub_no_borrow),
                    Instruction::Sub(FMA_PLO, FMA_CLO),
                    Instruction::Sub(FMA_PHI, FMA_ABSC),
                    Instruction::JumpZero(FMA_PHI, sub_hi_zero),
                    Instruction::Jump(sub_norm_loop),
                    Instruction::Label(sub_hi_zero),
                    Instruction::JumpZero(FMA_PLO, return_cancel_zero),
                    // Fast 54-bit shift when top 55 bits cancelled completely.
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mov(FMA_PHI, FMA_PLO),
                    Instruction::Div(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Mod(FMA_PLO, RIGHT_SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 54),
                    Instruction::Mul(FMA_PLO, SCRATCH),
                    Instruction::Imm(SCRATCH, 54),
                    Instruction::Sub(FMA_EP, SCRATCH),
                    Instruction::Label(sub_norm_loop),
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::JumpLess(FMA_PHI, SCRATCH, sub_norm_step),
                    Instruction::Jump(f64_pack),
                    Instruction::Label(sub_norm_step),
                    Instruction::Add(FMA_PHI, FMA_PHI),
                    Instruction::Add(FMA_PLO, FMA_PLO),
                    Instruction::Imm(SCRATCH, base55),
                    Instruction::JumpLess(FMA_PLO, SCRATCH, sub_norm_no_carry),
                    Instruction::Sub(FMA_PLO, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Add(FMA_PHI, RIGHT_SCRATCH),
                    Instruction::Label(sub_norm_no_carry),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(FMA_EP, RIGHT_SCRATCH),
                    Instruction::Jump(sub_norm_loop),
                    // Compress `(FMA_PHI, FMA_PLO)` -> `TEMP2` in `[2^55, 2^56 - 1]` with sticky bit 0.
                    Instruction::Label(f64_pack),
                    Instruction::Mov(TEMP2, FMA_PHI),
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Mul(TEMP2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1u64 << 53),
                    Instruction::Mov(TEMP3, FMA_PLO),
                    Instruction::Div(TEMP3, SCRATCH),
                    Instruction::Add(TEMP2, TEMP3),
                    Instruction::Mov(TEMP6, FMA_PLO),
                    Instruction::Mod(TEMP6, SCRATCH),
                    Instruction::JumpZero(TEMP6, pack_ready),
                    Instruction::Mov(SCRATCH, TEMP2),
                    Instruction::Imm(RIGHT_SCRATCH, 2),
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH),
                    Instruction::JumpZero(SCRATCH, pack_set_sticky),
                    Instruction::Jump(pack_ready),
                    Instruction::Label(pack_set_sticky),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(TEMP2, SCRATCH),
                    Instruction::Label(pack_ready),
                    Instruction::Mov(TEMP1, FMA_SP),
                    Instruction::Mov(TEMP5, FMA_EP),
                ]);
            }
        }

        self.emit_pack_rounded_float(destination, format, rounding);
        self.code.extend([
            Instruction::Jump(done),
            // Special exits.
            Instruction::Label(a_inf),
            Instruction::JumpZero(TEMP4, return_nan),
            Instruction::Jump(prod_is_inf),
            Instruction::Label(b_inf),
            Instruction::JumpZero(TEMP2, return_nan),
            Instruction::Label(prod_is_inf),
            Instruction::JumpEqual(FMA_ABSC, SCRATCH, prod_and_c_inf),
            Instruction::Jump(return_prod_inf),
            Instruction::Label(prod_and_c_inf),
            Instruction::JumpEqual(FMA_SP, FMA_SC, return_prod_inf),
            Instruction::Jump(return_nan),
            Instruction::Label(return_prod_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(FMA_SP, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(return_c_inf),
            Instruction::Imm(destination, inf),
            Instruction::JumpZero(FMA_SC, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(prod_zero),
            Instruction::JumpZero(FMA_ABSC, both_zero),
            Instruction::Mov(destination, FMA_ABSC),
            Instruction::JumpZero(FMA_SC, done),
            Instruction::Imm(SCRATCH, sign_bit),
            Instruction::Add(destination, SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(both_zero),
            Instruction::Mov(TEMP1, FMA_SP),
            if rounding == AlphaRounding::TowardNegative {
                Instruction::Add(TEMP1, FMA_SC)
            } else {
                Instruction::Mul(TEMP1, FMA_SC)
            },
            Instruction::Imm(destination, 0),
            Instruction::JumpZero(TEMP1, done),
            Instruction::Imm(destination, sign_bit),
            Instruction::Jump(done),
            Instruction::Label(return_cancel_zero),
            Instruction::Imm(
                destination,
                if rounding == AlphaRounding::TowardNegative {
                    sign_bit
                } else {
                    0
                },
            ),
            Instruction::Jump(done),
            Instruction::Label(return_nan),
            Instruction::Imm(destination, qnan),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn nearest_ieee_float_arithmetic(
        &mut self,
        destination: ValueId,
        realization: NearestIeeeFloatArithmeticRealization,
        arguments: &[ValueId],
    ) -> Result<(), String> {
        if realization.x86_scalar_fma.is_some() {
            return Err("Alpha does not support x86 scalar FMA providers".into());
        }
        let format = realization.format;
        let expected_float = ClosedScalarType::IeeeFloat(format);
        let (min_normal, inf, sign_bit) = match format {
            IeeeFloatFormat::Binary32 => (0x0080_0000u64, 0x7f80_0000u64, 0x8000_0000u64),
            IeeeFloatFormat::Binary64 => (
                0x0010_0000_0000_0000u64,
                0x7ff0_0000_0000_0000u64,
                1u64 << 63,
            ),
        };
        match realization.operation {
            Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::DirectedBinary { .. } => {
                let (binary_op, rounding) = match realization.operation {
                    Op::Add => (IeeeFloatBinaryOperation::Add, AlphaRounding::NearestEven),
                    Op::Subtract => (
                        IeeeFloatBinaryOperation::Subtract,
                        AlphaRounding::NearestEven,
                    ),
                    Op::Multiply => (
                        IeeeFloatBinaryOperation::Multiply,
                        AlphaRounding::NearestEven,
                    ),
                    Op::Divide => (IeeeFloatBinaryOperation::Divide, AlphaRounding::NearestEven),
                    Op::DirectedBinary {
                        operation,
                        rounding,
                    } => (operation, AlphaRounding::from(rounding)),
                    Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float binary op requires 2 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float binary left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float binary right operand type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float binary result type mismatch",
                )?;
                match binary_op {
                    IeeeFloatBinaryOperation::Add => self.emit_add_sub(
                        FLOAT_OUT,
                        format,
                        Value(left),
                        Value(right),
                        false,
                        rounding,
                    ),
                    IeeeFloatBinaryOperation::Subtract => self.emit_add_sub(
                        FLOAT_OUT,
                        format,
                        Value(left),
                        Value(right),
                        true,
                        rounding,
                    ),
                    IeeeFloatBinaryOperation::Multiply => {
                        self.emit_multiply(FLOAT_OUT, format, Value(left), Value(right), rounding)
                    }
                    IeeeFloatBinaryOperation::Divide => {
                        self.emit_divide(FLOAT_OUT, format, Value(left), Value(right), rounding)
                    }
                }
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::SquareRoot | Op::DirectedSquareRoot { .. } => {
                let rounding = match realization.operation {
                    Op::SquareRoot => AlphaRounding::NearestEven,
                    Op::DirectedSquareRoot { rounding } => AlphaRounding::from(rounding),
                    Op::DirectedBinary { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float square root requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float square root argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float square root result type mismatch",
                )?;
                self.emit_square_root(FLOAT_OUT, format, Value(argument), rounding);
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::MultiplyThenAdd => {
                let [left, right, addend] = *arguments else {
                    return Err("Alpha IEEE float multiply-then-add requires 3 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float multiply-then-add left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float multiply-then-add right operand type mismatch",
                )?;
                self.check_scalar_type(
                    addend,
                    expected_float,
                    "Alpha IEEE float multiply-then-add addend type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float multiply-then-add result type mismatch",
                )?;
                self.emit_multiply(
                    FLOAT_TMP,
                    format,
                    Value(left),
                    Value(right),
                    AlphaRounding::NearestEven,
                );
                self.emit_add_sub(
                    FLOAT_OUT,
                    format,
                    FLOAT_TMP,
                    Value(addend),
                    false,
                    AlphaRounding::NearestEven,
                );
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::FusedMultiplyAdd | Op::DirectedFusedMultiplyAdd { .. } => {
                let rounding = match realization.operation {
                    Op::FusedMultiplyAdd => AlphaRounding::NearestEven,
                    Op::DirectedFusedMultiplyAdd { rounding } => AlphaRounding::from(rounding),
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::IsNan
                    | Op::IsInfinite
                    | Op::IsFinite
                    | Op::IsNormal
                    | Op::IsSubnormal
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                };
                let [left, right, addend] = *arguments else {
                    return Err("Alpha IEEE float FMA requires 3 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float FMA left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float FMA right operand type mismatch",
                )?;
                self.check_scalar_type(
                    addend,
                    expected_float,
                    "Alpha IEEE float FMA addend type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float FMA result type mismatch",
                )?;
                self.emit_fma(
                    FLOAT_OUT,
                    format,
                    Value(left),
                    Value(right),
                    Value(addend),
                    rounding,
                );
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float predicate requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float predicate argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    ClosedScalarType::Boolean,
                    "Alpha IEEE float predicate result must be Boolean",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let is_true = self.label();
                let is_false = self.label();
                let done = self.label();
                match realization.operation {
                    Op::IsNan => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(SCRATCH, TEMP2, is_true),
                        ]);
                    }
                    Op::IsInfinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpEqual(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsFinite => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsNormal => {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_false),
                            Instruction::Imm(SCRATCH, inf),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::IsSubnormal => {
                        self.code.extend([
                            Instruction::JumpZero(TEMP2, is_false),
                            Instruction::Imm(SCRATCH, min_normal),
                            Instruction::JumpLess(TEMP2, SCRATCH, is_true),
                        ]);
                    }
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                }
                self.code.extend([
                    Instruction::Label(is_false),
                    Instruction::Imm(FLOAT_OUT, 0),
                    Instruction::Jump(done),
                    Instruction::Label(is_true),
                    Instruction::Imm(FLOAT_OUT, 1),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Negate => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float negate requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float negate argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float negate result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(argument), format, TEMP1, TEMP2, None);
                let set_neg = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(FLOAT_OUT, TEMP2),
                    Instruction::JumpZero(TEMP1, set_neg),
                    Instruction::Jump(done),
                    Instruction::Label(set_neg),
                    Instruction::Imm(SCRATCH, sign_bit),
                    Instruction::Add(FLOAT_OUT, SCRATCH),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Minimum | Op::Maximum => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float min/max requires 2 arguments".into());
                };
                self.check_scalar_type(
                    left,
                    expected_float,
                    "Alpha IEEE float min/max left operand type mismatch",
                )?;
                self.check_scalar_type(
                    right,
                    expected_float,
                    "Alpha IEEE float min/max right operand type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float min/max result type mismatch",
                )?;
                self.emit_split_ieee_float(Value(left), format, TEMP1, TEMP2, Some(TEMP5));
                self.emit_split_ieee_float(Value(right), format, TEMP3, TEMP4, Some(TEMP6));
                let relation = if realization.operation == Op::Minimum {
                    Relation::Less
                } else {
                    Relation::Greater
                };
                self.emit_ieee_float_compare_split(
                    TEMP7, relation, format, TEMP1, TEMP2, TEMP3, TEMP4,
                );
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(FLOAT_OUT, TEMP6),
                    Instruction::JumpZero(TEMP7, done),
                    Instruction::Mov(FLOAT_OUT, TEMP5),
                    Instruction::Label(done),
                    Instruction::Mov(Value(destination), FLOAT_OUT),
                ]);
                Ok(())
            }
            Op::Compare(relation) => {
                let [left, right] = *arguments else {
                    return Err("Alpha IEEE float compare requires 2 arguments".into());
                };
                self.ieee_float_compare(destination, relation, format, left, right)
            }
            Op::Classify => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float classify requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float classify argument type mismatch",
                )?;
                self.check_integer_carrier_type(
                    destination,
                    IeeeFloatIntegerCarrier::U64,
                    "Alpha IEEE float classify scalar result must be u64",
                )?;
                self.emit_ieee_float_classify_word(format, argument, FLOAT_OUT);
                self.code
                    .push(Instruction::Mov(Value(destination), FLOAT_OUT));
                Ok(())
            }
            Op::ConvertFormat => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float convert requires 1 argument".into());
                };
                let source_format = match format {
                    IeeeFloatFormat::Binary32 => IeeeFloatFormat::Binary64,
                    IeeeFloatFormat::Binary64 => IeeeFloatFormat::Binary32,
                };
                self.check_scalar_type(
                    argument,
                    ClosedScalarType::IeeeFloat(source_format),
                    "Alpha IEEE float convert source type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float convert result type mismatch",
                )?;
                self.emit_convert_format(destination, format, argument);
                Ok(())
            }
            Op::FromInteger(source) => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float from-integer requires 1 argument".into());
                };
                self.check_integer_carrier_type(
                    argument,
                    source,
                    "Alpha IEEE float from-integer argument type mismatch",
                )?;
                self.check_scalar_type(
                    destination,
                    expected_float,
                    "Alpha IEEE float from-integer result type mismatch",
                )?;
                self.emit_from_integer(destination, format, source, argument);
                Ok(())
            }
            Op::TruncateToInteger { target, domain } => {
                let [argument] = *arguments else {
                    return Err("Alpha IEEE float truncate-to-integer requires 1 argument".into());
                };
                self.check_scalar_type(
                    argument,
                    expected_float,
                    "Alpha IEEE float truncate-to-integer argument type mismatch",
                )?;
                self.check_integer_carrier_type(
                    destination,
                    target,
                    "Alpha IEEE float truncate-to-integer result type mismatch",
                )?;
                self.emit_truncate_to_integer(destination, format, target, domain, argument);
                Ok(())
            }
        }
    }

    pub(super) fn emit_float_add_sub_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        subtract: bool,
    ) {
        self.emit_add_sub(
            destination,
            format,
            left,
            right,
            subtract,
            AlphaRounding::NearestEven,
        );
    }

    pub(super) fn emit_float_mul_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        self.emit_multiply(destination, format, left, right, AlphaRounding::NearestEven);
    }

    pub(super) fn emit_float_div_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        self.emit_divide(destination, format, left, right, AlphaRounding::NearestEven);
    }

    pub(super) fn emit_float_sqrt_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        argument: Register,
    ) {
        self.emit_square_root(destination, format, argument, AlphaRounding::NearestEven);
    }

    pub(super) fn emit_float_from_i32_reg(&mut self, destination: Register, argument: Register) {
        self.emit_from_integer_reg(
            destination,
            IeeeFloatFormat::Binary32,
            IeeeFloatIntegerCarrier::I32,
            argument,
        );
    }

    pub(super) fn emit_float_to_i32_saturating_reg(
        &mut self,
        destination: Register,
        argument: Register,
    ) {
        self.emit_truncate_to_integer_reg(
            destination,
            IeeeFloatFormat::Binary32,
            IeeeFloatIntegerCarrier::I32,
            IeeeFloatToIntegerDomain::Saturating,
            argument,
        );
    }

    pub(super) fn emit_float_fma_nearest(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        addend: Register,
    ) {
        self.emit_fma(
            destination,
            format,
            left,
            right,
            addend,
            AlphaRounding::NearestEven,
        );
    }

    pub(super) fn emit_float_compare_mask(
        &mut self,
        destination: Register,
        comparison: Relation,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
    ) {
        let mask = match format {
            IeeeFloatFormat::Binary32 => u64::from(u32::MAX),
            IeeeFloatFormat::Binary64 => u64::MAX,
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        self.emit_ieee_float_compare_split(
            FLOAT_OUT, comparison, format, TEMP1, TEMP2, TEMP3, TEMP4,
        );
        let is_false = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::JumpZero(FLOAT_OUT, is_false),
            Instruction::Imm(destination, mask),
            Instruction::Jump(done),
            Instruction::Label(is_false),
            Instruction::Imm(destination, 0),
            Instruction::Label(done),
        ]);
    }

    pub(super) fn emit_float_min_max_num(
        &mut self,
        destination: Register,
        format: IeeeFloatFormat,
        left: Register,
        right: Register,
        is_max: bool,
    ) {
        let inf = match format {
            IeeeFloatFormat::Binary32 => 0x7f80_0000u64,
            IeeeFloatFormat::Binary64 => 0x7ff0_0000_0000_0000u64,
        };
        self.emit_split_ieee_float(left, format, TEMP1, TEMP2, None);
        self.emit_split_ieee_float(right, format, TEMP3, TEMP4, None);
        let pick_left = self.label();
        let pick_right = self.label();
        let same_sign = self.label();
        let both_neg = self.label();
        let left_lt_right = self.label();
        let left_ge_right = self.label();
        let done = self.label();
        // If left is NaN (`inf < left_abs`), return right; if right is NaN, return left.
        self.code.extend([
            Instruction::Imm(SCRATCH, inf),
            Instruction::JumpLess(SCRATCH, TEMP2, pick_right),
            Instruction::JumpLess(SCRATCH, TEMP4, pick_left),
            Instruction::JumpEqual(TEMP1, TEMP3, same_sign),
            // Different signs: left < right iff left is negative (`TEMP1 != 0`).
            Instruction::JumpZero(TEMP1, left_ge_right),
            Instruction::Jump(left_lt_right),
            Instruction::Label(same_sign),
            Instruction::JumpZero(TEMP1, both_neg),
        ]);
        // Wait: TEMP1 != 0 means both negative, TEMP1 == 0 means both positive.
        // Swap label roles cleanly:
        let both_pos = both_neg;
        self.code.extend([
            // Both negative: left < right iff right_abs < left_abs.
            Instruction::JumpLess(TEMP4, TEMP2, left_lt_right),
            Instruction::Jump(left_ge_right),
            Instruction::Label(both_pos),
            // Both positive: left < right iff left_abs < right_abs.
            Instruction::JumpLess(TEMP2, TEMP4, left_lt_right),
            Instruction::Label(left_ge_right),
            Instruction::Jump(if is_max { pick_left } else { pick_right }),
            Instruction::Label(left_lt_right),
            Instruction::Jump(if is_max { pick_right } else { pick_left }),
            Instruction::Label(pick_left),
            Instruction::Mov(destination, left),
            Instruction::Jump(done),
            Instruction::Label(pick_right),
            Instruction::Mov(destination, right),
            Instruction::Label(done),
        ]);
    }
}
