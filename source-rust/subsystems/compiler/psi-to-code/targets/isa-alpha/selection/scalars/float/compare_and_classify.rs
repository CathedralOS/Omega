use calling_conventions::ConventionalSumLayout;
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatComparisonOperation as Relation, IeeeFloatFormat, IntegerSign,
    PlaceId, StructuralTypeId,
};
use target_vocabulary::IeeeFloatIntegerCarrier;

use super::super::{
    AUXILIARY, Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP3, TEMP4,
    TEMP5, Value, ValueId,
};
use super::FLOAT_OUT;

impl Selector<'_> {
    pub(in super::super) fn emit_split_ieee_float(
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
    pub(super) fn emit_round_nearest_even(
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

    pub(in super::super) fn emit_ieee_float_compare_split(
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

    pub(in super::super) fn ieee_float_compare(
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

    pub(super) fn emit_ieee_float_classify_word(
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

    pub(in super::super) fn ieee_float_classify(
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

    pub(in super::super) fn float_result_policy(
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

    pub(super) fn check_scalar_type(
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

    pub(super) fn check_integer_carrier_type(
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
}
