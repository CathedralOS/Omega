// Track each independent carry chain. Only PUSHFQ needs a full arithmetic image.
use super::*;
/// Allocate only the chains consumed by an instruction in this graph.
/// The ordinary must-initialization analysis checks every incoming edge.
#[derive(Default, Clone, Copy)]
pub(super) struct Chains {
    carry: Option<usize>,
    overflow: Option<usize>,
}

impl Chains {
    pub(super) fn allocate(
        lowerer: &mut BodyLowerer<'_, '_>,
        demand: u16,
        scratch: &mut Vec<usize>,
        out: &mut Vec<Statement>,
    ) -> Self {
        let mut bit = |mask, name: &'static str| {
            if demand & mask == 0 {
                return None;
            }
            let slot = lowerer.scope.push_local(word_type(64), None, name);
            scratch.push(slot);
            out.push(Statement::AssemblyRegister { slot });
            Some(slot)
        };
        Self {
            carry: bit(FlagEffects::CARRY, "asm#carry"),
            overflow: bit(FlagEffects::OVERFLOW, "asm#overflow"),
        }
    }

    pub(super) fn live(self) -> bool {
        self.carry.is_some() || self.overflow.is_some()
    }

    pub(super) fn read(self, mask: u16, bits: u16, source: SourceOrigin) -> Expression {
        let slot = match mask {
            FlagEffects::CARRY => self.carry,
            FlagEffects::OVERFLOW => self.overflow,
            _ => None,
        }
        .expect("allocated incoming arithmetic bit");
        let full = word_type(64);
        let bit = strict_bin(
            Strict::BitwiseAnd,
            None,
            slot_expr(slot, full, source),
            u64_literal(1, source),
            full,
            source,
        );
        cast_word(bit, word_type(bits), source)
    }

    pub(super) fn restore(
        self,
        image: &Expression,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) {
        for (slot, shift) in [(self.carry, 0), (self.overflow, 11)] {
            if let Some(slot) = slot {
                let full = word_type(64);
                let shifted = strict_bin(
                    Strict::ShiftRight,
                    None,
                    image.clone(),
                    u64_literal(shift, source),
                    full,
                    source,
                );
                let value = strict_bin(
                    Strict::BitwiseAnd,
                    None,
                    shifted,
                    u64_literal(1, source),
                    full,
                    source,
                );
                out.push(Statement::Bind { slot, value });
            }
        }
    }
}

fn overflow_bit(
    operation: WordOperation,
    left: &Expression,
    right: &Expression,
    result: &Expression,
    bits: u16,
    source: SourceOrigin,
) -> Expression {
    let carrier = word_type(bits);
    let binary = |operation, left, right| strict_bin(operation, None, left, right, carrier, source);
    let changed = binary(Strict::BitwiseXor, left.clone(), result.clone());
    let second = match operation {
        WordOperation::Add | WordOperation::AddWithCarry(_) => {
            binary(Strict::BitwiseXor, right.clone(), result.clone())
        }
        WordOperation::Subtract => binary(Strict::BitwiseXor, left.clone(), right.clone()),
        WordOperation::BitwiseAnd => return unsigned_literal(bits, 0, source),
    };
    let overflow = binary(Strict::BitwiseAnd, changed, second);
    binary(
        Strict::ShiftRight,
        overflow,
        unsigned_literal(bits, u64::from(bits - 1), source),
    )
}

pub(super) struct ArithmeticResult {
    pub(super) operation: WordOperation,
    pub(super) target: AsmTargetApplicability,
    pub(super) bits: u16,
    pub(super) left: Expression,
    pub(super) right: Expression,
    pub(super) result: Expression,
    pub(super) source: SourceOrigin,
}

impl ArithmeticResult {
    fn status_bit(&self, flag: u16) -> Expression {
        let Self {
            operation,
            target,
            bits,
            left,
            right,
            result,
            source,
        } = self;
        let word = if flag == FlagEffects::OVERFLOW
            && !matches!(operation, WordOperation::AddWithCarry(CarryChain::Overflow))
        {
            overflow_bit(*operation, left, right, result, *bits, *source)
        } else {
            let carry = carry_bit(*operation, left, right, result, *bits, *source);
            if *target == AsmTargetApplicability::Aarch64 && *operation == WordOperation::Subtract {
                strict_bin(
                    Strict::BitwiseXor,
                    None,
                    carry,
                    unsigned_literal(*bits, 1, *source),
                    word_type(*bits),
                    *source,
                )
            } else {
                carry
            }
        };
        cast_word(word, word_type(64), *source)
    }

    pub(super) fn publish(&self, flags: &ObservedFlags<'_>, out: &mut Vec<Statement>) {
        let source = self.source;
        let effects = self.operation.flags(self.target);
        let full = word_type(64);
        for (flag, slot) in [
            (FlagEffects::CARRY, flags.chains.carry),
            (FlagEffects::OVERFLOW, flags.chains.overflow),
        ] {
            if let Some(slot) = slot
                && effects.defines & flag != 0
            {
                out.push(Statement::Bind {
                    slot,
                    value: self.status_bit(flag),
                });
            }
        }
        if let Some(slot) = flags.zero
            && effects.defines & FlagEffects::ZERO != 0
        {
            let bool_type = ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ));
            let value = strict_bin(
                Strict::Equal,
                None,
                self.result.clone(),
                unsigned_literal(self.bits, 0, source),
                bool_type,
                source,
            );
            out.push(Statement::Bind { slot, value });
        }
        if let Some(image) = flags.snapshot {
            if effects.defines.count_ones() == 1 {
                // ADCX and ADOX leave every other status bit untouched.
                let mask = u64::from(effects.defines);
                let keep = strict_bin(
                    Strict::BitwiseAnd,
                    None,
                    slot_expr(image.flags, full, source),
                    u64_literal(!mask, source),
                    full,
                    source,
                );
                let shifted = strict_bin(
                    Strict::ShiftLeft,
                    None,
                    flags.chains.read(effects.defines, 64, source),
                    u64_literal(u64::from(mask.trailing_zeros()), source),
                    full,
                    source,
                );
                out.push(Statement::Bind {
                    slot: image.flags,
                    value: strict_bin(Strict::BitwiseOr, None, keep, shifted, full, source),
                });
                out.push(Statement::Bind {
                    slot: image.flags_mask,
                    value: strict_bin(
                        Strict::BitwiseOr,
                        None,
                        slot_expr(image.flags_mask, full, source),
                        u64_literal(mask, source),
                        full,
                        source,
                    ),
                });
            } else {
                emit_arithmetic_flags(image, self, out);
            }
        }
    }
}
// Carry out of the top bit is the majority of left, right and the
// complemented sum. Subtraction uses the majority of !left, right and
// the difference for borrow. Neither calculation needs a wider carrier.
fn carry_bit(
    operation: WordOperation,
    left: &Expression,
    right: &Expression,
    result: &Expression,
    bits: u16,
    source: SourceOrigin,
) -> Expression {
    let carrier = word_type(bits);
    let binary = |operation, left, right| strict_bin(operation, None, left, right, carrier, source);
    let invert = |operand| {
        binary(
            Strict::BitwiseXor,
            operand,
            unsigned_literal(bits, u64::MAX >> (64 - bits), source),
        )
    };
    let (first, third) = match operation {
        WordOperation::Add | WordOperation::AddWithCarry(_) => {
            (left.clone(), invert(result.clone()))
        }
        WordOperation::Subtract => (invert(left.clone()), result.clone()),
        WordOperation::BitwiseAnd => return unsigned_literal(bits, 0, source),
    };
    let generate = binary(Strict::BitwiseAnd, first.clone(), right.clone());
    let propagate = binary(Strict::BitwiseOr, first, right.clone());
    let carry = binary(
        Strict::BitwiseOr,
        generate,
        binary(Strict::BitwiseAnd, propagate, third),
    );
    binary(
        Strict::ShiftRight,
        carry,
        unsigned_literal(bits, u64::from(bits - 1), source),
    )
}

fn emit_arithmetic_flags(fs: &FlagSlots, arithmetic: &ArithmeticResult, out: &mut Vec<Statement>) {
    let source = arithmetic.source;
    let bits = arithmetic.bits;
    let left = &arithmetic.left;
    let right = &arithmetic.right;
    let result = &arithmetic.result;
    let carrier = word_type(bits);
    let u64_ty = word_type(64);
    let sign = 1_u64 << (bits - 1);
    let sign_index = u64::from(bits - 1);
    let literal = |value, source| unsigned_literal(bits, value, source);
    let widen = |value| cast_word(value, u64_ty, source);
    let masked_shift = |operand: Expression, mask: u64, shift: u64| {
        let masked = strict_bin(
            Strict::BitwiseAnd,
            None,
            operand,
            literal(mask, source),
            carrier,
            source,
        );
        strict_bin(
            Strict::ShiftRight,
            None,
            masked,
            literal(shift, source),
            carrier,
            source,
        )
    };

    let cf = arithmetic.status_bit(FlagEffects::CARRY);
    let of = strict_bin(
        Strict::ShiftLeft,
        None,
        arithmetic.status_bit(FlagEffects::OVERFLOW),
        u64_literal(11, source),
        u64_ty,
        source,
    );
    let ops = strict_bin(
        Strict::BitwiseXor,
        None,
        left.clone(),
        right.clone(),
        carrier,
        source,
    );
    let af_raw = strict_bin(
        Strict::BitwiseXor,
        None,
        ops,
        result.clone(),
        carrier,
        source,
    );
    let af = masked_shift(af_raw, 16, 0);
    let sf = masked_shift(result.clone(), sign, sign_index - 7);
    let negated = strict_bin(
        Strict::Subtract,
        Some(Policy::Wrapping),
        literal(0, source),
        result.clone(),
        carrier,
        source,
    );
    let nonzero = strict_bin(
        Strict::BitwiseOr,
        None,
        result.clone(),
        negated,
        carrier,
        source,
    );
    let inverted = strict_bin(
        Strict::BitwiseXor,
        None,
        nonzero,
        literal(sign, source),
        carrier,
        source,
    );
    let zf = masked_shift(inverted, sign, sign_index - 6);

    let upper = strict_bin(
        Strict::ShiftRight,
        None,
        result.clone(),
        literal(4, source),
        carrier,
        source,
    );
    let folded = strict_bin(
        Strict::BitwiseXor,
        None,
        result.clone(),
        upper,
        carrier,
        source,
    );
    let nibble = strict_bin(
        Strict::BitwiseAnd,
        None,
        folded,
        literal(15, source),
        carrier,
        source,
    );
    let parity_shifted = strict_bin(
        Strict::ShiftRight,
        None,
        literal(0x9669, source),
        nibble,
        carrier,
        source,
    );
    let parity = strict_bin(
        Strict::BitwiseAnd,
        None,
        parity_shifted,
        literal(1, source),
        carrier,
        source,
    );
    let pf = strict_bin(
        Strict::ShiftLeft,
        None,
        parity,
        literal(2, source),
        carrier,
        source,
    );

    let mut value = cf;
    for bits in [pf, af, zf, sf, of] {
        value = strict_bin(Strict::BitwiseOr, None, value, widen(bits), u64_ty, source);
    }
    out.push(Statement::Bind {
        slot: fs.flags,
        value,
    });
    // `0x8d5` is the x86_64 RFLAGS arithmetic status mask:
    // CF (bit 0) | PF (bit 2) | AF (bit 4) | ZF (bit 6) | SF (bit 7) | OF (bit 11).
    out.push(Statement::Bind {
        slot: fs.flags_mask,
        value: u64_literal(0x8d5, source),
    });
}
