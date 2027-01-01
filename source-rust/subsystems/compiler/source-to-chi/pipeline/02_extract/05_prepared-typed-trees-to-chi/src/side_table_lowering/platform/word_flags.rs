// Track each independent carry chain. Only PUSHFQ needs a full arithmetic image.
use super::*;
/// Allocate only the chains consumed by an instruction in this graph.
/// The ordinary must-initialization analysis checks every incoming edge.
#[derive(Default, Clone, Copy)]
pub(super) struct Chains {
    zero: Option<usize>,
    carry: Option<usize>,
    overflow: Option<usize>,
    sign: Option<usize>,
    parity: Option<usize>,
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
            zero: bit(FlagEffects::ZERO, "asm#zero_bit"),
            carry: bit(FlagEffects::CARRY, "asm#carry"),
            overflow: bit(FlagEffects::OVERFLOW, "asm#overflow"),
            sign: bit(FlagEffects::SIGN, "asm#sign"),
            parity: bit(FlagEffects::PARITY, "asm#parity"),
        }
    }

    pub(super) fn live(self) -> bool {
        self.zero.is_some()
            || self.carry.is_some()
            || self.overflow.is_some()
            || self.sign.is_some()
            || self.parity.is_some()
    }

    pub(super) fn read(self, mask: u16, bits: u16, source: SourceOrigin) -> Expression {
        let slot = match mask {
            FlagEffects::ZERO => self.zero,
            FlagEffects::CARRY => self.carry,
            FlagEffects::OVERFLOW => self.overflow,
            FlagEffects::SIGN => self.sign,
            FlagEffects::PARITY => self.parity,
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

    pub(super) fn predicate(self, test: FlagTest, source: SourceOrigin) -> Expression {
        let full = word_type(64);
        let bit = |flag| self.read(flag, 64, source);
        let zero = || bit(FlagEffects::ZERO);
        let xor = |left, right| strict_bin(Strict::BitwiseXor, None, left, right, full, source);
        let or_zero = |left| strict_bin(Strict::BitwiseOr, None, left, zero(), full, source);
        let less = || xor(bit(FlagEffects::SIGN), bit(FlagEffects::OVERFLOW));
        match test {
            FlagTest::Zero => zero(),
            FlagTest::Carry => bit(FlagEffects::CARRY),
            FlagTest::Overflow => bit(FlagEffects::OVERFLOW),
            FlagTest::Sign => bit(FlagEffects::SIGN),
            FlagTest::Parity => bit(FlagEffects::PARITY),
            FlagTest::SignedLess => less(),
            FlagTest::SignedLessEqual => or_zero(less()),
            FlagTest::BelowOrEqual => or_zero(bit(FlagEffects::CARRY)),
            FlagTest::LowerOrSame => or_zero(xor(bit(FlagEffects::CARRY), u64_literal(1, source))),
        }
    }

    pub(super) fn restore(
        self,
        image: &Expression,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) {
        for (slot, shift) in [
            (self.zero, 6),
            (self.carry, 0),
            (self.overflow, 11),
            (self.sign, 7),
            (self.parity, 2),
        ] {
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

/// Conditional writes read both sources, even when the condition is
/// statically known. The mask selects bits without creating a control edge.
pub(super) fn select(
    lowerer: &BodyLowerer<'_, '_>,
    bank: &RegisterBank,
    contract: AsmInstructionContract,
    operands: &[ExpressionHandle],
    bit: Expression,
    when_set: bool,
    source: SourceOrigin,
) -> Checked<Statement> {
    let invalid = || {
        reject(
            lowerer.machine_id,
            source,
            "conditional write requires matching-width register views and a valid condition",
        )
    };
    let (destination, inputs) = match (contract.shape, operands) {
        (AsmInstructionShape::ConditionalMove { .. }, &[destination, value]) => {
            (destination, Some((value, destination)))
        }
        (AsmInstructionShape::ConditionalSelect { .. }, &[destination, left, right, _]) => {
            (destination, Some((left, right)))
        }
        (AsmInstructionShape::ConditionalSet { .. }, &[destination, _]) => (destination, None),
        _ => return Err(invalid()),
    };
    let destination = view_of(lowerer, destination)
        .filter(|view| view.target() == contract.target)
        .ok_or_else(invalid)?;
    let bits = destination.bits();
    let carrier = word_type(bits);
    let bit = cast_word(bit, carrier, source);
    let xor = |left, right| strict_bin(Strict::BitwiseXor, None, left, right, carrier, source);
    let value = if let Some((left, right)) = inputs {
        let read = |handle| {
            view_of(lowerer, handle)
                .filter(|view| view.bits() == bits && view.target() == contract.target)
                .map(|view| bank.read(view, source))
                .ok_or_else(invalid)
        };
        let (on_set, on_clear) = if when_set {
            (read(left)?, read(right)?)
        } else {
            (read(right)?, read(left)?)
        };
        let mask = strict_bin(
            Strict::Subtract,
            Some(Policy::Wrapping),
            unsigned_literal(bits, 0, source),
            bit,
            carrier,
            source,
        );
        let delta = strict_bin(
            Strict::BitwiseAnd,
            None,
            xor(on_set, on_clear.clone()),
            mask,
            carrier,
            source,
        );
        xor(on_clear, delta)
    } else if when_set {
        bit
    } else {
        xor(bit, unsigned_literal(bits, 1, source))
    };
    Ok(bank.write(destination, value, source))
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
        WordOperation::BitwiseAnd | WordOperation::BitwiseOr | WordOperation::BitwiseXor => {
            return unsigned_literal(bits, 0, source);
        }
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

/// Only evaluate a bit if a later instruction consumes it. A clobbered
/// bit becomes uninitialized, so the normal join check rejects stale reads.
pub(super) struct WordResult<'a> {
    pub(super) bits: u16,
    pub(super) result: &'a Expression,
    pub(super) source: SourceOrigin,
}

impl WordResult<'_> {
    pub(super) fn publish_product(&self, flags: &ObservedFlags<'_>, out: &mut Vec<Statement>) {
        let defined = FlagEffects::CARRY | FlagEffects::OVERFLOW;
        let overflow = strict_bin(
            Strict::BitwiseXor,
            None,
            self.result_bit(FlagEffects::ZERO),
            u64_literal(1, self.source),
            word_type(64),
            self.source,
        );
        self.publish(
            flags,
            FlagEffects {
                reads: 0,
                defines: defined,
                undefined: FlagEffects::STATUS & !defined,
            },
            |_| overflow.clone(),
            out,
        );
    }

    pub(super) fn invalidate_status(flags: &ObservedFlags<'_>, out: &mut Vec<Statement>) {
        for slot in [
            flags.chains.zero,
            flags.chains.carry,
            flags.chains.overflow,
            flags.chains.sign,
            flags.chains.parity,
            flags.zero,
        ]
        .into_iter()
        .flatten()
        {
            out.push(Statement::AssemblyRegister { slot });
        }
    }

    pub(super) fn publish_count(
        &self,
        flags: &ObservedFlags<'_>,
        operation: WordTransform,
        original: &Expression,
        out: &mut Vec<Statement>,
    ) {
        let population = operation == WordTransform::CountOnes;
        let defines = if population {
            FlagEffects::STATUS
        } else {
            FlagEffects::ZERO | FlagEffects::CARRY
        };
        let effects = FlagEffects {
            reads: 0,
            defines,
            undefined: FlagEffects::STATUS & !defines,
        };
        self.publish(
            flags,
            effects,
            |flag| {
                if population {
                    u64_literal(0, self.source)
                } else if flag == FlagEffects::CARRY {
                    WordResult {
                        result: original,
                        bits: self.bits,
                        source: self.source,
                    }
                    .result_bit(FlagEffects::ZERO)
                } else {
                    self.result_bit(flag)
                }
            },
            out,
        )
    }

    // A zero count has already bypassed publication. Rotates only replace
    // CF and OF. For counts above one the old OF cannot be reused.
    pub(super) fn publish_shift(
        &self,
        flags: &ObservedFlags<'_>,
        operation: WordTransform,
        original: &Expression,
        distance: u64,
        out: &mut Vec<Statement>,
    ) {
        use WordTransform::*;
        let rotate = matches!(operation, RotateLeft | RotateRight);
        let left = matches!(operation, RotateLeft | ShiftLeft);
        let width = u64::from(self.bits);
        let carrier = word_type(self.bits);
        let literal = |value| unsigned_literal(self.bits, value, self.source);
        let binary =
            |operator, left, right| strict_bin(operator, None, left, right, carrier, self.source);
        let bit = |value: &Expression, offset| {
            let shifted = binary(Strict::ShiftRight, value.clone(), literal(offset));
            binary(Strict::BitwiseAnd, shifted, literal(1))
        };
        let carry = || bit(original, if left { width - distance } else { distance - 1 });
        let mut effects = FlagEffects {
            reads: 0,
            defines: FlagEffects::CARRY,
            undefined: 0,
        };
        if !rotate {
            effects.defines |= FlagEffects::SIGN | FlagEffects::ZERO | FlagEffects::PARITY;
            effects.undefined |= 1 << 4;
        }
        if distance == 1 {
            effects.defines |= FlagEffects::OVERFLOW;
        } else {
            effects.undefined |= FlagEffects::OVERFLOW;
        }
        self.publish(
            flags,
            effects,
            |flag| {
                if !matches!(flag, FlagEffects::CARRY | FlagEffects::OVERFLOW) {
                    return self.result_bit(flag);
                }
                let value = if flag == FlagEffects::CARRY {
                    carry()
                } else {
                    match operation {
                        RotateLeft | ShiftLeft => {
                            binary(Strict::BitwiseXor, bit(self.result, width - 1), carry())
                        }
                        RotateRight => binary(
                            Strict::BitwiseXor,
                            bit(self.result, width - 1),
                            bit(self.result, width - 2),
                        ),
                        ShiftRight => bit(original, width - 1),
                        SignedShiftRight => literal(0),
                        Invert | CountOnes | TrailingZeros | LeadingZeros | ReverseBits
                        | SwapBytes | SignedDivide | UnsignedDivide | Multiply => {
                            unreachable!("checked shift form")
                        }
                    }
                };
                cast_word(value, word_type(64), self.source)
            },
            out,
        )
    }

    fn parity(&self) -> Expression {
        let result = self.result;
        let source = self.source;
        let carrier = word_type(self.bits);
        let literal = |value, source| unsigned_literal(self.bits, value, source);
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
        strict_bin(
            Strict::BitwiseAnd,
            None,
            parity_shifted,
            literal(1, source),
            carrier,
            source,
        )
    }

    fn result_bit(&self, flag: u16) -> Expression {
        let Self {
            bits,
            result,
            source,
        } = *self;
        let word = if flag == FlagEffects::ZERO {
            // A numeric status bit is needed by masks and compound conditions.
            // Keep the direct Boolean comparison for ordinary zero branches.
            let carrier = word_type(bits);
            let literal = |value| unsigned_literal(bits, value, source);
            let negated = strict_bin(
                Strict::Subtract,
                Some(Policy::Wrapping),
                literal(0),
                result.clone(),
                carrier,
                source,
            );
            let either = strict_bin(
                Strict::BitwiseOr,
                None,
                result.clone(),
                negated,
                carrier,
                source,
            );
            let nonzero = strict_bin(
                Strict::ShiftRight,
                None,
                either,
                literal(u64::from(bits - 1)),
                carrier,
                source,
            );
            strict_bin(
                Strict::BitwiseXor,
                None,
                nonzero,
                literal(1),
                carrier,
                source,
            )
        } else if flag == FlagEffects::SIGN {
            strict_bin(
                Strict::ShiftRight,
                None,
                result.clone(),
                unsigned_literal(bits, u64::from(bits - 1), source),
                word_type(bits),
                source,
            )
        } else {
            self.parity()
        };
        cast_word(word, word_type(64), source)
    }

    pub(super) fn publish(
        &self,
        flags: &ObservedFlags<'_>,
        effects: FlagEffects,
        nonzero_flag: impl Fn(u16) -> Expression,
        out: &mut Vec<Statement>,
    ) {
        let source = self.source;
        for (flag, slot) in [
            (FlagEffects::ZERO, flags.chains.zero),
            (FlagEffects::CARRY, flags.chains.carry),
            (FlagEffects::OVERFLOW, flags.chains.overflow),
            (FlagEffects::SIGN, flags.chains.sign),
            (FlagEffects::PARITY, flags.chains.parity),
        ] {
            let Some(slot) = slot else { continue };
            if effects.undefined & flag != 0 {
                out.push(Statement::AssemblyRegister { slot });
            } else if effects.defines & flag != 0 {
                out.push(Statement::Bind {
                    slot,
                    value: if flag == FlagEffects::ZERO {
                        self.result_bit(flag)
                    } else {
                        nonzero_flag(flag)
                    },
                });
            }
        }
        if let Some(slot) = flags.zero
            && effects.undefined & FlagEffects::ZERO != 0
        {
            out.push(Statement::AssemblyRegister { slot });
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
    }
}

impl ArithmeticResult {
    fn chain_bit(&self, flag: u16) -> Expression {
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
        let status = WordResult {
            bits: self.bits,
            result: &self.result,
            source,
        };
        status.publish(
            flags,
            effects,
            |flag| {
                if matches!(flag, FlagEffects::CARRY | FlagEffects::OVERFLOW) {
                    self.chain_bit(flag)
                } else {
                    status.result_bit(flag)
                }
            },
            out,
        );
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
        WordOperation::BitwiseAnd | WordOperation::BitwiseOr | WordOperation::BitwiseXor => {
            return unsigned_literal(bits, 0, source);
        }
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

    let cf = arithmetic.chain_bit(FlagEffects::CARRY);
    let of = strict_bin(
        Strict::ShiftLeft,
        None,
        arithmetic.chain_bit(FlagEffects::OVERFLOW),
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
    let zf = strict_bin(
        Strict::ShiftLeft,
        None,
        WordResult {
            bits: arithmetic.bits,
            result: &arithmetic.result,
            source: arithmetic.source,
        }
        .result_bit(FlagEffects::ZERO),
        u64_literal(6, source),
        u64_ty,
        source,
    );

    let parity = WordResult {
        bits: arithmetic.bits,
        result: &arithmetic.result,
        source: arithmetic.source,
    }
    .parity();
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
