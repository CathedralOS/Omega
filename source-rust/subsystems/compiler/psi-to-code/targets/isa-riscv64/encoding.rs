// Encodes bound RV64GC instructions into 32-bit little-endian words, appends
// 8-byte-aligned read-only data, and resolves all PC-relative relocations
// without needing a dynamic linker.

use super::{
    A7, Access, Alu, Bound, Condition, FloatBinaryOp, FloatCompareOp, FloatConvertOp, FloatMoveOp,
    FloatPrecision, Label, Operation, RA, RoundingMode, VectorBinaryOp, VectorElementWidth,
    VectorTailPolicy, ZERO,
};

fn fields(opcode: u32, function: u32, destination: u8, left: u8, right: u8) -> u32 {
    opcode
        | (u32::from(destination) << 7)
        | (function << 12)
        | (u32::from(left) << 15)
        | (u32::from(right) << 20)
}

fn immediate(base: u32, value: i64) -> u32 {
    debug_assert!((-2048..=2047).contains(&value));
    base | ((value as u32) << 20)
}

fn store_word(opcode: u32, function: u32, base: u8, value: u8, offset: i64) -> u32 {
    debug_assert!((-2048..=2047).contains(&offset));
    let bits = offset as u32;
    fields(opcode, function, ZERO, base, value) | ((bits & 31) << 7) | ((bits & 0xfe0) << 20)
}

fn binary(operator: Alu, destination: u8, left: u8, right: u8) -> u32 {
    let (high, low) = match operator {
        Alu::Add => (0, 0),
        Alu::Sub => (32, 0),
        Alu::Mul => (1, 0),
        Alu::Mulh => (1, 1),
        Alu::Mulhu => (1, 3),
        Alu::Div => (1, 4),
        Alu::Divu => (1, 5),
        Alu::Rem => (1, 6),
        Alu::Remu => (1, 7),
        Alu::And => (0, 7),
        Alu::Or => (0, 6),
        Alu::Xor => (0, 4),
        Alu::Sll => (0, 1),
        Alu::Srl => (0, 5),
        Alu::Sra => (32, 5),
    };
    fields(0x33, low, destination, left, right) | (high << 25)
}

fn float_binary(
    precision: FloatPrecision,
    operator: FloatBinaryOp,
    rounding: RoundingMode,
    destination: u8,
    left: u8,
    right: u8,
) -> u32 {
    let fmt = precision.fmt_bits();
    let rm = rounding as u32;
    let (funct7_base, funct3) = match operator {
        FloatBinaryOp::Add => (0x00, rm),
        FloatBinaryOp::Sub => (0x04, rm),
        FloatBinaryOp::Mul => (0x08, rm),
        FloatBinaryOp::Div => (0x0c, rm),
        FloatBinaryOp::SignInject => (0x10, 0),
        FloatBinaryOp::SignInjectNegate => (0x10, 1),
        FloatBinaryOp::SignInjectXor => (0x10, 2),
        FloatBinaryOp::Min => (0x14, 0),
        FloatBinaryOp::Max => (0x14, 1),
    };
    fields(0x53, funct3, destination, left, right) | ((funct7_base | fmt) << 25)
}

fn float_sqrt(
    precision: FloatPrecision,
    rounding: RoundingMode,
    destination: u8,
    source: u8,
) -> u32 {
    let funct7 = 0x2c | precision.fmt_bits();
    fields(0x53, rounding as u32, destination, source, 0) | (funct7 << 25)
}

fn float_fma(
    precision: FloatPrecision,
    rounding: RoundingMode,
    destination: u8,
    left: u8,
    right: u8,
    addend: u8,
) -> u32 {
    fields(0x43, rounding as u32, destination, left, right)
        | (precision.fmt_bits() << 25)
        | (u32::from(addend) << 27)
}

fn float_compare(
    precision: FloatPrecision,
    operator: FloatCompareOp,
    destination: u8,
    left: u8,
    right: u8,
) -> u32 {
    let funct7 = 0x50 | precision.fmt_bits();
    let funct3 = match operator {
        FloatCompareOp::LessOrEqual => 0,
        FloatCompareOp::Less => 1,
        FloatCompareOp::Equal => 2,
    };
    fields(0x53, funct3, destination, left, right) | (funct7 << 25)
}

fn float_classify(precision: FloatPrecision, destination: u8, source: u8) -> u32 {
    let funct7 = 0x70 | precision.fmt_bits();
    fields(0x53, 1, destination, source, 0) | (funct7 << 25)
}

fn float_convert(
    operator: FloatConvertOp,
    rounding: RoundingMode,
    destination: u8,
    source: u8,
) -> u32 {
    let (funct7, rs2) = match operator {
        FloatConvertOp::SingleFromDouble => (0x20, 1),
        FloatConvertOp::DoubleFromSingle => (0x21, 0),
        FloatConvertOp::WordFromSingle => (0x60, 0),
        FloatConvertOp::UnsignedWordFromSingle => (0x60, 1),
        FloatConvertOp::LongFromSingle => (0x60, 2),
        FloatConvertOp::UnsignedLongFromSingle => (0x60, 3),
        FloatConvertOp::WordFromDouble => (0x61, 0),
        FloatConvertOp::UnsignedWordFromDouble => (0x61, 1),
        FloatConvertOp::LongFromDouble => (0x61, 2),
        FloatConvertOp::UnsignedLongFromDouble => (0x61, 3),
        FloatConvertOp::SingleFromWord => (0x68, 0),
        FloatConvertOp::SingleFromUnsignedWord => (0x68, 1),
        FloatConvertOp::SingleFromLong => (0x68, 2),
        FloatConvertOp::SingleFromUnsignedLong => (0x68, 3),
        FloatConvertOp::DoubleFromWord => (0x69, 0),
        FloatConvertOp::DoubleFromUnsignedWord => (0x69, 1),
        FloatConvertOp::DoubleFromLong => (0x69, 2),
        FloatConvertOp::DoubleFromUnsignedLong => (0x69, 3),
    };
    fields(0x53, rounding as u32, destination, source, rs2) | (funct7 << 25)
}

fn float_move(operator: FloatMoveOp, destination: u8, source: u8) -> u32 {
    let funct7 = match operator {
        FloatMoveOp::IntFromSingle => 0x70,
        FloatMoveOp::SingleFromInt => 0x78,
        FloatMoveOp::IntFromDouble => 0x71,
        FloatMoveOp::DoubleFromInt => 0x79,
    };
    fields(0x53, 0, destination, source, 0) | (funct7 << 25)
}

fn vector_op(funct6: u32, funct3: u32, destination: u8, vs2: u8, vs1: u8) -> u32 {
    fields(0x57, funct3, destination, vs1, vs2) | (1 << 25) | (funct6 << 26)
}

fn vector_set_length(
    width: VectorElementWidth,
    tail: VectorTailPolicy,
    destination: u8,
    avl: u8,
) -> u32 {
    let vta = match tail {
        VectorTailPolicy::Undisturbed => 0u32,
        VectorTailPolicy::Agnostic => 1u32,
    };
    // LMUL=1 (0b000), vma=1 (mask agnostic) at bit 7, vta at bit 6, vsew at bits 5:3.
    let vtypei = (1u32 << 7) | (vta << 6) | (width.vsew_bits() << 3);
    fields(0x57, 7, destination, avl, 0) | (vtypei << 20)
}

fn vector_load(width: VectorElementWidth, destination: u8, base: u8) -> u32 {
    // Unit-stride unmasked load: nf=0, mew=0, mop=00, vm=1, lumop=00000.
    fields(0x07, width.load_store_width(), destination, base, 0) | (1 << 25)
}

fn vector_store(width: VectorElementWidth, base: u8, value: u8) -> u32 {
    // Unit-stride unmasked store: nf=0, mew=0, mop=00, vm=1, sumop=00000.
    fields(0x27, width.load_store_width(), value, base, 0) | (1 << 25)
}

fn vector_binary(operator: VectorBinaryOp, destination: u8, left: u8, right: u8) -> u32 {
    match operator {
        VectorBinaryOp::Add => vector_op(0x00, 0, destination, left, right),
        VectorBinaryOp::Sub => vector_op(0x02, 0, destination, left, right),
        VectorBinaryOp::And => vector_op(0x09, 0, destination, left, right),
        VectorBinaryOp::Or => vector_op(0x0a, 0, destination, left, right),
        VectorBinaryOp::Xor => vector_op(0x0b, 0, destination, left, right),
        VectorBinaryOp::Mul => vector_op(0x25, 2, destination, left, right),
        // `vmacc.vv vd, vs1, vs2` encodes vs1 in [19:15] and vs2 in [24:20].
        VectorBinaryOp::MultiplyAccumulate => vector_op(0x2d, 2, destination, right, left),
        VectorBinaryOp::ReduceSum => vector_op(0x00, 2, destination, left, right),
        VectorBinaryOp::FloatAdd => vector_op(0x00, 1, destination, left, right),
        VectorBinaryOp::FloatSub => vector_op(0x02, 1, destination, left, right),
        VectorBinaryOp::FloatMul => vector_op(0x24, 1, destination, left, right),
    }
}

fn invert_condition(condition: Condition) -> Condition {
    match condition {
        Condition::Equal => Condition::NotEqual,
        Condition::NotEqual => Condition::Equal,
        Condition::Less => Condition::GreaterEqual,
        Condition::GreaterEqual => Condition::Less,
        Condition::LessUnsigned => Condition::GreaterEqualUnsigned,
        Condition::GreaterEqualUnsigned => Condition::LessUnsigned,
    }
}

fn branch(condition: Condition, left: u8, right: u8, offset: i64) -> Result<u32, String> {
    if !(-4096..4096).contains(&offset) || offset & 1 != 0 {
        return Err(format!("RISC-V branch displacement out of range: {offset}"));
    }
    let function = match condition {
        Condition::Equal => 0,
        Condition::NotEqual => 1,
        Condition::Less => 4,
        Condition::GreaterEqual => 5,
        Condition::LessUnsigned => 6,
        Condition::GreaterEqualUnsigned => 7,
    };
    let bits = offset as u32;
    Ok(fields(0x63, function, ZERO, left, right)
        | ((bits & 0x1000) << 19)
        | ((bits & 0x7e0) << 20)
        | ((bits & 0x1e) << 7)
        | ((bits & 0x800) >> 4))
}

fn jal(destination: u8, offset: i64) -> Result<u32, String> {
    if !(-1_048_576..1_048_576).contains(&offset) || offset & 1 != 0 {
        return Err(format!("RISC-V jump displacement out of range: {offset}"));
    }
    let bits = offset as u32;
    Ok(fields(0x6f, 0, destination, 0, 0)
        | ((bits & 0x10_0000) << 11)
        | ((bits & 0x7fe) << 20)
        | ((bits & 0x800) << 9)
        | (bits & 0xff000))
}

fn signed_low(value: i64) -> i64 {
    (value << 52) >> 52
}

fn constant(words: &mut Vec<u32>, destination: u8, value: i64) {
    if (-2048..=2047).contains(&value) {
        words.push(immediate(fields(0x13, 0, destination, ZERO, 0), value));
        return;
    }
    // ADDIW repairs LUI's sign extension when a positive i32 rounds up to
    // 0x80000. Compute the carry separately to avoid overflowing at i64::MAX.
    let low = signed_low(value);
    let high = (value >> 12) + i64::from(low < 0);
    if i32::try_from(value).is_ok() {
        words.push(fields(0x37, 0, destination, 0, 0) | ((high as u32) << 12));
        if low != 0 {
            words.push(immediate(fields(0x1b, 0, destination, destination, 0), low));
        }
    } else {
        constant(words, destination, high);
        words.push(immediate(fields(0x13, 1, destination, destination, 0), 12));
        if low != 0 {
            words.push(immediate(fields(0x13, 0, destination, destination, 0), low));
        }
    }
}

#[derive(Clone, Copy)]
enum Relocation {
    Branch(Condition, u8, u8),
    Jump,
    Call,
    DataAddress(u8),
}

#[derive(Default)]
pub(super) struct Text {
    words: Vec<u32>, // Emitted 32-bit RV64 instructions; placeholder 0s hold relocations.
    definitions: Vec<(Label, usize)>, // `(label, word_index)`; sorted and checked for duplicates in `finish`.
    references: Vec<(usize, Label, Relocation)>, // `(word_index, target_label, kind)` patched in `finish`.
}

impl Text {
    fn reference(&mut self, label: Label, relocation: Relocation) {
        self.references.push((self.words.len(), label, relocation));
        self.words.push(0);
        if matches!(relocation, Relocation::Call | Relocation::DataAddress(_)) {
            self.words.push(0);
        }
    }

    fn finish(mut self, data: Vec<Vec<u8>>) -> Result<Vec<u8>, String> {
        if !self.definitions.is_sorted_by_key(|&(label, _)| label) {
            self.definitions.sort_unstable_by_key(|&(label, _)| label);
        }
        if self
            .definitions
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
            return Err("duplicate RISC-V text label".into());
        }

        // Relax conditional branches whose B-type displacement falls outside
        // [-4096, +4094] into two words: `B(!cc) +8; jal x0, target`.
        // Re-check until fixed point because each expansion shifts later
        // sites and labels by one word.
        let mut expanded_sites: Vec<usize> = Vec::new();
        loop {
            let mut newly_expanded = false;
            for &(orig_site, label, relocation) in &self.references {
                if !matches!(relocation, Relocation::Branch(..))
                    || expanded_sites.binary_search(&orig_site).is_ok()
                {
                    continue;
                }
                let shifted_site =
                    orig_site + expanded_sites.partition_point(|&site| site < orig_site);
                let target_byte_offset = match label {
                    Label::Function(_) | Label::Block(..) | Label::Local(..) => {
                        let index = self
                            .definitions
                            .binary_search_by_key(&label, |&(key, _)| key)
                            .map_err(|_| format!("undefined RISC-V text label {label:?}"))?;
                        let def = self.definitions[index].1;
                        (def + expanded_sites.partition_point(|&site| site < def)) * 4
                    }
                    Label::Data(index) => {
                        return Err(format!("RISC-V branch cannot target data label {index}"));
                    }
                };
                let offset = target_byte_offset as i64 - (shifted_site as i64 * 4);
                if !(-4096..4096).contains(&offset) {
                    let pos = expanded_sites.partition_point(|&site| site < orig_site);
                    expanded_sites.insert(pos, orig_site);
                    newly_expanded = true;
                }
            }
            if !newly_expanded {
                break;
            }
        }

        let mut words = if expanded_sites.is_empty() {
            self.words
        } else {
            let mut relaxed = Vec::with_capacity(self.words.len() + expanded_sites.len());
            let mut next_expanded = 0usize;
            for (index, word) in self.words.into_iter().enumerate() {
                relaxed.push(word);
                if expanded_sites.get(next_expanded) == Some(&index) {
                    relaxed.push(0);
                    next_expanded += 1;
                }
            }
            relaxed
        };

        // Place 8-byte-aligned read-only data blobs immediately after the text.
        let mut data_byte_offsets = Vec::with_capacity(data.len());
        let mut cursor = words.len() * 4;
        for blob in &data {
            cursor = (cursor + 7) & !7;
            data_byte_offsets.push(cursor);
            cursor += blob.len();
        }
        let mut bytes: Vec<u8> = Vec::with_capacity(cursor);
        for (orig_site, label, relocation) in self.references {
            let site = orig_site + expanded_sites.partition_point(|&s| s < orig_site);
            let target_byte_offset = match label {
                Label::Data(index) => *data_byte_offsets
                    .get(index)
                    .ok_or_else(|| format!("undefined RISC-V data label {index}"))?,
                Label::Function(_) | Label::Block(..) | Label::Local(..) => {
                    let index = self
                        .definitions
                        .binary_search_by_key(&label, |&(key, _)| key)
                        .map_err(|_| format!("undefined RISC-V text label {label:?}"))?;
                    let def = self.definitions[index].1;
                    (def + expanded_sites.partition_point(|&s| s < def)) * 4
                }
            };
            let offset = target_byte_offset as i64 - (site as i64 * 4);
            words[site] = match relocation {
                Relocation::Branch(condition, left, right) => {
                    if expanded_sites.binary_search(&orig_site).is_ok() {
                        words[site + 1] =
                            jal(ZERO, target_byte_offset as i64 - ((site + 1) as i64 * 4))?;
                        branch(invert_condition(condition), left, right, 8)?
                    } else {
                        branch(condition, left, right, offset)?
                    }
                }
                Relocation::Jump => jal(ZERO, offset)?,
                Relocation::Call => {
                    // R_RISCV_CALL_PLT uses the AUIPC address as P for both halves.
                    let low = signed_low(offset);
                    let high =
                        i32::try_from(offset - low).map_err(|_| "RISC-V call out of range")?;
                    words[site + 1] = immediate(fields(0x67, 0, RA, RA, 0), low);
                    fields(0x17, 0, RA, 0, 0) | high as u32
                }
                Relocation::DataAddress(destination) => {
                    let low = signed_low(offset);
                    let high = i32::try_from(offset - low)
                        .map_err(|_| "RISC-V data address out of range")?;
                    words[site + 1] = immediate(fields(0x13, 0, destination, destination, 0), low);
                    fields(0x17, 0, destination, 0, 0) | high as u32
                }
            };
        }
        bytes.extend(words.into_iter().flat_map(u32::to_le_bytes));
        for (blob, target_offset) in data.into_iter().zip(data_byte_offsets) {
            bytes.resize(target_offset, 0);
            bytes.extend_from_slice(&blob);
        }
        Ok(bytes)
    }

    pub(super) fn emit(&mut self, instruction: Bound) -> Result<(), String> {
        let Bound {
            operation,
            destination,
            left,
            right,
            third,
        } = instruction;
        let value = match operation {
            Operation::Label(label) => {
                self.definitions.push((label, self.words.len()));
                return Ok(());
            }
            Operation::Constant(value) => {
                constant(&mut self.words, destination, value);
                return Ok(());
            }
            Operation::AddImmediate(value) => {
                immediate(fields(0x13, 0, destination, left, 0), value)
            }
            Operation::AndImmediate(value) => {
                immediate(fields(0x13, 7, destination, left, 0), i64::from(value))
            }
            Operation::XorImmediate(value) => {
                immediate(fields(0x13, 4, destination, left, 0), i64::from(value))
            }
            Operation::ShiftLeft(amount) => {
                immediate(fields(0x13, 1, destination, left, 0), i64::from(amount))
            }
            Operation::ShiftRight(amount, signed) => immediate(
                fields(0x13, 5, destination, left, 0),
                i64::from(amount) | (i64::from(signed) << 10),
            ),
            Operation::Binary(operator) => binary(operator, destination, left, right),
            Operation::Load(access, offset) => immediate(
                fields(
                    0x03,
                    match access {
                        Access::ByteSigned => 0,
                        Access::HalfSigned => 1,
                        Access::WordSigned => 2,
                        Access::Double => 3,
                        Access::Byte => 4,
                        Access::Half => 5,
                        Access::Word => 6,
                    },
                    destination,
                    left,
                    0,
                ),
                offset,
            ),
            Operation::Store(access, offset) => store_word(
                0x23,
                match access {
                    Access::Byte | Access::ByteSigned => 0,
                    Access::Half | Access::HalfSigned => 1,
                    Access::Word | Access::WordSigned => 2,
                    Access::Double => 3,
                },
                left,
                right,
                offset,
            ),
            Operation::FloatLoad(precision, offset) => immediate(
                fields(
                    0x07,
                    match precision {
                        FloatPrecision::Single => 2,
                        FloatPrecision::Double => 3,
                    },
                    destination,
                    left,
                    0,
                ),
                offset,
            ),
            Operation::FloatStore(precision, offset) => store_word(
                0x27,
                match precision {
                    FloatPrecision::Single => 2,
                    FloatPrecision::Double => 3,
                },
                left,
                right,
                offset,
            ),
            Operation::FloatBinary(precision, operator, rounding) => {
                float_binary(precision, operator, rounding, destination, left, right)
            }
            Operation::FloatSqrt(precision, rounding) => {
                float_sqrt(precision, rounding, destination, left)
            }
            Operation::FloatFma(precision, rounding) => {
                float_fma(precision, rounding, destination, left, right, third)
            }
            Operation::FloatCompare(precision, operator) => {
                float_compare(precision, operator, destination, left, right)
            }
            Operation::FloatClassify(precision) => float_classify(precision, destination, left),
            Operation::FloatConvert(operator, rounding) => {
                float_convert(operator, rounding, destination, left)
            }
            Operation::FloatMove(operator) => float_move(operator, destination, left),
            Operation::VectorSetLength(width, tail) => {
                vector_set_length(width, tail, destination, left)
            }
            Operation::VectorLoad(width) => vector_load(width, destination, left),
            Operation::VectorStore(width) => vector_store(width, left, right),
            Operation::VectorBroadcastInt => vector_op(0x17, 4, destination, 0, left),
            Operation::VectorBroadcastFloat => vector_op(0x17, 5, destination, 0, left),
            Operation::VectorMoveFromScalar => vector_op(0x10, 6, destination, 0, left),
            Operation::VectorMoveToScalar => vector_op(0x10, 2, destination, left, 0),
            Operation::VectorBinary(operator) => vector_binary(operator, destination, left, right),
            Operation::AddressData(index) => {
                self.reference(Label::Data(index), Relocation::DataAddress(destination));
                return Ok(());
            }
            Operation::Branch(condition, label) => {
                self.reference(label, Relocation::Branch(condition, left, right));
                return Ok(());
            }
            Operation::Jump(label) => {
                self.reference(label, Relocation::Jump);
                return Ok(());
            }
            Operation::Call(machine) => {
                self.reference(Label::Function(machine), Relocation::Call);
                return Ok(());
            }
            Operation::Ecall => 0x73,
            Operation::Trap => 0x0010_0073,
            Operation::Return => fields(0x67, 0, ZERO, RA, 0),
            Operation::Enter
            | Operation::Leave
            | Operation::LoadLocal(_)
            | Operation::StoreLocal(_)
            | Operation::LoadFloatLocal(_)
            | Operation::StoreFloatLocal(_)
            | Operation::AddressLocal(_) => return Err("unbound RISC-V frame operation".into()),
        };
        self.words.push(value);
        Ok(())
    }
}

pub(super) fn merge(
    entry: semantic_vocabulary::MachineId,
    ranges: Vec<super::RiscvRange>,
) -> Result<Vec<u8>, String> {
    let mut text = Text::default();
    text.reference(Label::Function(entry), Relocation::Call);
    constant(&mut text.words, A7, 94);
    text.words.extend([0x73, 0x0010_0073]);
    let mut data = Vec::new();
    for range in ranges {
        text.append(range.text, range.data, &mut data)?;
    }
    text.finish(data)
}

impl Text {
    /// Intern in first-use order across partitions. Data labels are private
    /// to a range, while block and function labels already carry machine IDs.
    fn append(
        &mut self,
        part: Self,
        blobs: Vec<Vec<u8>>,
        data: &mut Vec<Vec<u8>>,
    ) -> Result<(), String> {
        let base = self.words.len();
        let mut remap = Vec::with_capacity(blobs.len());
        for blob in blobs {
            let index = match data.iter().position(|existing| *existing == blob) {
                Some(index) => index,
                None => {
                    data.push(blob);
                    data.len() - 1
                }
            };
            remap.push(index);
        }
        self.words.extend(part.words);
        self.definitions.extend(
            part.definitions
                .into_iter()
                .map(|(label, site)| (label, site + base)),
        );
        for (site, mut label, relocation) in part.references {
            if let Label::Data(index) = &mut label {
                *index = *remap.get(*index).ok_or("missing RISC-V range data label")?;
            }
            self.references.push((site + base, label, relocation));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa_riscv64::{A0, FA0, MachineId, SP};

    #[test]
    fn rv64im_register_and_memory_words_match_the_isa() {
        // rd=a0, rs1=a1, rs2=a2. Independent assembler encodings catch
        // operand reversal as well as funct3 and funct7 mistakes.
        for (operator, expected) in [
            (Alu::Add, 0x00c5_8533),
            (Alu::Sub, 0x40c5_8533),
            (Alu::Mul, 0x02c5_8533),
            (Alu::Div, 0x02c5_c533),
            (Alu::Divu, 0x02c5_d533),
            (Alu::Rem, 0x02c5_e533),
            (Alu::Remu, 0x02c5_f533),
            (Alu::Sra, 0x40c5_d533),
            (Alu::Sll, 0x00c5_9533),
            (Alu::Xor, 0x00c5_c533),
            (Alu::Or, 0x00c5_e533),
            (Alu::And, 0x00c5_f533),
        ] {
            assert_eq!(binary(operator, A0, 11, 12), expected);
        }
        let mut text = Text::default();
        for (operation, destination, left, right) in [
            (Operation::Load(Access::Double, -8), A0, SP, ZERO),
            (Operation::Store(Access::Double, -8), ZERO, SP, A0),
            (Operation::Load(Access::Byte, 0), A0, SP, ZERO),
            (Operation::Store(Access::Byte, 0), ZERO, SP, A0),
            (Operation::Return, ZERO, ZERO, ZERO),
            (Operation::Ecall, ZERO, ZERO, ZERO),
        ] {
            text.emit(Bound {
                operation,
                destination,
                left,
                right,
                third: ZERO,
            })
            .unwrap();
        }
        assert_eq!(
            text.words,
            [
                0xff81_3503,
                0xfea1_3c23,
                0x0001_4503,
                0x00a1_0023,
                0x0000_8067,
                0x0000_0073
            ]
        );
    }

    #[test]
    fn rv64fd_float_encodings_match_the_isa() {
        // rd/frd=10 (a0/fa0), rs1/frs1=11 (a1/fa1), rs2/frs2=12 (a2/fa2), rs3=13 (fa3).
        assert_eq!(
            float_binary(
                FloatPrecision::Single,
                FloatBinaryOp::Add,
                RoundingMode::NearestEven,
                FA0,
                11,
                12
            ),
            0x00c5_8553
        );
        assert_eq!(
            float_binary(
                FloatPrecision::Double,
                FloatBinaryOp::Add,
                RoundingMode::NearestEven,
                FA0,
                11,
                12
            ),
            0x02c5_8553
        );
        assert_eq!(
            float_binary(
                FloatPrecision::Double,
                FloatBinaryOp::Sub,
                RoundingMode::NearestEven,
                FA0,
                11,
                12
            ),
            0x0ac5_8553
        );
        assert_eq!(
            float_binary(
                FloatPrecision::Double,
                FloatBinaryOp::Mul,
                RoundingMode::NearestEven,
                FA0,
                11,
                12
            ),
            0x12c5_8553
        );
        assert_eq!(
            float_binary(
                FloatPrecision::Double,
                FloatBinaryOp::Div,
                RoundingMode::NearestEven,
                FA0,
                11,
                12
            ),
            0x1ac5_8553
        );
        assert_eq!(
            float_sqrt(FloatPrecision::Double, RoundingMode::NearestEven, FA0, 11),
            0x5a05_8553
        );
        assert_eq!(
            float_fma(
                FloatPrecision::Double,
                RoundingMode::NearestEven,
                FA0,
                11,
                12,
                13
            ),
            0x6ac5_8543
        );
        assert_eq!(
            float_compare(FloatPrecision::Double, FloatCompareOp::Equal, A0, 11, 12),
            0xa2c5_a553
        );
        assert_eq!(
            float_compare(FloatPrecision::Double, FloatCompareOp::Less, A0, 11, 12),
            0xa2c5_9553
        );
        assert_eq!(
            float_compare(
                FloatPrecision::Double,
                FloatCompareOp::LessOrEqual,
                A0,
                11,
                12
            ),
            0xa2c5_8553
        );
        assert_eq!(float_classify(FloatPrecision::Double, A0, 11), 0xe205_9553);
        assert_eq!(float_move(FloatMoveOp::IntFromDouble, A0, 11), 0xe205_8553);
        assert_eq!(float_move(FloatMoveOp::DoubleFromInt, FA0, 11), 0xf205_8553);
        assert_eq!(
            float_convert(
                FloatConvertOp::DoubleFromSingle,
                RoundingMode::NearestEven,
                FA0,
                11
            ),
            0x4205_8553
        );
        assert_eq!(
            float_convert(
                FloatConvertOp::LongFromDouble,
                RoundingMode::TowardZero,
                A0,
                11
            ),
            0xc225_9553
        );
        let mut text = Text::default();
        for (operation, destination, left, right) in [
            (
                Operation::FloatLoad(FloatPrecision::Single, 4),
                FA0,
                SP,
                ZERO,
            ),
            (
                Operation::FloatLoad(FloatPrecision::Double, -8),
                FA0,
                SP,
                ZERO,
            ),
            (
                Operation::FloatStore(FloatPrecision::Single, 4),
                ZERO,
                SP,
                FA0,
            ),
            (
                Operation::FloatStore(FloatPrecision::Double, -8),
                ZERO,
                SP,
                FA0,
            ),
        ] {
            text.emit(Bound {
                operation,
                destination,
                left,
                right,
                third: ZERO,
            })
            .unwrap();
        }
        assert_eq!(
            text.words,
            [0x0041_2507, 0xff81_3507, 0x00a1_2227, 0xfea1_3c27]
        );
    }

    #[test]
    fn rvv10_vector_encodings_match_the_isa() {
        // vsetvli t0(5), a0(10), e32, m1, ta, ma  (vtypei = 0xd0)
        assert_eq!(
            vector_set_length(VectorElementWidth::E32, VectorTailPolicy::Agnostic, 5, A0),
            0x0d05_72d7
        );
        // vsetvli t1(6), x0(0), e32, m1, tu, ma   (vtypei = 0x90)
        assert_eq!(
            vector_set_length(
                VectorElementWidth::E32,
                VectorTailPolicy::Undisturbed,
                6,
                ZERO
            ),
            0x0900_7357
        );
        // vsetvli t0(5), a0(10), e8, m1, ta, ma   (vtypei = 0xc0)
        assert_eq!(
            vector_set_length(VectorElementWidth::E8, VectorTailPolicy::Agnostic, 5, A0),
            0x0c05_72d7
        );
        // vsetvli t0(5), a0(10), e16, m1, ta, ma  (vtypei = 0xc8)
        assert_eq!(
            vector_set_length(VectorElementWidth::E16, VectorTailPolicy::Agnostic, 5, A0),
            0x0c85_72d7
        );
        // vle8.v / vle16.v / vle32.v / vse32.v on v1, (a0)
        assert_eq!(vector_load(VectorElementWidth::E8, 1, A0), 0x0205_0087);
        assert_eq!(vector_load(VectorElementWidth::E16, 1, A0), 0x0205_5087);
        assert_eq!(vector_load(VectorElementWidth::E32, 1, A0), 0x0205_6087);
        assert_eq!(vector_store(VectorElementWidth::E32, A0, 1), 0x0205_60a7);
        // vadd.vv / vsub.vv / vmul.vv / vmacc.vv / vredsum.vs / vfadd.vv / vfsub.vv / vfmul.vv
        assert_eq!(vector_binary(VectorBinaryOp::Add, 3, 1, 2), 0x0211_01d7);
        assert_eq!(vector_binary(VectorBinaryOp::Sub, 3, 1, 2), 0x0a11_01d7);
        assert_eq!(vector_binary(VectorBinaryOp::Mul, 3, 1, 2), 0x9611_21d7);
        assert_eq!(
            vector_binary(VectorBinaryOp::MultiplyAccumulate, 3, 1, 2),
            0xb620_a1d7
        );
        assert_eq!(
            vector_binary(VectorBinaryOp::ReduceSum, 3, 1, 2),
            0x0211_21d7
        );
        assert_eq!(
            vector_binary(VectorBinaryOp::FloatAdd, 3, 1, 2),
            0x0211_11d7
        );
        assert_eq!(
            vector_binary(VectorBinaryOp::FloatSub, 3, 1, 2),
            0x0a11_11d7
        );
        assert_eq!(
            vector_binary(VectorBinaryOp::FloatMul, 3, 1, 2),
            0x9211_11d7
        );
        // vmv.v.x v1, a0 | vfmv.v.f v1, fa0 | vmv.s.x v1, a0 | vmv.x.s a0, v1
        let mut text = Text::default();
        for (operation, destination, left) in [
            (Operation::VectorBroadcastInt, 1, A0),
            (Operation::VectorBroadcastFloat, 1, FA0),
            (Operation::VectorMoveFromScalar, 1, A0),
            (Operation::VectorMoveToScalar, A0, 1),
        ] {
            text.emit(Bound {
                operation,
                destination,
                left,
                right: ZERO,
                third: ZERO,
            })
            .unwrap();
        }
        assert_eq!(
            text.words,
            [0x5e05_40d7, 0x5e05_50d7, 0x4205_60d7, 0x4210_2557]
        );
    }

    #[test]
    fn scattered_control_immediates_preserve_sign_and_alignment() {
        for (condition, expected) in [
            (Condition::Equal, 0xfeb5_0ee3),
            (Condition::NotEqual, 0xfeb5_1ee3),
            (Condition::Less, 0xfeb5_4ee3),
            (Condition::GreaterEqual, 0xfeb5_5ee3),
            (Condition::LessUnsigned, 0xfeb5_6ee3),
            (Condition::GreaterEqualUnsigned, 0xfeb5_7ee3),
        ] {
            assert_eq!(branch(condition, A0, 11, -4).unwrap(), expected);
        }
        assert_eq!(branch(Condition::Equal, 0, 0, -4096).unwrap(), 0x8000_0063);
        assert_eq!(branch(Condition::Equal, 0, 0, 4094).unwrap(), 0x7e00_0fe3);
        for offset in [-4098, 1, 4096] {
            assert!(branch(Condition::Equal, 0, 0, offset).is_err());
        }
        assert_eq!(jal(RA, -4).unwrap(), 0xffdf_f0ef);
        assert_eq!(jal(ZERO, -1_048_576).unwrap(), 0x8000_006f);
        assert_eq!(jal(ZERO, 1_048_574).unwrap(), 0x7fff_f06f);
        for offset in [-1_048_578, 1, 1_048_576] {
            assert!(jal(RA, offset).is_err());
        }
    }

    #[test]
    fn calls_round_up_the_high_word_at_the_signed_low_boundary() {
        let label = Label::Function(MachineId::new(1).unwrap());
        let mut text = Text::default();
        text.reference(label, Relocation::Call);
        text.words.resize(512, 0x13);
        text.definitions.push((label, text.words.len()));
        text.words.push(0x8067);
        let bytes = text.finish(Vec::new()).unwrap();
        assert_eq!(&bytes[..8], &[0x97, 0x10, 0, 0, 0xe7, 0x80, 0, 0x80]);
        let mut missing = Text::default();
        missing.reference(label, Relocation::Jump);
        assert!(missing.finish(Vec::new()).is_err());
    }

    #[test]
    fn constant_materialization_covers_signed_low_carries_and_xlen_extremes() {
        for expected in [
            i64::MIN,
            i64::MAX,
            -2_147_483_649,
            -2049,
            -2048,
            -1,
            0,
            2047,
            2048,
            0x7fff_ffff,
            0x8000_0000,
            0x0123_4567_89ab_cdef,
        ] {
            let mut words = Vec::new();
            constant(&mut words, A0, expected);
            let mut value = 0i64;
            for word in words {
                let immediate = i64::from(word as i32 >> 20);
                value = match word & 0x7f {
                    0x37 => i64::from((word & 0xffff_f000) as i32),
                    0x1b => i64::from(value.wrapping_add(immediate) as i32),
                    0x13 if word & 0x7000 == 0x1000 => value << immediate,
                    0x13 => value.wrapping_add(immediate),
                    _ => panic!("unexpected instruction {word:#x}"),
                };
            }
            assert_eq!(value, expected);
        }
    }

    #[test]
    fn range_merge_matches_single_stream_with_cross_calls_and_shared_data() {
        let callee = Label::Function(MachineId::new(7).unwrap());
        let mut first = Text::default();
        first.reference(callee, Relocation::Call);
        first.reference(Label::Data(0), Relocation::DataAddress(A0));
        let mut second = Text::default();
        second.definitions.push((callee, 0));
        second.reference(Label::Data(0), Relocation::DataAddress(A0));
        second.reference(Label::Data(1), Relocation::DataAddress(A0));
        let mut blobs = vec![vec![1, 2]];
        first
            .append(second, vec![vec![3], vec![1, 2]], &mut blobs)
            .unwrap();
        assert_eq!(blobs, vec![vec![1, 2], vec![3]]);
        let mut serial = Text::default();
        serial.reference(callee, Relocation::Call);
        serial.reference(Label::Data(0), Relocation::DataAddress(A0));
        serial.definitions.push((callee, serial.words.len()));
        serial.reference(Label::Data(1), Relocation::DataAddress(A0));
        serial.reference(Label::Data(0), Relocation::DataAddress(A0));
        assert_eq!(
            first.finish(blobs.clone()).unwrap(),
            serial.finish(blobs).unwrap()
        );
    }

    #[test]
    fn data_address_relocation_aligns_rodata_and_rejects_duplicate_labels() {
        let mut text = Text::default();
        text.reference(Label::Data(0), Relocation::DataAddress(A0));
        // Add one padding word so text is 12 bytes (not 8-byte aligned); rodata must align to 16.
        text.words.push(0x0000_0013);
        let bytes = text.finish(vec![vec![0xaa, 0xbb, 0xcc]]).unwrap();
        assert_eq!(bytes.len(), 19);
        assert_eq!(&bytes[16..19], &[0xaa, 0xbb, 0xcc]);
        let auipc = u32::from_le_bytes(bytes[0..4].try_into().unwrap());
        let addi = u32::from_le_bytes(bytes[4..8].try_into().unwrap());
        assert_eq!(auipc, fields(0x17, 0, A0, 0, 0));
        assert_eq!(addi, immediate(fields(0x13, 0, A0, A0, 0), 16));

        let label = Label::Function(MachineId::new(2).unwrap());
        let mut duplicate = Text::default();
        duplicate.definitions.push((label, 0));
        duplicate.definitions.push((label, 1));
        assert!(duplicate.finish(Vec::new()).is_err());
    }

    #[test]
    fn conditional_branches_relax_past_b_type_range_and_cascade_cleanly() {
        let machine = MachineId::new(1).unwrap();
        let top = Label::Local(machine, 0);
        let borderline_target = Label::Local(machine, 1);
        let far_target = Label::Local(machine, 2);

        let mut text = Text::default();
        text.definitions.push((top, 0));
        // Borderline forward branch: initially +4092 bytes (1023 words),
        // pushed to +4096 bytes once the inner far branch expands by 1 word.
        text.reference(
            borderline_target,
            Relocation::Branch(Condition::Less, A0, 11),
        );
        // Far forward branch: initially > 4096 bytes.
        text.reference(far_target, Relocation::Branch(Condition::Equal, A0, ZERO));
        text.words.resize(1023, 0x0000_0013); // nop padding
        text.definitions.push((borderline_target, text.words.len()));
        text.words.push(0x0000_0013);
        text.words.resize(1100, 0x0000_0013);
        text.definitions.push((far_target, text.words.len()));
        // Far backward branch: well below -4096 bytes.
        text.reference(top, Relocation::Branch(Condition::NotEqual, A0, ZERO));

        let bytes = text.finish(Vec::new()).unwrap();
        // 1101 original words + 3 relaxed branches = 1104 words.
        assert_eq!(bytes.len(), 1104 * 4);
        let word =
            |index: usize| u32::from_le_bytes(bytes[index * 4..index * 4 + 4].try_into().unwrap());
        // First branch (orig 0 -> shifted 0): bge a0, a1, +8; jal x0, borderline_target (word 1025)
        assert_eq!(word(0), branch(Condition::GreaterEqual, A0, 11, 8).unwrap());
        assert_eq!(word(1), jal(ZERO, (1025 - 1) * 4).unwrap());
        // Second branch (orig 1 -> shifted 2): bne a0, x0, +8; jal x0, far_target (word 1102)
        assert_eq!(word(2), branch(Condition::NotEqual, A0, ZERO, 8).unwrap());
        assert_eq!(word(3), jal(ZERO, (1102 - 3) * 4).unwrap());
        // Backward branch (orig 1100 -> shifted 1102): beq a0, x0, +8; jal x0, top (word 0)
        assert_eq!(word(1102), branch(Condition::Equal, A0, ZERO, 8).unwrap());
        assert_eq!(word(1103), jal(ZERO, -(1103 * 4)).unwrap());
    }
}
