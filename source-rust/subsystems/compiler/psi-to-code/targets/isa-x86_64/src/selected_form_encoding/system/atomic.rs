// Encodes x86-64 atomic loads, stores, swaps, compare-exchanges (8..128-bit),
// and fetch-modify operations, and reports their register and flag footprints.

pub(crate) use target_x86_64::form_effects::atomic::{effects, writes_rflags};

use super::super::emit::{append_boolean, modrm, rex, rr64};
use super::super::{X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint};
use register_model::RegisterViewId;
use selected_instructions::{AtomicForm, AtomicOperation as Op, AtomicWidth};

pub(crate) fn footprint(
    form: AtomicForm,
    operands: &[RegisterViewId],
) -> X86_64SelectedFormFootprint {
    X86_64SelectedFormFootprint {
        register_reads: operands[..usize::from(form.input_count())].to_vec(),
        register_writes: form
            .output_operands()
            .map(|output| operands[usize::from(output)])
            .collect(),
        writes_rflags: writes_rflags(form.operation),
        encoded: effects(form),
    }
}

const fn bits_of(width: AtomicWidth) -> u16 {
    match width {
        AtomicWidth::Bits8 => 8,
        AtomicWidth::Bits16 => 16,
        AtomicWidth::Bits32 => 32,
        AtomicWidth::Bits64 => 64,
        AtomicWidth::Bits128 => 128,
    }
}

fn append_mem_modrm(bytes: &mut Vec<u8>, register: u8, base: u8) {
    bytes.push(modrm(2, register, base));
    if base & 7 == 4 {
        bytes.push(0x24);
    }
    bytes.extend(0i32.to_le_bytes());
}

fn append_prefixes(
    bytes: &mut Vec<u8>,
    bits: u16,
    locked: bool,
    operand_sized: bool,
    wide: bool,
    register: u8,
    base: u8,
) {
    if operand_sized && bits == 16 {
        bytes.push(0x66);
    }
    if locked {
        bytes.push(0xf0);
    }
    let prefix = rex(wide, register, 0, base);
    if prefix != 0x40 || bits == 8 {
        bytes.push(prefix);
    }
}

fn validate_registers(form: AtomicForm, registers: &[u8]) -> Result<(), Error> {
    if registers.len() != usize::from(form.operand_count()) {
        return Err(Error::OperandCountMismatch);
    }
    if registers.iter().any(|&register| register > 15) {
        return Err(Error::EncodedFormMismatch);
    }
    for out in form.output_operands() {
        let index = usize::from(out);
        if registers[..index].contains(&registers[index]) {
            return Err(Error::EncodedFormMismatch);
        }
    }
    // Hardware `cmpxchg` implicitly compares against and writes the observed
    // value into `rax` (code 0); bitwise fetch loops also reserve `rax` as
    // their CAS accumulator, so explicit operands cannot alias it.
    if matches!(
        form.operation,
        Op::CompareExchange | Op::CompareExchangeOnce
    ) && registers[1] != 0
    {
        return Err(Error::EncodedFormMismatch);
    }
    if form.operation.is_bitwise_fetch() && registers.contains(&0) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn append_atomic_load(bytes: &mut Vec<u8>, bits: u16, destination: u8, base: u8) {
    append_prefixes(bytes, bits, false, false, bits != 32, destination, base);
    if bits <= 16 {
        bytes.push(0x0f);
    }
    bytes.push(match bits {
        8 => 0xb6,
        16 => 0xb7,
        _ => 0x8b,
    });
    append_mem_modrm(bytes, destination, base);
}

pub(crate) fn encode(form: AtomicForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    validate_registers(form, registers)?;
    if form.width == AtomicWidth::Bits128 {
        // `lock cmpxchg16b` hardwires expected `(lo, hi)` to `(rax, rdx)` = `(0, 2)`
        // and replacement `(lo, hi)` to `(rbx, rcx)` = `(3, 1)`, so the base
        // pointer `regs[0]` must not alias any of those four registers.
        if form != AtomicForm::WIDE_COMPARE_EXCHANGE
            || registers[1..5] != [0, 2, 3, 1]
            || registers[1..5].contains(&registers[0])
        {
            return Err(Error::EncodedFormMismatch);
        }
        let mut bytes = vec![0xf0, rex(true, 0, 0, registers[0]), 0x0f, 0xc7];
        append_mem_modrm(&mut bytes, 1, registers[0]);
        rr64(&mut bytes, 0x89, 0, registers[5]);
        rr64(&mut bytes, 0x89, 2, registers[6]);
        return Ok(bytes);
    }
    let bits = bits_of(form.width);
    let base = registers[0];
    let capacity = match form.operation {
        Op::Load => 10,
        Op::Store => 13,
        Op::CompareExchange | Op::CompareExchangeOnce => 24,
        Op::Swap => 14,
        Op::FetchAdd | Op::FetchSub => 20,
        Op::FetchAnd | Op::FetchOr | Op::FetchXor => 36,
    };
    let mut bytes = Vec::with_capacity(capacity);
    match form.operation {
        Op::Load => {
            append_atomic_load(&mut bytes, bits, registers[1], base);
        }
        Op::Store => {
            let source = registers[1];
            append_prefixes(&mut bytes, bits, false, true, bits == 64, source, base);
            bytes.push(if bits == 8 { 0x88 } else { 0x89 });
            append_mem_modrm(&mut bytes, source, base);
            // Trailing `mfence` provides sequential-consistency ordering on x86-64 TSO.
            bytes.extend([0x0f, 0xae, 0xf0]);
        }
        Op::CompareExchange | Op::CompareExchangeOnce => {
            let repl = registers[2];
            append_prefixes(&mut bytes, bits, true, true, bits == 64, repl, base);
            bytes.extend([0x0f, if bits == 8 { 0xb0 } else { 0xb1 }]);
            append_mem_modrm(&mut bytes, repl, base);
            rr64(&mut bytes, 0x89, 0, registers[3]);
            if let Some(outcome) = form.outcome_operand() {
                append_boolean(&mut bytes, registers[usize::from(outcome)], 4);
            }
        }
        Op::Swap => {
            let destination = registers[2];
            rr64(&mut bytes, 0x89, registers[1], destination);
            // `xchg` with a memory operand implicitly asserts `LOCK` on x86-64.
            append_prefixes(&mut bytes, bits, false, true, bits == 64, destination, base);
            bytes.push(if bits == 8 { 0x86 } else { 0x87 });
            append_mem_modrm(&mut bytes, destination, base);
        }
        Op::FetchAdd | Op::FetchSub => {
            let destination = registers[2];
            rr64(&mut bytes, 0x89, registers[1], destination);
            if form.operation == Op::FetchSub {
                append_prefixes(&mut bytes, bits, false, true, bits == 64, 0, destination);
                bytes.extend([
                    if bits == 8 { 0xf6 } else { 0xf7 },
                    modrm(3, 3, destination),
                ]);
            }
            append_prefixes(&mut bytes, bits, true, true, bits == 64, destination, base);
            bytes.extend([0x0f, if bits == 8 { 0xc0 } else { 0xc1 }]);
            append_mem_modrm(&mut bytes, destination, base);
        }
        Op::FetchAnd | Op::FetchOr | Op::FetchXor => {
            append_atomic_load(&mut bytes, bits, 0, base);
            let retry = bytes.len();
            let (mask, observed) = (registers[1], registers[2]);
            rr64(&mut bytes, 0x89, 0, observed);
            append_prefixes(&mut bytes, bits, false, true, bits == 64, mask, observed);
            let base_op = match form.operation {
                Op::FetchAnd => 0x20,
                Op::FetchOr => 0x08,
                Op::Load
                | Op::Store
                | Op::FetchAdd
                | Op::FetchSub
                | Op::FetchXor
                | Op::Swap
                | Op::CompareExchange
                | Op::CompareExchangeOnce => 0x30,
            };
            bytes.extend([base_op + u8::from(bits != 8), modrm(3, mask, observed)]);
            append_prefixes(&mut bytes, bits, true, true, bits == 64, observed, base);
            bytes.extend([0x0f, if bits == 8 { 0xb0 } else { 0xb1 }]);
            append_mem_modrm(&mut bytes, observed, base);
            let disp = i8::try_from(retry as isize - (bytes.len() + 2) as isize)
                .map_err(|_| Error::EncodedFormMismatch)?;
            bytes.extend([0x75, disp as u8]);
            rr64(&mut bytes, 0x89, 0, observed);
        }
    }
    Ok(bytes)
}
