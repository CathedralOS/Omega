// Encodes AArch64 atomic loads, stores, RMW fetch-ops, and 8..128-bit CAS
// loops using `dmb ish` + `ldxr`/`stxr` (and `ldaxp`/`stlxp` for 128-bit CAS).
use super::super::{Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint, enc};
use register_model::RegisterViewId;
use selected_instructions::{AtomicForm, AtomicOperation as Op, AtomicWidth as W};
pub(crate) use target_aarch64::form_effects::atomic::effects;

pub(crate) fn footprint(
    form: AtomicForm,
    operands: &[RegisterViewId],
) -> Aarch64SelectedFormFootprint {
    Aarch64SelectedFormFootprint {
        register_reads: operands[..usize::from(form.input_count())].to_vec(),
        register_writes: form
            .output_operands()
            .map(|operand_index| operands[usize::from(operand_index)])
            .collect(),
        writes_nzcv: matches!(
            form.operation,
            Op::CompareExchange | Op::CompareExchangeOnce
        ),
        encoded: effects(form),
    }
}

pub(crate) fn encode(form: AtomicForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    if registers.len() != usize::from(form.operand_count()) {
        return Err(Error::OperandCountMismatch);
    }
    if form.width == W::Bits128 {
        return encode_wide_compare_exchange(form, registers);
    }
    // Retrying LL/SC loops pin operands to x9..x12 so fixed-offset retry
    // branches and x16/x17 scratch temporaries never collide with caller regs.
    let expected_fixed: &[u8] = if form.operation == Op::CompareExchange {
        &[9, 10, 11, 12]
    } else {
        &[9, 10, 11]
    };
    if (form
        .operation
        .retries_until_commit(target::Architecture::Aarch64)
        && registers != expected_fixed)
        || registers.iter().any(|register| *register > 30)
        || form.output_operands().any(|operand_index| {
            registers[..usize::from(operand_index)].contains(&registers[usize::from(operand_index)])
        })
    {
        return Err(Error::EncodedFormMismatch);
    }
    let size = u32::from(form.width.ordinal()) << 30;
    // Narrow `ldxr` zero-extends into a 32-bit register; mask `expected` with
    // `uxtb`/`uxth` so stale upper bits in the caller's register do not cause
    // spurious CAS mismatches.
    let narrow_norm = match form.width {
        W::Bits8 => Some(0x5300_1c00_u32),
        W::Bits16 => Some(0x5300_3c00_u32),
        W::Bits32 | W::Bits64 => None,
        W::Bits128 => unreachable!("wide compare-exchange is emitted separately"),
    };
    let cmp_op = if form.width == W::Bits64 {
        0xeb00_001f_u32
    } else {
        0x6b00_001f_u32
    };
    let ldxr = |rt, rn| size | enc::rr(0x085f_fc00, rt, rn);
    let stxr = |rs, rt, rn| size | enc::rrr(0x0800_fc00, rt, rn, rs);
    let mut words = enc::WordBuf::<12>::new();
    match form.operation {
        Op::Load => words.push(size | enc::rr(0x08df_fc00, registers[1], registers[0])),
        Op::Store => words.push(size | enc::rr(0x089f_fc00, registers[1], registers[0])),
        Op::CompareExchange => {
            words.extend_slice(&[enc::DMB_ISH, ldxr(12, 9)]);
            let exp: u8 = if let Some(norm) = narrow_norm {
                words.push(enc::rr(norm, 16, 10));
                16
            } else {
                10
            };
            words.extend_slice(&[
                cmp_op | (u32::from(exp) << 16) | (12 << 5),
                enc::b_cond(enc::NE, 4),
                stxr(17, 11, 9),
                if exp == 16 { 0x35ff_ff71 } else { 0x35ff_ff91 },
                enc::b(2),
                enc::CLREX,
                enc::DMB_ISH,
            ]);
        }
        Op::CompareExchangeOnce => {
            let [addr, exp, repl, obs, out] = [
                registers[0],
                registers[1],
                registers[2],
                registers[3],
                registers[4],
            ];
            words.extend_slice(&[enc::DMB_ISH, ldxr(obs, addr)]);
            let cmp_exp = if let Some(norm) = narrow_norm {
                words.push(enc::rr(norm, out, exp));
                out
            } else {
                exp
            };
            words.extend_slice(&[
                cmp_op | (u32::from(cmp_exp) << 16) | (u32::from(obs) << 5),
                enc::b_cond(enc::NE, 4),
                stxr(out, repl, addr),
                enc::rri12(0x1100_0000, out, out, 1),
                enc::b(3),
                enc::CLREX,
                0x5280_0000 | u32::from(out),
                enc::DMB_ISH,
            ]);
        }
        atomic_operation @ Op::FetchAdd
        | atomic_operation @ Op::FetchSub
        | atomic_operation @ Op::FetchAnd
        | atomic_operation @ Op::FetchOr
        | atomic_operation @ Op::FetchXor
        | atomic_operation @ Op::Swap => {
            let alu = match atomic_operation {
                Op::FetchAdd => 0x0b00_0000_u32,
                Op::FetchSub => 0x4b00_0000,
                Op::Swap | Op::FetchOr => 0x2a00_0000,
                Op::FetchAnd => 0x0a00_0000,
                Op::FetchXor => 0x4a00_0000,
                Op::Load | Op::Store | Op::CompareExchange | Op::CompareExchangeOnce => {
                    return Err(Error::EncodedFormMismatch);
                }
            };
            let wide = u32::from(form.width == W::Bits64) << 31;
            let left = if atomic_operation == Op::Swap { 31 } else { 11 };
            words.extend_slice(&[
                enc::DMB_ISH,
                ldxr(11, 9),
                wide | enc::rrr(alu, 16, left, 10),
                stxr(17, 16, 9),
                0x35ff_ffb1,
                enc::DMB_ISH,
            ]);
        }
    }
    Ok(words.into_bytes())
}

fn encode_wide_compare_exchange(form: AtomicForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    let [
        address,
        expected_low,
        expected_high,
        replacement_low,
        replacement_high,
        observed_low,
        observed_high,
    ] = *registers
    else {
        return Err(Error::OperandCountMismatch);
    };
    if form != AtomicForm::WIDE_COMPARE_EXCHANGE
        || registers
            .iter()
            .any(|register| *register > 30 || matches!(register, 16 | 17))
        || registers[..5].contains(&observed_low)
        || registers[..6].contains(&observed_high)
    {
        return Err(Error::EncodedFormMismatch);
    }
    let status = 17u8;
    let pair =
        |instruction, low, high| enc::rr(instruction, low, address) | (u32::from(high) << 10);
    let acquire_pair = pair(0xc87f_8000, observed_low, observed_high);
    let release_pair = |low, high| pair(0xc820_8000, low, high) | (u32::from(status) << 16);
    let compare = |observed, expected| enc::rrr(0xeb00_0000, 31, observed, expected);
    // A mismatch also completes a store-exclusive of the observed pair.
    // Only a successful store-exclusive validates both halves of the paired load.
    let mut words = enc::WordBuf::<11>::new();
    words.extend_slice(&[
        enc::DMB_ISH,
        acquire_pair,
        compare(observed_low, expected_low),
        enc::b_cond(enc::NE, 5),
        compare(observed_high, expected_high),
        enc::b_cond(enc::NE, 3),
        release_pair(replacement_low, replacement_high),
        enc::b(2),
        release_pair(observed_low, observed_high),
        0x35ff_ff11,
        enc::DMB_ISH,
    ]);
    Ok(words.into_bytes())
}
