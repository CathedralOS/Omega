//! Sum complete vectors starting at zero, then combine the scalar seed once.
//! UADALP can add 510 to each halfword per step. At 128 steps the largest
//! lane is 65,280. The next step could overflow, so long byte sums return
//! to the entry guard after each batch. Word lanes wrap like the scalar sum.

// Plans horizontal accumulation for absolute-difference reductions and emits
// the per-batch cutoff calculation for byte-width sums.

use super::*;
use selected_instructions::SelectI64Condition;

// Maximum byte elements processed in one `UADALP` batch before folding into
// 32-bit accumulators: `floor(65535 / (2 * 255)) * 16 = 128 * 16 = 2048`.
pub(in crate::auto_vectorize) const BYTE_BATCH: u64 = (u16::MAX as u64 / (2 * u8::MAX as u64)) * 16;

pub(super) fn plan(
    accumulator: VirtualRegisterId,
    bytes: u8,
    signed_lane: bool,
    normalize: Extension,
    constraints: &SelectedConstraintKeys,
    x86: bool,
) -> Option<reduction::Reduction> {
    let keys = constraints;
    keys.packed_materialize_zero?;
    keys.packed_reduce_int_reg?;
    keys.packed_add_u32x4_reg?;
    if x86 {
        if bytes == 2 || (bytes == 1 && signed_lane) {
            return None;
        }
    } else {
        if bytes < 4 {
            keys.packed_difference_reg?;
        }
        if bytes == 1 {
            if signed_lane {
                return None;
            }
            keys.select_i64?;
            keys.packed_add_i16x8_reg?;
        }
    }
    let normalize = if normalize.signed {
        Kind::SignExtendI32
    } else {
        Kind::ZeroExtendU32
    };
    Some(reduction::Reduction {
        reloads: 0,
        accumulator,
        normalize,
        multiplier: None,
    })
}

/// The entry guards prove remaining >= 16. Clamp the distance before adding
/// the start so neither a large nonzero start nor a small limit can wrap.
pub(in crate::auto_vectorize) fn byte_cutoff(
    emit: &mut unroll::Emitter<'_>,
    instructions: &mut Vec<SelectedInstruction>,
    index: VirtualRegisterId,
    remaining: VirtualRegisterId,
) -> Result<LoopLimit, VectorizationError> {
    let keys = emit.constraints;
    let maximum = emit.scratch(index, 0)?;
    instructions.push(
        emit.instruction(
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(BYTE_BATCH.into()),
                )
                .expect("selected immediate fits 64 bits"),
            },
            keys.materialize_i64,
            &[maximum],
        )?,
    );
    instructions.push(emit.compare(remaining, LoopLimit::Constant(BYTE_BATCH))?);
    let count = emit.scratch(index, 2)?;
    instructions.push(emit.instruction(
        Kind::SelectI64 {
            condition: SelectI64Condition::U64LessThan,
        },
        keys.select_i64.ok_or(VectorizationError::MalformedLoop)?,
        &[remaining, maximum, count],
    )?);
    let end = emit.scratch(index, 2)?;
    instructions.push(emit.instruction(
        Kind::WrappingAddI64,
        keys.add_i64,
        &[index, count, end],
    )?);
    let cutoff = emit.scratch(index, 1)?;
    instructions.push(emit.instruction(
        Kind::WrappingSubtractI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(15),
        },
        keys.subtract_i64_immediate,
        &[end, cutoff],
    )?);
    Ok(LoopLimit::Register(cutoff))
}
