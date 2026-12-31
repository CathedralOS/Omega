// We spill concrete live SSA scalars into the borrowed activation stack with a
// digest commitment, keeping runtime-only capabilities in interpreter metadata.

use super::results::RetainedBacking;
use crate::TerminalScalarValue;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::frame_store::ParkedFrames;
use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerValue, ScalarType, ValueId,
};
use terminal_psi::TerminalSuspensionPlace;
use wire::digest_encoder::DomainDigestEncoder;

struct ScalarHome {
    frame: usize, // Call-stack arena slot where this SSA value lives.
    value: ValueId,
    ty: ScalarType,
    width: u8, // Encoded byte width (1..=16) written into `RetainedBacking`.
}

pub(super) struct ScalarSpills {
    start: usize, // Byte offset immediately after the frame control words (`frames.len() * 8`).
    homes: Vec<ScalarHome>,
    commitment: [u8; 32], // Domain-separated digest over all spilled bytes; checked on restore to catch tampering.
    lease: Option<build_model::accounting::EvaluationStorageLease>, // Keeps parked scalar cells charged against the invocation budget.
}

fn commitment() -> DomainDigestEncoder {
    DomainDigestEncoder::new(b"omega.interpreter.owned-activation.scalar-spills.v1")
}

fn find_sorted_by_key<T, K: Ord>(
    entries: &[T],
    target: &K,
    key_of: impl Fn(&T) -> K,
) -> Option<usize> {
    let first = key_of(entries.first()?);
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match key_of(&entries[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(|entry| key_of(entry).cmp(target))
        .ok()
        .map(|offset| offset + 1)
}

impl ScalarSpills {
    pub(super) fn save(
        execution: &mut TerminalExecution<'_>,
        backing: &RetainedBacking,
        frames: &ParkedFrames,
        before_entry: bool,
    ) -> Result<Self, TerminalInterpretError> {
        let program = std::sync::Arc::clone(&execution.program);
        let stack: Vec<_> = execution.call_stack.parked_homes(frames).collect();
        // Control words for every live frame occupy the beginning of this loan.
        let start = stack.len().checked_mul(8).ok_or(malformed())?;
        let mut offset = start;
        let mut digest = commitment();
        let mut homes = Vec::new();
        let mut live = Vec::new();
        for (index, frame) in stack.into_iter().enumerate() {
            let saved = execution.call_stack.get(frame).ok_or(malformed())?;
            let (machine, body) = program.verified_machine_with_body(saved.current_machine)?;
            live.clear();
            if before_entry {
                live.extend(machine.parameters.iter().map(|parameter| parameter.id));
            } else {
                let position = backing.position(execution, index)?;
                // The leaf is stopped at its park call. Ancestors saved the
                // following return position when entering that nested call.
                let call = if index == 0 {
                    Some(position)
                } else {
                    position.checked_sub(1)
                };
                let operation =
                    call.and_then(|at| body.operation_header_at_block_id(saved.current, at));
                if let Some((operation_id, crossing)) = operation
                    .and_then(|operation| Some((operation.id, operation.suspension_crossing?)))
                {
                    let plans = &program.catalogs.execution.suspension_call_plans;
                    let key = find_sorted_by_key(plans, &(operation_id, crossing), |plan| {
                        (plan.operation, plan.crossing)
                    })
                    .ok_or(malformed())?;
                    live.extend(
                        plans[key]
                            .live_values
                            .iter()
                            .filter_map(|row| match row.place {
                                TerminalSuspensionPlace::Scalar(id) => Some(id),
                                TerminalSuspensionPlace::Structural(_) => None,
                            }),
                    );
                }
            }
            if !live.windows(2).all(|pair| pair[0] < pair[1]) {
                live.sort_unstable();
                live.dedup();
            }
            for &id in &live {
                let (ty, encoded) = {
                    let value = execution
                        .call_stack
                        .get(frame)
                        .and_then(|frame| frame.values.get(&id))
                        .ok_or(malformed())?;
                    (value.scalar_type(), encode(execution, value)?)
                };
                let Some((bytes, width)) = encoded else {
                    continue;
                };
                backing.write_storage(execution, offset, &bytes[..usize::from(width)])?;
                digest.raw(&bytes[..usize::from(width)]);
                offset = offset.checked_add(usize::from(width)).ok_or(malformed())?;
                execution
                    .call_stack
                    .get_mut(frame)
                    .ok_or(malformed())?
                    .values
                    .remove(&id)
                    .ok_or(malformed())?;
                homes.push(ScalarHome {
                    frame,
                    value: id,
                    ty,
                    width,
                });
            }
        }
        let entries = u64::try_from(homes.len()).map_err(|_| malformed())?;
        let lease = execution
            .account
            .as_ref()
            .map(|account| account.reserve_storage(entries, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        Ok(Self {
            start,
            homes,
            commitment: digest.finish(),
            lease,
        })
    }

    pub(super) fn restore(
        mut self,
        execution: &mut TerminalExecution<'_>,
        backing: &RetainedBacking,
    ) -> Result<(), TerminalInterpretError> {
        let mut offset = self.start;
        let mut digest = commitment();
        for (position, home) in self.homes.iter().enumerate() {
            let width = usize::from(home.width);
            let mut bytes = [0; 16];
            backing.read_storage(execution, offset, &mut bytes[..width])?;
            digest.raw(&bytes[..width]);
            let value = decode(home.ty, &bytes[..width])?;
            if let Some(lease) = &mut self.lease {
                // Move this live cell back to its register table before that
                // table charges it. A parked value still costs one live cell.
                lease.truncate_cells(
                    u64::try_from(self.homes.len() - position - 1).map_err(|_| malformed())?,
                );
            }
            execution
                .call_stack
                .get_mut(home.frame)
                .ok_or(malformed())?
                .values
                .insert_vacant(home.value, value)?;
            offset = offset.checked_add(width).ok_or(malformed())?;
        }
        if digest.finish() != self.commitment {
            // No frame is reattached until its complete saved frontier checks.
            return Err(malformed());
        }
        Ok(())
    }
}

fn encode(
    execution: &TerminalExecution<'_>,
    value: &TerminalScalarValue,
) -> Result<Option<([u8; 16], u8)>, TerminalInterpretError> {
    let (bits, width) = match *value {
        TerminalScalarValue::UnsizedBoolean(value) => (u128::from(value), 1),
        TerminalScalarValue::BooleanBits(value, width) if width.bits() <= 128 => {
            (u128::from(value), width.bytes() as u8)
        }
        TerminalScalarValue::BooleanBits(_, _) => return Ok(None),
        TerminalScalarValue::Integer {
            scalar_type: ty,
            value,
        } if !ty.is_address() => {
            let bits = match value {
                IntegerValue::Signed(n) => u128::from_le_bytes(n.to_le_bytes()),
                IntegerValue::Unsigned(n) => n,
            };
            let width = execution.closed_integer(ty)?.bits().div_ceil(8);
            (bits, u8::try_from(width).map_err(|_| malformed())?)
        }
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) => (u128::from(bits), 4),
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) => (u128::from(bits), 8),
        TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => return Ok(None),
    };
    Ok(Some((bits.to_le_bytes(), width)))
}

fn decode(
    value_type: ScalarType,
    encoded: &[u8],
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let mut bytes = [0; 16];
    let head = bytes.get_mut(..encoded.len()).ok_or(malformed())?;
    head.copy_from_slice(encoded);
    // Sign-extend sub-128-bit signed integers from the MSB of their last encoded byte.
    if matches!(value_type, ScalarType::Integer(value_type) if value_type.sign() == IntegerSign::Signed)
        && encoded.last().is_some_and(|byte| byte & 0x80 != 0)
    {
        bytes[encoded.len()..].fill(0xff);
    }
    let bits = u128::from_le_bytes(bytes);
    Ok(match value_type {
        ScalarType::UnsizedBoolean if bits <= 1 => TerminalScalarValue::UnsizedBoolean(bits != 0),
        ScalarType::BooleanBits(width) if bits <= 1 => {
            TerminalScalarValue::BooleanBits(bits != 0, width)
        }
        ScalarType::Integer(scalar_type) if !scalar_type.is_address() => {
            TerminalScalarValue::Integer {
                scalar_type,
                value: match scalar_type.sign() {
                    IntegerSign::Signed => IntegerValue::Signed(i128::from_le_bytes(bytes)),
                    IntegerSign::Unsigned => IntegerValue::Unsigned(bits),
                },
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary32(u32::try_from(bits).map_err(|_| malformed())?),
        ),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary64(u64::try_from(bits).map_err(|_| malformed())?),
        ),
        ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_)
        | ScalarType::Integer(_)
        | ScalarType::Callable(_) => {
            return Err(malformed());
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerType;

    #[test]
    fn restoring_a_concrete_spill_preserves_signed_values_and_float_payloads() {
        let signed = IntegerType::new(IntegerSign::Signed, 12).unwrap();
        assert_eq!(
            decode(ScalarType::Integer(signed), &[0x01, 0xf8]).unwrap(),
            TerminalScalarValue::Integer {
                scalar_type: signed,
                value: IntegerValue::Signed(-2047)
            }
        );
        let nan = 0x7fc00037u32;
        assert_eq!(
            decode(
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
                &nan.to_le_bytes()
            )
            .unwrap(),
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(nan))
        );
        assert!(
            decode(
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                &[2]
            )
            .is_err()
        );
    }
}
