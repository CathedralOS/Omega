//! Bound each path through the checked worker before taking the caller's loan.
//! The interpreter stores control words as bytes so an arbitrary slice start
//! needs no machine-pointer alignment. Structural carrier geometry still comes
//! from this program's admitted target.
use super::results::{RetainedBacking, RetainedDescriptor};
use crate::boundary::errors::malformed;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::provider_storage::value_image::geometry::ImageGeometry;
use crate::{TerminalInterpretError, TerminalScalarValue};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerType, IntegerValue, ScalarType};
use terminal_psi::{
    TerminalActivationOrigin, TerminalActivationStorage, TerminalPreparedActivationEntry,
    TerminalTaskFrame, TerminalTaskResidentValue, TerminalTaskValueType,
};

// Each frame carries its saved instruction position even when it has no locals.
const CONTROL_BYTES: u64 = 8;

fn lookup_frame<'a>(
    frames: &[(u64, &'a TerminalTaskFrame)],
    id: u64,
) -> Option<(usize, &'a TerminalTaskFrame)> {
    frames
        .binary_search_by_key(&id, |(identity, _)| *identity)
        .ok()
        .map(|slot| (slot, frames[slot].1))
}

pub(super) fn supports(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
    backing: &RetainedBacking,
) -> Result<bool, TerminalInterpretError> {
    let Some((demand, frames, sizes)) = measure_frames(execution, selected)? else {
        return Ok(false);
    };
    let needed = match selected.storage {
        TerminalActivationStorage::Fixed => {
            path_bound(demand.root_frame, &frames, &sizes, |_| true)
        }
        TerminalActivationStorage::Split => {
            let (_, root) = lookup_frame(&frames, demand.root_frame).ok_or(malformed())?;
            if root.may_suspend {
                path_bound(demand.root_frame, &frames, &sizes, |frame| {
                    frame.may_suspend
                })
            } else {
                // Even a non-suspending Split entry saves its control word and
                // entry scalar parameters in retained backing during `prepare`.
                entry_prepare_bytes(execution, selected.entry_machine)
            }
        }
    };
    Ok(needed.is_some_and(|needed| needed <= backing.len() && backing.alignment() >= 1))
}

pub(super) fn supports_execution(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
    backing: &RetainedBacking,
) -> Result<bool, TerminalInterpretError> {
    if selected.storage != TerminalActivationStorage::Split {
        return Err(malformed());
    }
    let Some((demand, frames, sizes)) = measure_frames(execution, selected)? else {
        return Ok(false);
    };
    let (_, root) = lookup_frame(&frames, demand.root_frame).ok_or(malformed())?;
    let mut needed = 0u64;
    if !root.may_suspend {
        let Some(bound) = path_bound(demand.root_frame, &frames, &sizes, |frame| {
            !frame.may_suspend
        }) else {
            return Ok(false);
        };
        needed = needed.max(bound);
    } else {
        for &(_, frame) in frames.iter().filter(|(_, frame)| frame.may_suspend) {
            for call in &frame.calls {
                let Some((_, callee)) = lookup_frame(&frames, call.callee) else {
                    return Ok(false);
                };
                if !callee.may_suspend {
                    let Some(bound) =
                        path_bound(callee.identity, &frames, &sizes, |f| !f.may_suspend)
                    else {
                        return Ok(false);
                    };
                    needed = needed.max(bound);
                }
            }
        }
    }
    Ok(needed <= backing.len() && backing.alignment() >= 1)
}

fn measure_frames<'a>(
    execution: &'a TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
) -> Result<
    Option<(
        &'a terminal_psi::TerminalTaskActivationDemand,
        Vec<(u64, &'a TerminalTaskFrame)>,
        Vec<(u64, u64)>,
    )>,
    TerminalInterpretError,
> {
    let demand = execution
        .program
        .catalogs
        .execution
        .task_activation_demands
        .iter()
        .find(|d| d.origin == TerminalActivationOrigin::Caller(selected))
        .ok_or(malformed())?;
    let geometry = ImageGeometry::for_execution(execution);
    let size = |value: TerminalTaskValueType| -> Option<u64> {
        Some(match value {
            TerminalTaskValueType::Unit => 0,
            TerminalTaskValueType::Structural(id) => match geometry.layout(id) {
                Ok((bytes, _)) => bytes,
                Err(_)
                    if execution
                        .program
                        .catalogs
                        .structural_type(id)
                        .is_some_and(|ty| {
                            matches!(
                                ty.shape,
                                terminal_psi::StructuralTypeShape::Opaque
                                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                            )
                        }) =>
                {
                    8
                }
                Err(_) => return None,
            },
            TerminalTaskValueType::Scalar(ScalarType::Boolean) => 1,
            TerminalTaskValueType::Scalar(ScalarType::Integer(ty)) => {
                u64::from(execution.closed_integer(ty).ok()?.bits()).div_ceil(8)
            }
            TerminalTaskValueType::Scalar(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => 4,
            TerminalTaskValueType::Scalar(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => 8,
            // The checked scalar stores a descriptor identity in this machine.
            TerminalTaskValueType::Scalar(ScalarType::Callable(_)) => 8,
        })
    };
    let bytes = |values: &[TerminalTaskResidentValue]| {
        values
            .iter()
            .try_fold(0u64, |n, v| n.checked_add(size(v.value_type)?))
    };
    let mut frames: Vec<(u64, &'a TerminalTaskFrame)> = Vec::with_capacity(demand.frames.len());
    let mut sizes: Vec<(u64, u64)> = Vec::with_capacity(demand.frames.len());
    for frame in &demand.frames {
        let Some(peak) = frame_bytes(frame, &bytes) else {
            return Ok(None);
        };
        match frames.binary_search_by_key(&frame.identity, |(id, _)| *id) {
            Ok(pos) => {
                frames[pos].1 = frame;
                sizes[pos].1 = peak;
            }
            Err(pos) => {
                frames.insert(pos, (frame.identity, frame));
                sizes.insert(pos, (frame.identity, peak));
            }
        }
    }
    Ok(Some((demand, frames, sizes)))
}

fn entry_prepare_bytes(
    execution: &TerminalExecution<'_>,
    machine_id: semantic_vocabulary::MachineId,
) -> Option<u64> {
    let machine = execution.program.verified_machine(machine_id).ok()?;
    let mut total = CONTROL_BYTES;
    for parameter in &machine.parameters {
        let width: u64 = match parameter.scalar_type {
            ScalarType::Boolean => 1,
            ScalarType::Integer(ty) => {
                u64::from(execution.closed_integer(ty).ok()?.bits()).div_ceil(8)
            }
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => 8,
            ScalarType::Callable(_) => 0,
        };
        total = total.checked_add(width)?;
    }
    Some(total)
}

fn frame_bytes(
    frame: &TerminalTaskFrame,
    bytes: &impl Fn(&[TerminalTaskResidentValue]) -> Option<u64>,
) -> Option<u64> {
    if !frame.unresolved_calls.is_empty() {
        return None;
    }
    let mut peak = CONTROL_BYTES;
    for state in &frame.states {
        let base = CONTROL_BYTES.checked_add(bytes(&state.resident)?)?;
        peak = peak.max(base);
        for args in &state.crossing_arguments {
            peak = peak.max(base.checked_add(bytes(args)?)?);
        }
    }
    Some(peak)
}

// Postorder without host recursion on an artifact-provided call graph. The
// local cost is incurred on each path; sibling calls can reuse the same bytes.
fn path_bound(
    root: u64,
    frames: &[(u64, &TerminalTaskFrame)],
    local: &[(u64, u64)],
    include: impl Fn(&TerminalTaskFrame) -> bool,
) -> Option<u64> {
    let (root_slot, _) = lookup_frame(frames, root)?;
    // 0 = unvisited, 1 = entering, 2 = finished
    let mut state = vec![0u8; frames.len()];
    let mut finished = vec![0u64; frames.len()];
    let mut pending = vec![(root_slot, false)];
    while let Some((slot, leaving)) = pending.pop() {
        if state[slot] == 2 {
            continue;
        }
        let (id, frame) = frames[slot];
        if !include(frame) {
            state[slot] = 2;
            finished[slot] = 0;
            continue;
        }
        if leaving {
            let child = frame.calls.iter().try_fold(0u64, |peak, call| {
                let (callee_slot, callee) = lookup_frame(frames, call.callee)?;
                if !include(callee) {
                    return Some(peak);
                }
                if state[callee_slot] != 2 {
                    return None;
                }
                Some(peak.max(finished[callee_slot]))
            })?;
            let local_bytes = local
                .binary_search_by_key(&id, |(key, _)| *key)
                .ok()
                .map(|pos| local[pos].1)?;
            finished[slot] = local_bytes.checked_add(child)?;
            state[slot] = 2;
        } else {
            if state[slot] == 1 {
                return None;
            }
            state[slot] = 1;
            pending.push((slot, true));
            for call in &frame.calls {
                let (callee_slot, callee) = lookup_frame(frames, call.callee)?;
                if include(callee) {
                    pending.push((callee_slot, false));
                }
            }
        }
    }
    (state[root_slot] == 2).then_some(finished[root_slot])
}

impl RetainedBacking {
    pub(super) fn put_position(
        &self,
        execution: &mut TerminalExecution<'_>,
        frame: usize,
        position: usize,
    ) -> Result<(), TerminalInterpretError> {
        let bytes = u64::try_from(position)
            .map_err(|_| malformed())?
            .to_le_bytes();
        self.write_storage(
            execution,
            frame.checked_mul(bytes.len()).ok_or(malformed())?,
            &bytes,
        )
    }

    pub(super) fn write_storage(
        &self,
        execution: &mut TerminalExecution<'_>,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        for (within, &byte) in bytes.iter().enumerate() {
            let index = offset.checked_add(within).ok_or(malformed())?;
            if u64::try_from(index).map_err(|_| malformed())? >= self.len() {
                return Err(malformed());
            }
            match self.binding() {
                RetainedDescriptor::Bytes(binding) => {
                    execution.write_retained_byte(binding, index, byte)?
                }
                RetainedDescriptor::Elements(view) => execution.write_element_view_scalar(
                    view,
                    index,
                    &[],
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, 8)
                            .map_err(|_| malformed())?,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    },
                )?,
            }
        }
        Ok(())
    }

    pub(super) fn position(
        &self,
        execution: &TerminalExecution<'_>,
        frame: usize,
    ) -> Result<usize, TerminalInterpretError> {
        let mut encoded = [0u8; 8];
        self.read_storage(
            execution,
            frame.checked_mul(encoded.len()).ok_or(malformed())?,
            &mut encoded,
        )?;
        usize::try_from(u64::from_le_bytes(encoded)).map_err(|_| malformed())
    }

    pub(super) fn read_storage(
        &self,
        execution: &TerminalExecution<'_>,
        offset: usize,
        bytes: &mut [u8],
    ) -> Result<(), TerminalInterpretError> {
        for (within, byte) in bytes.iter_mut().enumerate() {
            let index = offset.checked_add(within).ok_or(malformed())?;
            if u64::try_from(index).map_err(|_| malformed())? >= self.len() {
                return Err(malformed());
            }
            *byte = match self.binding() {
                RetainedDescriptor::Bytes(ByteSequenceBinding::MutableArray {
                    array,
                    offset,
                    ..
                }) => {
                    let offset = usize::try_from(*offset).map_err(|_| malformed())?;
                    execution.stored_byte_array_read(
                        array,
                        offset.checked_add(index).ok_or(malformed())?,
                    )?
                }
                RetainedDescriptor::Bytes(binding) => *execution
                    .exclusive_owner_bytes(binding)?
                    .0
                    .get(index)
                    .ok_or(malformed())?,
                RetainedDescriptor::Elements(view) => {
                    let ty = IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
                    let TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(value),
                        ..
                    } = execution.read_element_view_scalar(
                        view,
                        index,
                        &[],
                        ScalarType::Integer(ty),
                    )?
                    else {
                        return Err(malformed());
                    };
                    u8::try_from(value).map_err(|_| malformed())?
                }
            };
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{TerminalIdentityIndex, TerminalTaskFrameCall};

    fn frame(identity: u64, may_suspend: bool, calls: &[u64]) -> TerminalTaskFrame {
        TerminalTaskFrame {
            identity,
            machine_callable_identity: TerminalIdentityIndex(0),
            entry: TerminalIdentityIndex(1),
            may_suspend,
            states: Vec::new(),
            calls: calls
                .iter()
                .map(|id| TerminalTaskFrameCall { callee: *id })
                .collect(),
            unresolved_calls: Vec::new(),
        }
    }

    #[test]
    fn fixed_storage_covers_every_enterable_frame_and_reuses_space_for_siblings() {
        let frame_list = [
            frame(1, false, &[2, 3]),
            frame(2, false, &[4]),
            frame(3, false, &[4]),
            frame(4, false, &[]),
        ];
        let mut frames: Vec<_> = frame_list
            .iter()
            .map(|frame| (frame.identity, frame))
            .collect();
        let sizes = [(1, 8), (2, 32), (3, 64), (4, 16)];
        assert_eq!(path_bound(1, &frames, &sizes, |_| true), Some(88));
        let cyclic = frame(4, false, &[1]);
        frames[3] = (4, &cyclic);
        assert_eq!(path_bound(1, &frames, &sizes, |_| true), None);
        frames.pop();
        assert_eq!(path_bound(1, &frames, &sizes, |_| true), None);
    }

    #[test]
    fn split_storage_separates_suspending_retained_chain_from_non_suspending_execution_chain() {
        let frame_list = [
            frame(1, true, &[2, 3]),
            frame(2, true, &[]),
            frame(3, false, &[4]),
            frame(4, false, &[]),
        ];
        let frames: Vec<_> = frame_list
            .iter()
            .map(|frame| (frame.identity, frame))
            .collect();
        let sizes = [(1, 16), (2, 24), (3, 128), (4, 64)];
        assert_eq!(path_bound(1, &frames, &sizes, |_| true), Some(208));
        assert_eq!(
            path_bound(1, &frames, &sizes, |frame| frame.may_suspend),
            Some(40)
        );
        assert_eq!(
            path_bound(3, &frames, &sizes, |frame| !frame.may_suspend),
            Some(192)
        );
    }
}
