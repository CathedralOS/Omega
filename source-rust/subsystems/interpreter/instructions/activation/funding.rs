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
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{
    TerminalActivationOrigin, TerminalActivationStorage, TerminalPreparedActivationEntry,
    TerminalTaskFrame, TerminalTaskResidentValue, TerminalTaskValueType,
};

// Each frame carries its saved instruction position even when it has no locals.
const CONTROL_BYTES: u64 = 8;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct ActivationDemand {
    pub(super) retained_bytes: u64,
    pub(super) execution_bytes: u64,
}

pub(super) fn check_executor_supports_plan(
    execution: &TerminalExecution<'_>,
    storage: TerminalActivationStorage,
) -> Result<(), TerminalInterpretError> {
    if execution.supported_activation_storage.supports(storage) {
        return Ok(());
    }
    Err(TerminalInterpretError::UnsupportedSemanticVariant(
        match storage {
            TerminalActivationStorage::Split => {
                "activation storage plan Split has no realization in this executor; Fixed is never substituted"
            }
            TerminalActivationStorage::Fixed => {
                "activation storage plan Fixed has no realization in this executor; Split is never substituted"
            }
        },
    ))
}

pub(super) fn activation_demand(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
) -> Result<Option<ActivationDemand>, TerminalInterpretError> {
    check_executor_supports_plan(execution, selected.storage)?;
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
            TerminalTaskValueType::Structural(id) => geometry.layout(id).ok()?.0,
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
    let frames: BTreeMap<_, _> = demand
        .frames
        .iter()
        .map(|frame| (frame.identity, frame))
        .collect();
    let mut sizes = BTreeMap::new();
    for frame in &demand.frames {
        let Some(peak) = frame_bytes(frame, &bytes) else {
            return Ok(None);
        };
        sizes.insert(frame.identity, peak);
    }
    Ok(compute_storage_demand(
        demand.root_frame,
        selected.storage,
        &frames,
        &sizes,
    ))
}

pub(super) fn supports(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
    backing: &RetainedBacking,
) -> Result<bool, TerminalInterpretError> {
    let Some(demand) = activation_demand(execution, selected)? else {
        return Ok(false);
    };
    Ok(demand.retained_bytes <= backing.len() && backing.alignment() >= 1)
}

pub(super) fn supports_execution(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
    backing: &RetainedBacking,
) -> Result<bool, TerminalInterpretError> {
    let Some(demand) = activation_demand(execution, selected)? else {
        return Ok(false);
    };
    Ok(demand.execution_bytes <= backing.len() && backing.alignment() >= 1)
}

fn compute_storage_demand(
    root: u64,
    storage: TerminalActivationStorage,
    frames: &BTreeMap<u64, &TerminalTaskFrame>,
    sizes: &BTreeMap<u64, u64>,
) -> Option<ActivationDemand> {
    // Verify call graph acyclicity, completeness, and non-suspending monotonicity
    // across every reachable frame before separating retained vs execution demand.
    let full = path_bound(root, frames, sizes, false)?;
    for frame in frames.values() {
        for call in &frame.calls {
            let callee = frames.get(&call.callee)?;
            if !frame.may_suspend && callee.may_suspend {
                return None;
            }
        }
    }
    match storage {
        TerminalActivationStorage::Fixed => Some(ActivationDemand {
            retained_bytes: full,
            execution_bytes: 0,
        }),
        TerminalActivationStorage::Split => {
            let root_frame = frames.get(&root)?;
            if !root_frame.may_suspend {
                // Before the first step, `prepare` saves only the entry frame's
                // control word and entry arguments in retained backing. Deeper
                // non-parking callees never reserve per-activation retained bytes.
                let retained_bytes = *sizes.get(&root)?;
                return Some(ActivationDemand {
                    retained_bytes,
                    execution_bytes: full,
                });
            }
            let retained_bytes = path_bound(root, frames, sizes, true)?;
            let mut execution_bytes = 0u64;
            for frame in frames.values().filter(|f| f.may_suspend) {
                for call in &frame.calls {
                    let callee = frames.get(&call.callee)?;
                    if !callee.may_suspend {
                        let child = path_bound(call.callee, frames, sizes, false)?;
                        execution_bytes = execution_bytes.max(child);
                    }
                }
            }
            Some(ActivationDemand {
                retained_bytes,
                execution_bytes,
            })
        }
    }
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
// When `suspending_only` is true, only edges into `may_suspend` callees are
// traversed (conservative retained demand under `Split`).
fn path_bound(
    root: u64,
    frames: &BTreeMap<u64, &TerminalTaskFrame>,
    local: &BTreeMap<u64, u64>,
    suspending_only: bool,
) -> Option<u64> {
    let mut entering = BTreeSet::new();
    let mut finished = BTreeMap::new();
    let mut pending = vec![(root, false)];
    while let Some((id, leaving)) = pending.pop() {
        if finished.contains_key(&id) {
            continue;
        }
        let frame = frames.get(&id)?;
        if leaving {
            let child = frame.calls.iter().try_fold(0u64, |peak, call| {
                let callee = frames.get(&call.callee)?;
                if suspending_only && !callee.may_suspend {
                    return Some(peak);
                }
                Some(peak.max(*finished.get(&call.callee)?))
            })?;
            finished.insert(id, local.get(&id)?.checked_add(child)?);
            entering.remove(&id);
        } else {
            if !entering.insert(id) {
                return None;
            }
            pending.push((id, true));
            for call in &frame.calls {
                let callee = frames.get(&call.callee)?;
                if suspending_only && !callee.may_suspend {
                    continue;
                }
                pending.push((call.callee, false));
            }
        }
    }
    finished.get(&root).copied()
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
        let frames = frame_list
            .iter()
            .map(|frame| (frame.identity, frame))
            .collect();
        let sizes = BTreeMap::from([(1, 8), (2, 32), (3, 64), (4, 16)]);
        assert_eq!(path_bound(1, &frames, &sizes, false), Some(88));
        let cyclic = frame(4, false, &[1]);
        let mut frames = frames;
        frames.insert(4, &cyclic);
        assert_eq!(path_bound(1, &frames, &sizes, false), None);
        frames.remove(&4);
        assert_eq!(path_bound(1, &frames, &sizes, false), None);
    }

    #[test]
    fn split_storage_separates_retained_parking_frames_from_deep_non_parking_calls() {
        // Root (1, parking, 16B) calls parking child (2, 24B) and deep non-parking
        // chain (3 -> 4 -> 5, 32B + 48B + 64B = 144B).
        let frame_list = [
            frame(1, true, &[2, 3]),
            frame(2, true, &[]),
            frame(3, false, &[4]),
            frame(4, false, &[5]),
            frame(5, false, &[]),
        ];
        let frames = frame_list
            .iter()
            .map(|frame| (frame.identity, frame))
            .collect();
        let sizes = BTreeMap::from([(1, 16), (2, 24), (3, 32), (4, 48), (5, 64)]);

        let fixed = compute_storage_demand(1, TerminalActivationStorage::Fixed, &frames, &sizes)
            .expect("fixed demand");
        assert_eq!(fixed.retained_bytes, 160);
        assert_eq!(fixed.execution_bytes, 0);

        let split = compute_storage_demand(1, TerminalActivationStorage::Split, &frames, &sizes)
            .expect("split demand");
        // Only parking-capable frames (1 -> 2 = 40B) stay in per-activation retained
        // backing; the deep non-parking chain (144B) moves to execution backing.
        assert_eq!(split.retained_bytes, 40);
        assert_eq!(split.execution_bytes, 144);

        // Monotonicity: a non-parking frame calling a parking frame must be rejected.
        let invalid_edge = frame(5, false, &[2]);
        let mut bad_frames = frames;
        bad_frames.insert(5, &invalid_edge);
        assert_eq!(
            compute_storage_demand(1, TerminalActivationStorage::Split, &bad_frames, &sizes),
            None
        );
    }
}
