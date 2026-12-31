// We bound worst-case frame byte demand for `Fixed` and `Split` activations and
// read/write frame control words inside the caller's retained byte backing.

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

const STATE_UNVISITED: u8 = 0;
const STATE_ENTERING: u8 = 1;
const STATE_FINISHED: u8 = 2;

/// Dense/sorted lookup table over a demand's frames and their measured local byte peaks.
struct FrameTable<'a> {
    ids: Vec<u64>, // Strictly increasing frame identities after last-wins dedup.
    frames: Vec<&'a TerminalTaskFrame>,
    sizes: Vec<u64>, // Peak bytes per frame (control word + max resident/crossing locals).
    dense_base: u64, // Lowest frame ID when `dense_slots` is populated; 0 otherwise.
    dense_slots: Vec<u32>, // Direct `id - dense_base -> slot` table (`u32::MAX` = absent); empty if sparse.
}

impl<'a> FrameTable<'a> {
    fn from_frames(
        raw_frames: impl IntoIterator<Item = &'a TerminalTaskFrame>,
        mut measure: impl FnMut(&'a TerminalTaskFrame) -> Option<u64>,
    ) -> Option<Self> {
        let mut indexed: Vec<(u64, usize, &'a TerminalTaskFrame, u64)> = Vec::new();
        for (ordinal, frame) in raw_frames.into_iter().enumerate() {
            let peak = measure(frame)?;
            indexed.push((frame.identity, ordinal, frame, peak));
        }
        // Match `BTreeMap::from_iter` last-wins semantics for duplicate identities.
        if !indexed.is_sorted_by_key(|&(id, ordinal, _, _)| (id, ordinal)) {
            indexed.sort_unstable_by_key(|&(id, ordinal, _, _)| (id, ordinal));
        }
        let mut ids = Vec::with_capacity(indexed.len());
        let mut frames = Vec::with_capacity(indexed.len());
        let mut sizes = Vec::with_capacity(indexed.len());
        let mut entry_index = 0;
        while entry_index < indexed.len() {
            let id = indexed[entry_index].0;
            let mut last_frame = indexed[entry_index].2;
            let mut last_peak = indexed[entry_index].3;
            entry_index += 1;
            while entry_index < indexed.len() && indexed[entry_index].0 == id {
                last_frame = indexed[entry_index].2;
                last_peak = indexed[entry_index].3;
                entry_index += 1;
            }
            ids.push(id);
            frames.push(last_frame);
            sizes.push(last_peak);
        }
        let (dense_base, dense_slots) = build_dense_slots(&ids);
        Some(Self {
            ids,
            frames,
            sizes,
            dense_base,
            dense_slots,
        })
    }

    fn len(&self) -> usize {
        self.frames.len()
    }

    fn slot(&self, id: u64) -> Option<usize> {
        if !self.dense_slots.is_empty() {
            let offset = id.checked_sub(self.dense_base)?;
            let slot_index = usize::try_from(offset).ok()?;
            let slot = *self.dense_slots.get(slot_index)?;
            return (slot != u32::MAX).then_some(slot as usize);
        }
        let first = *self.ids.first()?;
        if id < first {
            return None;
        }
        if id == first {
            return Some(0);
        }
        let last_index = self.ids.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = self.ids[last_index];
        if id > last {
            return None;
        }
        if id == last {
            return Some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        self.ids[1..last_index]
            .binary_search(&id)
            .ok()
            .map(|offset| offset + 1)
    }

    fn frame_at(&self, slot: usize) -> &'a TerminalTaskFrame {
        self.frames[slot]
    }
}

// Only allocate a direct-index table when the ID span is at most 4x the entry
// count (minimum 64); sparse IDs fall back to binary search in `FrameTable::slot`.
fn build_dense_slots(sorted_ids: &[u64]) -> (u64, Vec<u32>) {
    let (Some(&first), Some(&last)) = (sorted_ids.first(), sorted_ids.last()) else {
        return (0, Vec::new());
    };
    let span = last.saturating_sub(first);
    let limit = (sorted_ids.len() as u64).saturating_mul(4).max(64);
    let Ok(table_len) = usize::try_from(span.saturating_add(1)) else {
        return (0, Vec::new());
    };
    if span >= limit || sorted_ids.len() >= u32::MAX as usize {
        return (0, Vec::new());
    }
    let mut slots = vec![u32::MAX; table_len];
    for (slot, &id) in sorted_ids.iter().enumerate() {
        slots[(id - first) as usize] = slot as u32;
    }
    (first, slots)
}

/// Reusable postorder DFS state for flat indexed frame bounds.
struct BoundWorkspace {
    states: Vec<u8>, // Per-slot DFS color (`STATE_UNVISITED` / `STATE_ENTERING` / `STATE_FINISHED`).
    bounds: Vec<u64>, // Memoized max path byte bound for each `STATE_FINISHED` slot.
    pending: Vec<(usize, bool)>, // Explicit DFS stack of `(slot, leaving)` to avoid host recursion.
}

impl BoundWorkspace {
    fn new(frame_count: usize) -> Self {
        Self {
            states: vec![STATE_UNVISITED; frame_count],
            bounds: vec![0; frame_count],
            pending: Vec::new(),
        }
    }

    fn path_bound(
        &mut self,
        root: u64,
        table: &FrameTable<'_>,
        include: impl Fn(&TerminalTaskFrame) -> bool,
    ) -> Option<u64> {
        let root_slot = table.slot(root)?;
        if self.states[root_slot] == STATE_FINISHED {
            return Some(self.bounds[root_slot]);
        }
        self.pending.clear();
        self.pending.push((root_slot, false));
        while let Some((slot, leaving)) = self.pending.pop() {
            if self.states[slot] == STATE_FINISHED {
                continue;
            }
            let frame = table.frame_at(slot);
            if !include(frame) {
                self.states[slot] = STATE_FINISHED;
                self.bounds[slot] = 0;
                continue;
            }
            if leaving {
                let mut child = 0u64;
                for call in &frame.calls {
                    let callee_slot = table.slot(call.callee)?;
                    if !include(table.frame_at(callee_slot)) {
                        continue;
                    }
                    if self.states[callee_slot] != STATE_FINISHED {
                        return None;
                    }
                    child = child.max(self.bounds[callee_slot]);
                }
                self.bounds[slot] = table.sizes[slot].checked_add(child)?;
                self.states[slot] = STATE_FINISHED;
            } else {
                if self.states[slot] == STATE_ENTERING {
                    return None;
                }
                self.states[slot] = STATE_ENTERING;
                self.pending.push((slot, true));
                for call in &frame.calls {
                    let callee_slot = table.slot(call.callee)?;
                    if include(table.frame_at(callee_slot)) {
                        self.pending.push((callee_slot, false));
                    }
                }
            }
        }
        (self.states[root_slot] == STATE_FINISHED).then_some(self.bounds[root_slot])
    }
}

pub(super) fn supports(
    execution: &TerminalExecution<'_>,
    selected: TerminalPreparedActivationEntry,
    backing: &RetainedBacking,
) -> Result<bool, TerminalInterpretError> {
    let Some((demand, table)) = measure_frames(execution, selected)? else {
        return Ok(false);
    };
    let needed = match selected.storage {
        TerminalActivationStorage::Fixed => path_bound(demand.root_frame, &table, |_| true),
        TerminalActivationStorage::Split => {
            let root_slot = table.slot(demand.root_frame).ok_or(malformed())?;
            if table.frame_at(root_slot).may_suspend {
                path_bound(demand.root_frame, &table, |frame| frame.may_suspend)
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
    let Some((demand, table)) = measure_frames(execution, selected)? else {
        return Ok(false);
    };
    let root_slot = table.slot(demand.root_frame).ok_or(malformed())?;
    let mut workspace = BoundWorkspace::new(table.len());
    let mut needed = 0u64;
    if !table.frame_at(root_slot).may_suspend {
        let Some(bound) =
            workspace.path_bound(demand.root_frame, &table, |frame| !frame.may_suspend)
        else {
            return Ok(false);
        };
        needed = needed.max(bound);
    } else {
        for &frame in &table.frames {
            if !frame.may_suspend {
                continue;
            }
            for call in &frame.calls {
                let Some(callee_slot) = table.slot(call.callee) else {
                    return Ok(false);
                };
                let callee = table.frame_at(callee_slot);
                if !callee.may_suspend {
                    let Some(bound) = workspace
                        .path_bound(callee.identity, &table, |candidate| !candidate.may_suspend)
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
        FrameTable<'a>,
    )>,
    TerminalInterpretError,
> {
    let demand = execution
        .program
        .catalogs
        .execution
        .task_activation_demands
        .iter()
        .find(|candidate| candidate.origin == TerminalActivationOrigin::Caller(selected))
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
            TerminalTaskValueType::Scalar(ScalarType::UnsizedBoolean) => 1,
            TerminalTaskValueType::Scalar(ScalarType::BooleanBits(width)) => {
                u64::from(width.bytes())
            }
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
        values.iter().try_fold(0u64, |total_bytes, resident| {
            total_bytes.checked_add(size(resident.value_type)?)
        })
    };
    let Some(table) = FrameTable::from_frames(&demand.frames, |frame| frame_bytes(frame, &bytes))
    else {
        return Ok(None);
    };
    Ok(Some((demand, table)))
}

fn entry_prepare_bytes(
    execution: &TerminalExecution<'_>,
    machine_id: semantic_vocabulary::MachineId,
) -> Option<u64> {
    let machine = execution.program.verified_machine(machine_id).ok()?;
    let mut total = CONTROL_BYTES;
    for parameter in &machine.parameters {
        let width: u64 = match parameter.scalar_type {
            ScalarType::UnsizedBoolean => 1,
            ScalarType::BooleanBits(width) => u64::from(width.bytes()),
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
        for arguments in &state.crossing_arguments {
            peak = peak.max(base.checked_add(bytes(arguments)?)?);
        }
    }
    Some(peak)
}

// Postorder without host recursion on an artifact-provided call graph. The
// local cost is incurred on each path; sibling calls can reuse the same bytes.
fn path_bound(
    root: u64,
    table: &FrameTable<'_>,
    include: impl Fn(&TerminalTaskFrame) -> bool,
) -> Option<u64> {
    let mut workspace = BoundWorkspace::new(table.len());
    workspace.path_bound(root, table, include)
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
                    let integer_type =
                        IntegerType::new(IntegerSign::Unsigned, 8).map_err(|_| malformed())?;
                    let TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(value),
                        ..
                    } = execution.read_element_view_scalar(
                        view,
                        index,
                        &[],
                        ScalarType::Integer(integer_type),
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
        let size_for = |f: &TerminalTaskFrame| match f.identity {
            1 => Some(8),
            2 => Some(32),
            3 => Some(64),
            4 => Some(16),
            _ => None,
        };
        let table = FrameTable::from_frames(&frame_list, size_for).unwrap();
        assert_eq!(path_bound(1, &table, |_| true), Some(88));
        let cyclic_list = [
            frame(1, false, &[2, 3]),
            frame(2, false, &[4]),
            frame(3, false, &[4]),
            frame(4, false, &[1]),
        ];
        let cyclic_table = FrameTable::from_frames(&cyclic_list, size_for).unwrap();
        assert_eq!(path_bound(1, &cyclic_table, |_| true), None);
        let missing_table = FrameTable::from_frames(&frame_list[..3], size_for).unwrap();
        assert_eq!(path_bound(1, &missing_table, |_| true), None);
    }

    #[test]
    fn split_storage_separates_suspending_retained_chain_from_non_suspending_execution_chain() {
        let frame_list = [
            frame(1, true, &[2, 3]),
            frame(2, true, &[]),
            frame(3, false, &[4]),
            frame(4, false, &[]),
        ];
        let size_for = |f: &TerminalTaskFrame| match f.identity {
            1 => Some(16),
            2 => Some(24),
            3 => Some(128),
            4 => Some(64),
            _ => None,
        };
        let table = FrameTable::from_frames(&frame_list, size_for).unwrap();
        assert_eq!(path_bound(1, &table, |_| true), Some(208));
        assert_eq!(path_bound(1, &table, |frame| frame.may_suspend), Some(40));
        assert_eq!(path_bound(3, &table, |frame| !frame.may_suspend), Some(192));
    }

    #[test]
    fn sparse_ids_and_shared_workspace_match_direct_bounds() {
        let frame_list = [
            frame(10_000, true, &[20_000, 30_000]),
            frame(20_000, false, &[40_000]),
            frame(30_000, false, &[40_000]),
            frame(40_000, false, &[]),
        ];
        let size_for = |f: &TerminalTaskFrame| match f.identity {
            10_000 => Some(16),
            20_000 => Some(32),
            30_000 => Some(80),
            40_000 => Some(24),
            _ => None,
        };
        let table = FrameTable::from_frames(&frame_list, size_for).unwrap();
        assert!(table.dense_slots.is_empty());
        let mut workspace = BoundWorkspace::new(table.len());
        assert_eq!(
            workspace.path_bound(20_000, &table, |f| !f.may_suspend),
            Some(56)
        );
        assert_eq!(
            workspace.path_bound(30_000, &table, |f| !f.may_suspend),
            Some(104)
        );
    }
}
