// Collects the transitive native CPU register and architectural state footprint of a sealed
// object body starting from its entry function, used by `callable_entry_transport` to build
// and verify entry bridges.

#[cfg(test)]
use installation_admission::cpu::{
    Error as CpuError, authenticated_callable_cpu_targets, check_mask_operation,
};
use installation_admission::cpu::{Footprint, callable_cpu_targets, is_call};

use calling_conventions::{
    MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
};
use machine_code::{
    ResolvedBranchEvidence, SelectedFormInternalMachineFixupKind,
    placed_body::PlacedInstructionEffects,
};
use register_model::RegisterUnitKind;
use selected_instructions::{MachineAlternativeFamily, SelectedInstructionId};

use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeBodyCpuState(installation_admission::cpu::BodyCpuEffects);

impl NativeBodyCpuState {
    pub fn observations(&self) -> &installation_admission::cpu::BodyCpuEffects {
        &self.0
    }

    pub fn effects(&self) -> &StateEffectsEvidence {
        self.0.effects()
    }
    pub fn generated_effects(&self) -> &StateEffectsEvidence {
        self.0.generated_effects()
    }
    pub fn floating_control(&self) -> bool {
        self.0.floating_control()
    }
    pub fn require_without_floating_state(&self) -> Result<(), Error> {
        self.0.require_without_floating_state().map_err(Into::into)
    }
    pub(super) fn into_effects(self) -> StateEffectsEvidence {
        self.0.into_effects()
    }
}

pub(super) fn collect(
    body: &ObjectArtifact,
    preemption: Preemption,
) -> Result<NativeBodyCpuState, Error> {
    collect_from(body, body.entry, preemption)
}

pub(super) fn collect_from(
    body: &ObjectArtifact,
    entry: MachineId,
    preemption: Preemption,
) -> Result<NativeBodyCpuState, Error> {
    let source = body.emission_input.readback();
    let callable_invocations = crate::callable_calls::prepare_with(
        body.call_origins(),
        &body.physical_facts().contracts,
        entry,
    )
    .map_err(|reason| {
        Error::PhysicalEntry(
            diagnostics::Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
        )
    })?;
    let model = source.physical().model();
    let origins = &body.emission_input.emission_facts().physical.cpu;
    let encoded_rows = index_encoded_rows(
        origins.instruction_roster.iter().copied(),
        &source.instruction_effects,
    )?;
    let call_effects = direct_call_effects(body.target.architecture)?;
    let mut footprint = Footprint::default();
    let mut generated_effects = StateEffectsEvidence::new(
        RegisterSet::default(),
        RegisterSet::default(),
        MachineStateSet::empty(),
        MachineStateSet::empty(),
    );
    let mut visited = arena::IdSet::<MachineId>::default();
    let mut pending = Vec::with_capacity(1 + callable_invocations.roots.len());
    pending.push(entry);
    pending.extend(callable_invocations.roots.iter().copied());
    let protocols = &source.protocol;
    let protocols_sorted = protocols.functions.is_sorted_by_key(|frame| frame.machine);
    let frames_sorted = source
        .frame
        .functions
        .is_sorted_by_key(|frame| frame.machine);
    let mut foreign_call_plans = None;
    let mut frame_floating_control = false;
    let mut opaque_control = false;
    while let Some(machine) = pending.pop() {
        if !visited.insert(machine) {
            continue;
        }
        let function = source
            .layout
            .function(machine)
            .ok_or(Error::Mismatch("interrupt callee lacks final native body"))?;
        let origin = origins.function(machine).ok_or(Error::Mismatch(
            "interrupt callee lacks physical CPU origins",
        ))?;
        let frame = find_machine_entry(&protocols.functions, protocols_sorted, machine, |frame| {
            frame.machine
        })
        .ok_or(Error::Mismatch(
            "entry callee lacks its actual frame protocol",
        ))?;
        let frame_layout =
            find_machine_entry(&source.frame.functions, frames_sorted, machine, |frame| {
                frame.machine
            })
            .ok_or(Error::Mismatch(
                "entry callee lacks its actual frame layout",
            ))?;
        for restore in &frame_layout.unwind.restores {
            let view = model
                .view(restore.view)
                .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
            for unit in view.units.iter().chain(&view.write_units) {
                let unit = model
                    .unit(*unit)
                    .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
            }
        }
        for span in [frame.prologue, frame.epilogue] {
            let bytes = span.bytes(&protocols.bytes).ok_or(Error::Mismatch(
                "entry frame protocol has a stale byte span",
            ))?;
            let decoded = match body.target.architecture {
                target::Architecture::X86_64 => target_x86_64::decode_x86_64_generated_entry(bytes, None),
                target::Architecture::Aarch64 => target_aarch64::decode_aarch64_generated_entry(bytes, None),
                target::Architecture::Riscv64 | target::Architecture::Alpha | target::Architecture::Wasm32 | target::Architecture::Wasm64 => {
                    return Err(Error::Unsupported("target has no generated machine entry"));
                }
            }.map_err(|reason| Error::NativeEntryBridge(physical_recipes::native_entry_bridge::NativeEntryBridgeError::GeneratedEntryEffects(reason)))?;
            generated_effects = generated_effects.compose(&decoded.effects);
        }
        if preemption == Preemption::Masked && !origin.unmasks_interrupts.is_empty() {
            return Err(Error::Unsupported(
                "masked interrupt handler can enable nested interrupts",
            ));
        }
        let mut encoded_cursor = encoded_rows.machine_start(machine);
        for row in function.blocks.iter().flat_map(|block| &block.instructions) {
            if let Some(fixup) = row.internal_machine_fixup() {
                if !matches!((body.target.architecture, fixup.kind),
                    (target::Architecture::X86_64, SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1)
                    | (target::Architecture::Aarch64, SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1)) {
                    return Err(Error::Unsupported("entry internal call has another target transport"));
                }
                generated_effects = generated_effects.compose(&call_effects);
                pending.push(fixup.callee);
                continue;
            }
            if let Some(branch) = &row.branch {
                let effects = match branch.as_ref() {
                    ResolvedBranchEvidence::Conditional(branch) => {
                        for view in &branch.decoded_register_reads {
                            footprint.read_view(model, *view)?;
                        }
                        &branch.decoded_effects
                    }
                    ResolvedBranchEvidence::Jump(branch) => &branch.decoded_effects,
                };
                footprint.effects(model, effects)?;
                continue;
            }
            let encoded = encoded_rows
                .get_with_cursor(&mut encoded_cursor, machine, row.instruction)
                .and_then(PlacedInstructionEffects::footprint)
                .ok_or(Error::Mismatch(
                    "interrupt instruction lacks retained encoded effects",
                ))?;
            if is_call(encoded.encoded.control) {
                let mut targets = origin
                    .indirect_calls
                    .iter()
                    .filter(|(instruction, _)| *instruction == row.instruction);
                let target = targets.next().map(|(_, target)| *target);
                if targets.next().is_some() {
                    return Err(Error::Mismatch("native call has ambiguous physical source"));
                }
                if matches!(
                    target,
                    Some(selected_instructions::SelectedCallTarget::Callable { .. })
                ) {
                    let calls = body
                        .call_origins()
                        .function(machine)
                        .ok_or(Error::Mismatch(
                            "callable CPU footprint lost its physical caller",
                        ))?;
                    let mut matching = calls
                        .calls
                        .iter()
                        .filter(|call| call.instruction == row.instruction);
                    let call = matching.next().ok_or(Error::Mismatch(
                        "callable CPU footprint lost its selected call contract",
                    ))?;
                    if matching.next().is_some()
                        || call
                            .occurrence
                            .as_ref()
                            .is_none_or(|occurrence| occurrence.target != target)
                    {
                        return Err(Error::Mismatch(
                            "callable CPU footprint lost its selected call contract",
                        ));
                    }
                    if let Some(callees) = callable_cpu_targets(
                        &body.physical_facts().contracts,
                        callable_invocations,
                        machine,
                        call.owner,
                        call.call.target,
                    )? {
                        pending.extend(callees.iter().copied());
                    }
                    footprint.decoded(model, encoded)?;
                    continue;
                }
                let call = match foreign_call_plans
                    .get_or_insert_with(|| {
                        UniqueKeyLookup::new(&body.foreign_call_plans().calls, |call| {
                            (call.machine, call.record.instruction)
                        })
                    })
                    .find_unique((machine, row.instruction))
                {
                    Ok(call) => &call.record,
                    Err(UniqueKeyLookupError::Missing) => {
                        return Err(Error::Unsupported(
                            "interrupt indirect call lacks admitted provider state",
                        ));
                    }
                    Err(UniqueKeyLookupError::Ambiguous) => {
                        return Err(Error::Mismatch(
                            "interrupt indirect call has ambiguous physical source",
                        ));
                    }
                };
                if !call.call.callbacks.is_empty() {
                    return Err(Error::Unsupported(
                        "interrupt provider callback closure has no retained state footprint",
                    ));
                }
                if preemption == Preemption::Masked
                    && call.call.binding.boundary_entry_plan.state.preemption != Preemption::Masked
                {
                    return Err(Error::Unsupported(
                        "opaque interrupt callee does not promise masked execution",
                    ));
                }
                let ceiling = call
                    .call
                    .binding
                    .boundary_entry_plan
                    .state
                    .permitted_transitive_use;
                opaque_control |= !ceiling
                    .intersection(MachineStateSet::new([
                        MachineState::ControlState,
                        MachineState::ExtendedState,
                    ]))
                    .is_empty();
                footprint.add_states(ceiling, ceiling);
            }
            footprint.decoded(model, encoded)?;
            // Subset dispatch over the 600+ variant ISA `MachineAlternativeFamily` catalog for
            // control/segment/FX/MSR families whose architectural state extends beyond `footprint.decoded`.
            #[allow(clippy::wildcard_enum_match_arm)]
            match row.alternative.family {
                MachineAlternativeFamily::CodeSegmentReload
                | MachineAlternativeFamily::DataSegmentReload => {
                    footprint.state(MachineState::ControlState);
                    footprint.state(MachineState::SegmentState);
                    footprint.clobber(MachineState::SegmentState);
                }
                MachineAlternativeFamily::FxStateSave => {
                    footprint.state(MachineState::VectorRegisters);
                    footprint.state(MachineState::ExtendedState);
                    footprint.state(MachineState::ControlState);
                }
                MachineAlternativeFamily::FxStateRestore => {
                    footprint.state(MachineState::VectorRegisters);
                    footprint.clobber(MachineState::VectorRegisters);
                    footprint.state(MachineState::ExtendedState);
                    footprint.clobber(MachineState::ExtendedState);
                    footprint.state(MachineState::ControlState);
                    footprint.clobber(MachineState::ControlState);
                }
                MachineAlternativeFamily::PrivilegeInterruptReturn
                | MachineAlternativeFamily::PrivilegeInterruptReturnFullContext
                | MachineAlternativeFamily::PrivilegeSystemReturn
                | MachineAlternativeFamily::PrivilegeSystemReturnFullContext => {
                    for state in [
                        MachineState::ControlState,
                        MachineState::SegmentState,
                        MachineState::Flags,
                        MachineState::InstructionPointer,
                        MachineState::StackPointer,
                    ] {
                        footprint.state(state);
                        footprint.clobber(state);
                    }
                }
                MachineAlternativeFamily::SegmentSelectorRead => {
                    footprint.state(MachineState::SegmentState);
                }
                MachineAlternativeFamily::ControlRegisterRead
                | MachineAlternativeFamily::GlobalDescriptorTableLoad
                | MachineAlternativeFamily::GlobalDescriptorTableStore
                | MachineAlternativeFamily::TaskRegisterActivate
                | MachineAlternativeFamily::InstalledInterruptCpuCheck
                | MachineAlternativeFamily::InstalledInterruptTaskCommit
                | MachineAlternativeFamily::InstalledInterruptTablePublication
                | MachineAlternativeFamily::TaskRegisterRead
                | MachineAlternativeFamily::ControlRegisterWrite => {
                    footprint.state(MachineState::ControlState);
                    if matches!(
                        row.alternative.family,
                        MachineAlternativeFamily::GlobalDescriptorTableLoad
                            | MachineAlternativeFamily::TaskRegisterActivate
                            | MachineAlternativeFamily::InstalledInterruptTaskCommit
                            | MachineAlternativeFamily::InstalledInterruptTablePublication
                            | MachineAlternativeFamily::ControlRegisterWrite
                    ) {
                        footprint.clobber(MachineState::ControlState);
                    }
                }
                MachineAlternativeFamily::ModelSpecificRead
                | MachineAlternativeFamily::ModelSpecificWrite => {
                    if body.target.architecture != target::Architecture::X86_64 {
                        return Err(Error::Unsupported(
                            "MSR architectural state requires x86-64",
                        ));
                    }
                    let access =
                        if row.alternative.family == MachineAlternativeFamily::ModelSpecificRead {
                            machine_code::cpu_origins::ModelSpecificAccess::Read
                        } else {
                            machine_code::cpu_origins::ModelSpecificAccess::Write
                        };
                    let mut registers = origin
                        .model_specific_registers
                        .iter()
                        .filter(|query| query.instruction == row.instruction);
                    let query = registers.next().ok_or(Error::Mismatch(
                        "MSR row has no function-local physical source",
                    ))?;
                    if registers.next().is_some() || query.access != access {
                        return Err(Error::Mismatch("MSR row and selected operation disagree"));
                    }
                    let expected = match access {
                        machine_code::cpu_origins::ModelSpecificAccess::Read => {
                            selected_instructions::RegisterOperation::ModelSpecificRead
                        }
                        machine_code::cpu_origins::ModelSpecificAccess::Write => {
                            selected_instructions::RegisterOperation::ModelSpecificWrite
                        }
                    };
                    let selector = query
                        .selector
                        .as_ref()
                        .map_err(|detail| Error::PhysicalSourceObservation(detail.clone()))?
                        .and_then(|value| u32::try_from(value).ok());
                    let architectural =
                        target_x86_64::x86_64_model_specific_register_state(expected, selector)
                            .map_err(Error::Unsupported)?;
                    footprint.add_states(
                        architectural.machine_state(),
                        architectural.clobbered_state(),
                    );
                }
                _ => {}
            }
        }
    }
    let effects = footprint.finish(model)?.with_generated_effects(
        generated_effects,
        frame_floating_control,
        opaque_control,
    );
    Ok(NativeBodyCpuState(effects))
}

// Indexes `PlacedInstructionEffects` by `(MachineId, SelectedInstructionId)` without
// allocating when the input slice is already strictly sorted, and uses a rolling cursor so
// sequential instruction walks avoid binary search.
enum EncodedRowsIndex<'a> {
    Direct(&'a [PlacedInstructionEffects]),
    Sorted(Vec<&'a PlacedInstructionEffects>),
}

impl<'a> EncodedRowsIndex<'a> {
    fn machine_start(&self, machine: MachineId) -> usize {
        match self {
            Self::Direct(rows) => rows.partition_point(|row| row.machine < machine),
            Self::Sorted(rows) => rows.partition_point(|row| row.machine < machine),
        }
    }

    fn row_at(&self, index: usize) -> Option<&'a PlacedInstructionEffects> {
        match self {
            Self::Direct(rows) => rows.get(index),
            Self::Sorted(rows) => rows.get(index).copied(),
        }
    }

    fn find_position(
        &self,
        machine: MachineId,
        instruction: SelectedInstructionId,
    ) -> Option<usize> {
        let key = (machine, instruction);
        match self {
            Self::Direct(rows) => rows
                .binary_search_by_key(&key, |row| (row.machine, row.instruction))
                .ok(),
            Self::Sorted(rows) => rows
                .binary_search_by_key(&key, |row| (row.machine, row.instruction))
                .ok(),
        }
    }

    // Sequential block walks hit `cursor` or `cursor + 1` (when a fixup or branch was skipped)
    // almost every time; we only fall back to binary search on out-of-order jumps.
    fn get_with_cursor(
        &self,
        cursor: &mut usize,
        machine: MachineId,
        instruction: SelectedInstructionId,
    ) -> Option<&'a PlacedInstructionEffects> {
        if let Some(row) = self.row_at(*cursor) {
            if row.machine == machine && row.instruction == instruction {
                *cursor += 1;
                return Some(row);
            }
            if let Some(next) = self.row_at(*cursor + 1)
                && next.machine == machine
                && next.instruction == instruction
            {
                *cursor += 2;
                return Some(next);
            }
        }
        let position = self.find_position(machine, instruction)?;
        *cursor = position + 1;
        self.row_at(position)
    }

    #[cfg(test)]
    fn get(
        &self,
        machine: MachineId,
        instruction: SelectedInstructionId,
    ) -> Option<&'a PlacedInstructionEffects> {
        let position = self.find_position(machine, instruction)?;
        self.row_at(position)
    }
}

fn index_encoded_rows<'a>(
    owners: impl IntoIterator<Item = (MachineId, SelectedInstructionId)>,
    rows: &'a [PlacedInstructionEffects],
) -> Result<EncodedRowsIndex<'a>, Error> {
    let mut encoded = rows.iter();
    let mut prev_key: Option<(MachineId, SelectedInstructionId)> = None;
    let mut strictly_sorted = true;
    for owner in owners {
        let row = encoded.next().ok_or(Error::Mismatch(
            "interrupt encoding omits a physical instruction",
        ))?;
        if (row.machine, row.instruction) != owner {
            return Err(Error::Mismatch(
                "interrupt encoding differs from physical instruction order",
            ));
        }
        if prev_key.is_some_and(|prev| prev >= owner) {
            strictly_sorted = false;
        }
        prev_key = Some(owner);
    }
    if encoded.next().is_some() {
        return Err(Error::Mismatch(
            "interrupt encoding has an unowned physical instruction",
        ));
    }
    if strictly_sorted {
        return Ok(EncodedRowsIndex::Direct(rows));
    }
    let mut indexed: Vec<&'a PlacedInstructionEffects> = rows.iter().collect();
    indexed.sort_unstable_by_key(|row| (row.machine, row.instruction));
    if indexed.windows(2).any(|pair| {
        pair[0].machine == pair[1].machine && pair[0].instruction == pair[1].instruction
    }) {
        return Err(Error::Mismatch(
            "interrupt function repeats a physical instruction identity",
        ));
    }
    Ok(EncodedRowsIndex::Sorted(indexed))
}

#[cfg(test)]
fn encoded_row<'a>(
    rows: &EncodedRowsIndex<'a>,
    machine: MachineId,
    instruction: SelectedInstructionId,
) -> Option<&'a PlacedInstructionEffects> {
    rows.get(machine, instruction)
}

// Decodes each architecture's static direct-call byte template once so every internal machine
// call fixup composes the exact call-instruction state effects without re-decoding per site.
fn direct_call_effects(architecture: target::Architecture) -> Result<StateEffectsEvidence, Error> {
    static X86_64_DIRECT_CALL_EFFECTS: std::sync::OnceLock<Result<StateEffectsEvidence, String>> =
        std::sync::OnceLock::new();
    static AARCH64_DIRECT_CALL_EFFECTS: std::sync::OnceLock<Result<StateEffectsEvidence, String>> =
        std::sync::OnceLock::new();

    let decoded = match architecture {
        target::Architecture::X86_64 => X86_64_DIRECT_CALL_EFFECTS.get_or_init(|| {
            target_x86_64::decode_x86_64_generated_entry(
                &target_x86_64::ORDINARY_DIRECT_CALL_BYTES,
                Some(1),
            )
            .map(|decoded| decoded.effects)
            .map_err(|reason| reason.to_string())
        }),
        target::Architecture::Aarch64 => AARCH64_DIRECT_CALL_EFFECTS.get_or_init(|| {
            target_aarch64::decode_aarch64_generated_entry(
                &target_aarch64::ORDINARY_DIRECT_CALL_BYTES,
                Some(0),
            )
            .map(|decoded| decoded.effects)
            .map_err(|reason| reason.to_string())
        }),
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err(Error::Unsupported(
                "target has no machine direct call template",
            ));
        }
    };
    decoded.clone().map_err(|reason| {
        Error::NativeEntryBridge(
            physical_recipes::native_entry_bridge::NativeEntryBridgeError::GeneratedEntryEffects(
                reason,
            ),
        )
    })
}

// Dense 1-based `MachineId`s usually live at `id - 1`; probe that slot first before falling
// back to binary search (sorted tables) or linear scan.
fn find_machine_entry<T>(
    rows: &[T],
    sorted: bool,
    machine: MachineId,
    key: fn(&T) -> MachineId,
) -> Option<&T> {
    if let Some(slot) = usize::try_from(machine.get().saturating_sub(1)).ok()
        && let Some(row) = rows.get(slot)
        && key(row) == machine
    {
        return Some(row);
    }
    if sorted {
        let start = rows.partition_point(|row| key(row) < machine);
        rows.get(start).filter(|row| key(row) == machine)
    } else {
        rows.iter().find(|row| key(row) == machine)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UniqueKeyLookupError {
    Missing,
    Ambiguous,
}

// Adaptive unique-key lookup over foreign call plans: stays linear for small tables to avoid
// allocation, reuses already-sorted slices directly, and checks `start + 1` to catch duplicates.
enum UniqueKeyLookup<'a, T, K> {
    SmallLinear(&'a [T], fn(&T) -> K),
    DirectSorted(&'a [T], fn(&T) -> K),
    SortedIndex(Vec<&'a T>, fn(&T) -> K),
}

impl<'a, T, K: Ord + Copy> UniqueKeyLookup<'a, T, K> {
    const LINEAR_THRESHOLD: usize = 8;

    fn new(rows: &'a [T], key: fn(&T) -> K) -> Self {
        if rows.len() <= Self::LINEAR_THRESHOLD {
            return Self::SmallLinear(rows, key);
        }
        if rows.is_sorted_by_key(key) {
            return Self::DirectSorted(rows, key);
        }
        let mut indexed: Vec<&'a T> = rows.iter().collect();
        indexed.sort_unstable_by_key(|row| key(row));
        Self::SortedIndex(indexed, key)
    }

    fn find_unique(&self, target: K) -> Result<&'a T, UniqueKeyLookupError> {
        match self {
            Self::SmallLinear(rows, key) => {
                let mut matches = rows.iter().filter(|row| key(row) == target);
                let first = matches.next().ok_or(UniqueKeyLookupError::Missing)?;
                if matches.next().is_some() {
                    return Err(UniqueKeyLookupError::Ambiguous);
                }
                Ok(first)
            }
            Self::DirectSorted(rows, key) => {
                let start = rows.partition_point(|row| key(row) < target);
                let first = rows
                    .get(start)
                    .filter(|row| key(row) == target)
                    .ok_or(UniqueKeyLookupError::Missing)?;
                if rows.get(start + 1).is_some_and(|row| key(row) == target) {
                    return Err(UniqueKeyLookupError::Ambiguous);
                }
                Ok(first)
            }
            Self::SortedIndex(rows, key) => {
                let start = rows.partition_point(|row| key(row) < target);
                let first = rows
                    .get(start)
                    .copied()
                    .filter(|row| key(row) == target)
                    .ok_or(UniqueKeyLookupError::Missing)?;
                if rows.get(start + 1).is_some_and(|row| key(row) == target) {
                    return Err(UniqueKeyLookupError::Ambiguous);
                }
                Ok(first)
            }
        }
    }
}

#[cfg(test)]
mod tests;
