// Bind facts while the final physical operands and the selected storage
// origins still have the same instruction and local-slot roster.

use frame_admission::frame_layout::TargetFrameLayoutError;
use machine_code::FunctionTargetFrameLayout;
use post_allocation_machine::{
    PhysicalAddressOperation as Address, PostAllocationMachineFunction, PostAllocationMachinePlan,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameSlotAccessKind, FrameStorageSlotId, LocalStorageSlotId as Slot,
    MachineAlternativeFamily as Family, SelectedAddressBase, SelectedFunction,
    SelectedLocalStorageSlot, SelectedStructuralTransport, StackSlotReason as Reason,
    terminator_successors,
};

/// A staging slot may be observed by a call without a distinct address row.
/// Only origins private to the function can acquire a non-escape proof.
fn private_origin(slot: &SelectedLocalStorageSlot) -> bool {
    match slot.id {
        Slot::Spill { register } => slot.reason == Reason::RegisterSpill(register),
        Slot::Structural { place, .. } => slot.reason == Reason::NonRegisterAggregate(place),
        Slot::StructuralParameter { place } => {
            slot.reason == Reason::StructuralParameterHome(place)
        }
        Slot::StructuralBlockParameter { place, .. } => {
            slot.reason == Reason::StructuralBlockParameterHome(place)
        }
        Slot::WideScalar { .. } | Slot::WideScratch { .. } => {
            slot.reason == Reason::WideIntegerHome
        }
        Slot::EdgeSnapshot { edge, .. } => slot.reason == Reason::EdgeTransferScratch(edge),
        Slot::InvocationResult { .. }
        | Slot::InvocationArgument { .. }
        | Slot::StructuralCallArgument { .. }
        | Slot::Boundary { .. }
        | Slot::BoundaryResult { .. }
        | Slot::Inlined { .. } => false,
    }
}

fn exposed_by_edges_and_calls(function: &SelectedFunction, exposed: &mut Vec<Slot>) {
    for block in &function.blocks {
        for edge in terminator_successors(&block.terminator) {
            for binding in &edge.structural_bindings {
                if let SelectedStructuralTransport::Address {
                    base: SelectedAddressBase::Local(slot),
                    ..
                }
                | SelectedStructuralTransport::ScalarReference {
                    base: SelectedAddressBase::Local(slot),
                    ..
                } = binding.transport
                {
                    exposed.push(slot);
                }
            }
        }
    }
    for record in &function.normalized_foreign_calls {
        if let Some(home) = record.call.result.structural_home()
            && let Some(operation) = record.invocation_site.operation()
        {
            exposed.push(Slot::Structural {
                operation,
                place: home.place(),
            });
        }
    }
}

/// Allocation's loan roster deliberately excludes register spills. Include
/// *every* materialized local here, even a confined pointer into a spill.
fn record_exposure(family: Family, address: &Address, exposed: &mut Vec<Slot>) -> bool {
    if family == Family::FrameAddress
        && !matches!(address, Address::Frame(access) if access.access == FrameSlotAccessKind::Address)
    {
        return false;
    }
    match address {
        Address::Frame(access) => {
            if let FrameStorageSlotId::Local(slot) = access.slot
                && access.access == FrameSlotAccessKind::Address
            {
                exposed.push(slot);
            }
            access.slot != FrameStorageSlotId::ActivationBase
        }
        Address::HostedWriteByteI32 { slot }
        | Address::SaveFloatingControl { slot }
        | Address::RestoreFloatingControl { slot } => {
            exposed.push(*slot);
            true
        }
        // These use a register base. Any pointer into this frame was
        // already excluded at the point where its address was taken.
        Address::AccessorScalarAccess { .. }
        | Address::LoadPacked { .. }
        | Address::StorePacked { .. }
        | Address::Store { .. }
        | Address::AddressOffset { .. }
        | Address::LoadIndexed { .. }
        | Address::StoreIndexed { .. }
        | Address::CompareMemI64 { .. }
        | Address::CompareMemI64Immediate { .. }
        | Address::AddMemI64 { .. }
        | Address::Load { .. } => true,
    }
}

/// Only the streamed audit reconstructs machine rows independently. Compare
/// those rows with the facts used to optimize each streamed fragment before
/// allowing the retained layout to drive validation of the resulting bytes.
pub(crate) fn verify_allocated_facts(
    layouts: &mut [FunctionTargetFrameLayout],
    plan: &PostAllocationMachinePlan,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), TargetFrameLayoutError> {
    let functions = plan.functions();
    if layouts.len() != functions.len() || layouts.len() != plan.selected.functions.len() {
        return Err(TargetFrameLayoutError::FunctionRosterMismatch);
    }
    for ((layout, machine), selected) in layouts
        .iter_mut()
        .zip(functions)
        .zip(&plan.selected.functions)
    {
        let streamed = std::mem::take(&mut layout.allocated_facts);
        let result = bind_allocated_facts(layout, selected, machine, environment);
        let reconstructed = std::mem::replace(&mut layout.allocated_facts, streamed);
        result?;
        if layout.allocated_facts != reconstructed {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
    }
    Ok(())
}

pub(crate) fn bind_allocated_facts(
    layout: &mut FunctionTargetFrameLayout,
    selected: &SelectedFunction,
    machine: PostAllocationMachineFunction<'_>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), TargetFrameLayoutError> {
    let slots = machine.local_storage_slots;
    if selected.machine != machine.machine || layout.machine != machine.machine {
        return Err(TargetFrameLayoutError::FunctionRosterMismatch);
    }
    if slots != selected.local_storage_slots.as_slice()
        || slots.len() != layout.local_storage_slots.len()
        || slots
            .iter()
            .zip(&layout.local_storage_slots)
            .any(|(source, placed)| {
                source.id != placed.id
                    || source.byte_size != placed.size_bytes
                    || source.alignment != placed.alignment_bytes
            })
    {
        return Err(TargetFrameLayoutError::NonCanonicalLayout);
    }
    let Some(stack) = environment.physical().model().view(layout.stack_pointer) else {
        return Err(TargetFrameLayoutError::MissingStackPointerView);
    };
    let mut exposed = Vec::new();
    let mut scans = Vec::new();
    let mut known = !slots.is_empty();
    let capture_scans = environment.target().architecture == target::Architecture::X86_64;
    if !known && !capture_scans {
        layout.allocated_facts = Default::default();
        return Ok(());
    }
    if known {
        exposed_by_edges_and_calls(selected, &mut exposed);
    }
    for block in machine.blocks {
        for instruction in block.instructions {
            let family = instruction.alternative.key.family;
            if known {
                // A general operand carrying SP can reach any local. Implicit
                // addressing of a frame load/store is tracked by its slot.
                if instruction.operands.iter().any(|operand| {
                    operand.view == stack.id
                        || operand
                            .read_units
                            .iter()
                            .any(|unit| stack.units.contains(unit))
                }) {
                    known = false;
                } else if let Some(address) = instruction.address {
                    known = record_exposure(family, address, &mut exposed);
                } else if matches!(
                    family,
                    Family::FrameAddress
                        | Family::HostedWriteByteI32
                        | Family::SaveFloatingControl
                        | Family::RestoreFloatingControl
                ) {
                    known = false;
                }
            }
            if capture_scans
                && matches!(
                    family,
                    Family::LeadingZerosU32
                        | Family::LeadingZerosU64
                        | Family::TrailingZerosU32
                        | Family::TrailingZerosU64
                )
                && let Some(source) = instruction.operand_footprint(0)
                && source.access == RegisterOperandAccess::Use
                && !source.read_units.is_empty()
            {
                scans.push((
                    instruction.instruction,
                    block.block,
                    family,
                    source.virtual_register,
                    source.view,
                ));
            }
        }
    }
    exposed.sort_unstable();
    exposed.dedup();
    let mut matched_slots = 0;
    let mut private: Box<[bool]> = slots
        .iter()
        .map(|slot| {
            let materialized = exposed.binary_search(&slot.id).is_ok();
            matched_slots += usize::from(materialized);
            known
                && private_origin(slot)
                && !materialized
                && layout.stable_address_loans.binary_search(&slot.id).is_err()
        })
        .collect();
    if matched_slots != exposed.len() {
        // A published address with no logical owner cannot prove disjointness.
        private.fill(false);
    }
    layout.set_allocated_facts(private, scans.into_boxed_slice());
    Ok(())
}

/// Incremental accumulator for [`bind_allocated_facts`] driven by the fused
/// Stage-06 instruction sweep so frame slot exposure and x86 bit-scan homes
/// are captured without an extra pass over `machine.blocks`.
pub(crate) struct StreamedAllocatedFactsAcc<'a> {
    stack_view_id: register_model::RegisterViewId,
    stack_units: &'a [register_model::RegisterUnitId],
    known: bool,
    capture_scans: bool,
    exposed: Vec<Slot>,
    scans: Vec<(
        selected_instructions::SelectedInstructionId,
        selected_instructions::SelectedBlockId,
        Family,
        selected_instructions::VirtualRegisterId,
        register_model::RegisterViewId,
    )>,
}

impl<'a> StreamedAllocatedFactsAcc<'a> {
    pub(crate) fn begin(
        selected: &SelectedFunction,
        machine: PostAllocationMachineFunction<'_>,
        environment: &'a ValidatedTargetRegisterEnvironment,
        stack_view_id: register_model::RegisterViewId,
    ) -> Result<Self, TargetFrameLayoutError> {
        let Some(stack) = environment.physical().model().view(stack_view_id) else {
            return Err(TargetFrameLayoutError::MissingStackPointerView);
        };
        let known = !machine.local_storage_slots.is_empty();
        let capture_scans = environment.target().architecture == target::Architecture::X86_64;
        let mut exposed = Vec::new();
        if known {
            for record in &selected.normalized_foreign_calls {
                if let Some(home) = record.call.result.structural_home()
                    && let Some(operation) = record.invocation_site.operation()
                {
                    exposed.push(Slot::Structural {
                        operation,
                        place: home.place(),
                    });
                }
            }
        }
        Ok(Self {
            stack_view_id: stack.id,
            stack_units: &stack.units,
            known,
            capture_scans,
            exposed,
            scans: Vec::new(),
        })
    }

    #[inline]
    pub(crate) fn visit_block_terminator(
        &mut self,
        terminator: &selected_instructions::SelectedTerminator,
    ) {
        if !self.known {
            return;
        }
        for edge in terminator_successors(terminator) {
            for binding in &edge.structural_bindings {
                if let SelectedStructuralTransport::Address {
                    base: SelectedAddressBase::Local(slot),
                    ..
                }
                | SelectedStructuralTransport::ScalarReference {
                    base: SelectedAddressBase::Local(slot),
                    ..
                } = binding.transport
                {
                    self.exposed.push(slot);
                }
            }
        }
    }

    #[inline]
    pub(crate) fn visit_instruction(
        &mut self,
        block: selected_instructions::SelectedBlockId,
        instruction: &post_allocation_machine::PostAllocationMachineInstruction<'_>,
    ) {
        if !self.known && !self.capture_scans {
            return;
        }
        let family = instruction.alternative.key.family;
        if self.known {
            if instruction.operands.iter().any(|operand| {
                operand.view == self.stack_view_id
                    || operand
                        .read_units
                        .iter()
                        .any(|unit| self.stack_units.contains(unit))
            }) {
                self.known = false;
            } else if let Some(address) = instruction.address {
                self.known = record_exposure(family, address, &mut self.exposed);
            } else if matches!(
                family,
                Family::FrameAddress
                    | Family::HostedWriteByteI32
                    | Family::SaveFloatingControl
                    | Family::RestoreFloatingControl
            ) {
                self.known = false;
            }
        }
        if self.capture_scans
            && matches!(
                family,
                Family::LeadingZerosU32
                    | Family::LeadingZerosU64
                    | Family::TrailingZerosU32
                    | Family::TrailingZerosU64
            )
            && let Some(source) = instruction.operand_footprint(0)
            && source.access == RegisterOperandAccess::Use
            && !source.read_units.is_empty()
        {
            self.scans.push((
                instruction.instruction,
                block,
                family,
                source.virtual_register,
                source.view,
            ));
        }
    }

    pub(crate) fn finish(
        mut self,
        layout: &mut FunctionTargetFrameLayout,
        selected: &SelectedFunction,
        machine: PostAllocationMachineFunction<'_>,
    ) -> Result<(), TargetFrameLayoutError> {
        let slots = machine.local_storage_slots;
        if selected.machine != machine.machine || layout.machine != machine.machine {
            return Err(TargetFrameLayoutError::FunctionRosterMismatch);
        }
        if slots != selected.local_storage_slots.as_slice()
            || slots.len() != layout.local_storage_slots.len()
            || slots
                .iter()
                .zip(&layout.local_storage_slots)
                .any(|(source, placed)| {
                    source.id != placed.id
                        || source.byte_size != placed.size_bytes
                        || source.alignment != placed.alignment_bytes
                })
        {
            return Err(TargetFrameLayoutError::NonCanonicalLayout);
        }
        if slots.is_empty() && !self.capture_scans {
            layout.allocated_facts = Default::default();
            return Ok(());
        }
        self.exposed.sort_unstable();
        self.exposed.dedup();
        let mut matched_slots = 0;
        let mut private: Box<[bool]> = slots
            .iter()
            .map(|slot| {
                let materialized = self.exposed.binary_search(&slot.id).is_ok();
                matched_slots += usize::from(materialized);
                self.known
                    && private_origin(slot)
                    && !materialized
                    && layout.stable_address_loans.binary_search(&slot.id).is_err()
            })
            .collect();
        if matched_slots != self.exposed.len() {
            private.fill(false);
        }
        layout.set_allocated_facts(private, self.scans.into_boxed_slice());
        Ok(())
    }
}
