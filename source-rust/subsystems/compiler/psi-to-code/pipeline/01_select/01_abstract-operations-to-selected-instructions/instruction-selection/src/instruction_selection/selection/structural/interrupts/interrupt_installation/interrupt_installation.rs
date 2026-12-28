// Lowers `InstallStaticInterrupt` into the checked x86-64 IDT/GDT/TSS publication sequence.
// We default the Boolean refusal result to false, open a refusal region, and materialize
// each admitted callback's private image address into its fragmented IDT gate slots. We then
// invoke the OS `Validate` helper, run `interrupt_installation_guards::with_validated` to
// verify CPU state, GDT code selectors, IDT gates, and disjoint IST stacks, and on success
// initialize the boundary control root (`STATE`, `INVOCATION`, `DEBT`, `ARRIVAL_FRAME`,
// `COMPLETION`, `PROVIDER`, `CONTEXT`), publish its pointer into the timer root slot, commit
// the task register and IDT, and enter the non-returning `Work` call.
//
// Any validation failure branches to the refusal region's exit with the pre-materialized
// `false` result without touching TR, IDTR, or the control root's `ACTIVE` state.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::operation_control;
use crate::instruction_selection::selection::construction::scalar_graph::structural::fragmented_scalar::{
    self as scalar, StorageAccess,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::interrupt_installation_guards::{
    self as guards, GuardEntry,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    SelectedInstructionKind, VirtualRegisterId,
};
use runtime_abi::static_interrupts::{
    InstalledInterruptEntryPlan, InstalledInterruptFrame, root,
};
use selected_instructions::{
    LocalStorageSlotId, SelectedImageAddressReference, SelectedMemoryAccessRole,
};
use semantic_vocabulary::IntegerValue;
use target_vocabulary::InstallationCallRole;
pub(crate) mod address;

fn failure(reason: &'static str) -> SelectedInstructionError {
    SelectedInstructionError::custody_because(reason)
}

pub(crate) fn emit(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::InstallStaticInterrupt {
        arguments,
        indices,
        calls,
        ..
    } = &row.kind
    else {
        return Err(failure(
            "installation emitter received a different operation",
        ));
    };
    let installations = builder.installations;
    let scope = installations
        .installation((source.machine, row.operation))
        .map_err(failure)?;
    if scope.arguments.as_slice() != arguments.as_ref() {
        return Err(failure("installation has conflicting admitted operands"));
    }
    let entries = installations
        .installation_entries((source.machine, row.operation))
        .collect::<Vec<_>>();
    let anchor = scope
        .context_anchor
        .as_ref()
        .ok_or_else(|| failure("installation has no exact acknowledgement context anchor"))?;
    if entries.len() != scope.fatal_entries.len() + scope.acknowledgement_entries.len()
        || anchor.application != scope.acknowledgement_application
    {
        return Err(failure(
            "installation entries differ from its complete admitted roster",
        ));
    }
    let result = row
        .result
        .ok_or_else(|| failure("installation lost its Boolean refusal result"))?;
    if result.scalar_type
        != semantic_vocabulary::ClosedScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )
    {
        return Err(failure("installation refusal result is not Boolean"));
    }
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(0),
        output,
        crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance(
            row,
            vec![result.value],
        ),
    )?;
    builder.definitions.push((
        result.value,
        output,
        result.definition_site,
        result.scalar_type,
    ));
    let home = control_home(builder, row, arguments[0].place)?;
    let refusal = operation_control::begin_refusal_region(builder, row)?;
    let (table, prefix) = crate::instruction_selection::selection::construction::scalar_graph::structural::primitive_locals::borrowed_storage_address(
        source,
        builder,
        row,
        &arguments[0],
        &indices[0],
    )?;
    source
        .structural
        .as_ref()
        .ok_or_else(|| failure("installation has no structural layouts"))?;
    let declarations = source.geometry();
    let table_shape = crate::instruction_selection::structural_inputs::structural_reference_input::stored_value_shape(
        scope.table_type,
        declarations,
    )
    .ok_or_else(|| failure("installation table has no complete storage shape"))?;
    if anchor.table_bytes != table_shape.byte_size {
        return Err(failure(
            "installation anchor names a different table extent",
        ));
    }
    let mut guards: Vec<GuardEntry<'_>> = Vec::with_capacity(entries.len());
    for entry in entries {
        let requirement = installations
            .stack_requirement((source.machine, row.operation), entry.placement_index)
            .ok_or_else(|| failure("arrival body has no measured stack requirement"))?;
        if requirement.psi != installations.psi {
            return Err(failure(
                "arrival stack requirement belongs to another program",
            ));
        }
        let placements = entry
            .table_placements
            .as_ref()
            .ok_or_else(|| failure("installed entry is not a private table field"))?;
        let address_layout = address::prepare(placements.as_slice(), table_shape.byte_size)?;
        if guards.iter().any(|prior| {
            prior.entry.application == entry.application
                || prior.entry.placement_index == entry.placement_index
                || prior.gate_byte_offset == address_layout.gate_byte_offset
        }) {
            return Err(failure(
                "installation repeats an application, placement or gate",
            ));
        }
        let expected_plan = if let Some(ack) = scope.acknowledgement_entries.iter().find(|ack| {
            ack.application == entry.application
                && ack.machine == entry.callback.machine
                && ack.gate_byte_offset == address_layout.gate_byte_offset
        }) {
            if entry.application == anchor.application
                && (entry.callback_function != anchor.function
                    || address_layout.gate_byte_offset != anchor.gate_byte_offset)
            {
                return Err(failure(
                    "acknowledgement entry differs from its retained anchor",
                ));
            }
            InstalledInterruptEntryPlan::new(if ack.has_error_code {
                InstalledInterruptFrame::ErrorCode
            } else {
                InstalledInterruptFrame::NoErrorCode
            })
        } else {
            let mut matches = scope.fatal_entries.iter().filter(|fatal| {
                fatal.application == entry.application
                    && fatal.machine == entry.callback.machine
                    && fatal.gate_byte_offset == address_layout.gate_byte_offset
            });
            let (Some(fatal), None) = (matches.next(), matches.next()) else {
                return Err(failure(
                    "installed entry has no exact admitted fatal occurrence",
                ));
            };
            InstalledInterruptEntryPlan::fatal_context(
                anchor.gate_byte_offset,
                fatal.gate_byte_offset,
                anchor.table_bytes,
            )
            .ok_or_else(|| failure("fatal entry has invalid retained gate geometry"))?
        };
        if requirement.entry_plan != expected_plan {
            return Err(failure(
                "installed stack demand names another entry protocol",
            ));
        }
        let pointer =
            crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register(
                builder,
                arguments[0].place,
                0,
            )?;
        builder.emit(
            SelectedInstructionKind::ImageAddress {
                reference: SelectedImageAddressReference::PrivateFunction {
                    identity: entry.callback_function,
                },
            },
            builder
                .constraints
                .byte_literal_image_address
                .ok_or_else(|| failure("target cannot materialize a private entry address"))?,
            &[pointer],
            crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(row),
        )?;
        scalar::write_register(
            builder,
            row,
            scalar::StorageTarget {
                place: arguments[0].place,
                pointer: table,
                storage: StorageAccess::Place {
                    indices: &indices[0],
                    byte_offset: prefix,
                },
            },
            address_layout.envelope_offset,
            &address_layout.fragments,
            pointer,
            None,
        )?;
        guards.push(GuardEntry {
            entry,
            address: pointer,
            requirement,
            gate_byte_offset: address_layout.gate_byte_offset,
        });
    }
    let acknowledgement = guards
        .iter()
        .find(|entry| entry.entry.application == anchor.application)
        .ok_or_else(|| failure("installation omitted its acknowledgement anchor"))?
        .address;
    let valid = crate::instruction_selection::selection::construction::scalar_graph::structural::interrupt_installation_calls::emit(
        function,
        source,
        row,
        InstallationCallRole::Validate,
        &calls[0],
        builder,
    )?
    .ok_or_else(|| failure("table validator did not produce its Boolean result"))?;
    operation_control::refuse_unless(builder, row, &refusal, valid)?;
    guards::with_validated(
        source,
        row,
        builder,
        home,
        &guards,
        &refusal,
        |builder, checked| {
            publish(
                builder,
                row,
                home,
                scope.completion.get(),
                acknowledgement,
                checked,
            )?;
            crate::instruction_selection::selection::construction::scalar_graph::structural::interrupt_installation_calls::emit(
                function,
                source,
                row,
                InstallationCallRole::Work,
                &calls[1],
                builder,
            )?;
            Ok(())
        },
    )?;
    operation_control::finish_refusal_region(builder, refusal)
}

fn control_home(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    anchor: semantic_vocabulary::PlaceId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (_, pointer) = crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage::boundary_scratch(
        builder,
        row,
        anchor,
        guards::CONTROL_BYTES,
        guards::CONTROL_ALIGNMENT,
        "installation root allocation is duplicated",
    )?;
    Ok(pointer)
}

fn publish(
    builder: &mut Builder<'_>,
    row: &LegalizedScalarInstruction,
    home: VirtualRegisterId,
    completion: u64,
    provider: VirtualRegisterId,
    checked: guards::ValidatedInstallation,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::InstallStaticInterrupt { arguments, .. } = &row.kind else {
        return Err(failure("installation publication lost its source operands"));
    };
    let anchor = arguments[0].place;
    let slot = LocalStorageSlotId::Boundary {
        operation: row.operation,
    };
    let local_target = scalar::StorageTarget {
        place: anchor,
        pointer: home,
        storage: StorageAccess::Local(slot),
    };
    for (offset, value) in [
        (root::STATE, 0),
        (root::INVOCATION, 0),
        (root::DEBT, 0),
        (root::ARRIVAL_FRAME, 0),
        (root::COMPLETION, completion),
    ] {
        let value = scalar::constant(builder, row, anchor, value)?;
        scalar::store_container(builder, row, local_target, offset, 8, value, None)?;
    }
    scalar::store_container(
        builder,
        row,
        local_target,
        root::PROVIDER,
        8,
        provider,
        None,
    )?;
    scalar::store_container(
        builder,
        row,
        local_target,
        root::CONTEXT,
        8,
        checked.context,
        None,
    )?;
    scalar::store_container(
        builder,
        row,
        scalar::StorageTarget {
            place: arguments[3].place,
            pointer: checked.timer_root_word,
            storage: StorageAccess::Backing,
        },
        0,
        8,
        home,
        None,
    )?;
    let active = scalar::constant(builder, row, anchor, root::ACTIVE)?;
    scalar::store_container(builder, row, local_target, root::STATE, 8, active, None)?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        arguments[1].place,
        0,
        checked.gdt_bytes,
        SelectedMemoryAccessRole::ReadBacking,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        arguments[1].place,
        0,
        checked.gdt_bytes,
        SelectedMemoryAccessRole::WriteBacking,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        arguments[2].place,
        0,
        104,
        SelectedMemoryAccessRole::ReadBacking,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        anchor,
        guards::DESCRIPTOR_OFFSET,
        10,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    builder.emit(
        SelectedInstructionKind::InstalledInterruptTaskCommit {
            gdt_bytes: checked.gdt_bytes,
        },
        builder
            .constraints
            .installed_interrupt_task_commit
            .ok_or_else(|| failure("target cannot establish the installed task register"))?,
        &[checked.gdt, checked.task, checked.descriptor_scratch],
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        anchor,
        guards::DESCRIPTOR_OFFSET,
        10,
        SelectedMemoryAccessRole::WriteLocal { slot },
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::structural::memory(
        builder,
        row,
        anchor,
        0,
        checked.table_bytes,
        SelectedMemoryAccessRole::ReadBacking,
    )?;
    builder.emit(
        SelectedInstructionKind::InstalledInterruptTablePublication {
            table_bytes: checked.table_bytes,
        },
        builder
            .constraints
            .installed_interrupt_table_publication
            .ok_or_else(|| failure("target cannot publish the installed descriptor table"))?,
        &[checked.table, checked.descriptor_scratch],
        crate::instruction_selection::selection::construction::scalar_graph::structural::provenance(
            row,
        ),
    )?;
    Ok(())
}
