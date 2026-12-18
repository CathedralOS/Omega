// We validate and seal a native `ProgramEntry` settlement against its
// canonical Terminal artifact, checked entry receipt, and target profile.
// `validate_native_program_entry_settlement` checks target ownership, paired
// semantic/physical calling plans (`calling_plans`), source signature and
// machine identity, closed artifact seal, optional `PhysicalProgramEntry`
// adapter custody (`physical_adapter`), target-context entry selection,
// unique machine multiplicity, and empty erased invocation inputs.
//
// Once sealed in `ValidatedNativeProgramEntrySettlement`, callers can issue
// `AdmittedHostedReceiver` (for hosted targets) or `AdmittedPhysicalEntry`
// (for UEFI physical adapters or direct `UefiPhysicalImage` entries), and
// `semantic_call::bind_selected_program_entry_call` resolves the selected
// `ProgramStorageEntry` boundary call when present.

// This module verifies entry contracts and seals custody records; it does not
// emit entry stubs, allocate private entry RAM, or run provider selection.

mod calling_plans;
mod model;
mod physical_adapter;
mod semantic_call;

pub use crate::SelectedProgramEntryCall;
pub use physical_adapter::PhysicalProgramEntry;
pub use semantic_call::bind_selected_program_entry_call;

pub use model::{
    NativeProgramEntrySettlement, NativeProgramEntrySettlementError,
    ValidatedNativeProgramEntrySettlement,
};

use psi_publication_records::CheckedProgramEntryTerminalReceipt;

pub fn validate_native_program_entry_settlement(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    checked_entry: &CheckedProgramEntryTerminalReceipt,
    program_entry: NativeProgramEntrySettlement<'_>,
    target: target::NativeTarget,
) -> Result<ValidatedNativeProgramEntrySettlement, NativeProgramEntrySettlementError> {
    let slot = program_entry.source.target_slot();
    if slot.owner.native_target() != target {
        return Err(NativeProgramEntrySettlementError::TargetDrift);
    }
    let admitted_calling_plans = program_entry
        .validate_for_target(target)
        .map_err(|_| NativeProgramEntrySettlementError::CallingPlanPairingDrift)?;
    if checked_entry.source_signature_identity() != program_entry.source.identity().bytes() {
        return Err(NativeProgramEntrySettlementError::SourceSignatureSubstitution);
    }
    let module = artifact.semantic_module();
    if module
        .identities
        .text(checked_entry.declaration().identity())
        != Some(program_entry.source.declaration())
    {
        return Err(NativeProgramEntrySettlementError::SourceMachineSubstitution);
    }
    // The closed module seals its identity when the artifact is built, so
    // compare that seal instead of hashing the module again.
    if artifact.view().identity() != checked_entry.terminal_psi_identity()
        || artifact.manifest().semantic() != checked_entry.terminal_psi_identity()
    {
        return Err(NativeProgramEntrySettlementError::TerminalPsiSubstitution);
    }
    if program_entry.physical_adapter().is_some_and(|adapter| {
        !adapter.belongs_to(
            artifact,
            checked_entry,
            program_entry.physical_calling_application(),
        )
    }) {
        return Err(NativeProgramEntrySettlementError::PhysicalEntrySubstitution);
    }
    let selections =
        psi_target_layouts::terminal_target_context(artifact.view(), slot.owner.target_name());
    let entry = selections
        .entry(
            artifact.view().identity(),
            module,
            terminal_psi::TargetMachineCallable::Machine(checked_entry.terminal_entry()),
        )
        .map_err(|error| NativeProgramEntrySettlementError::TargetContext(error.to_string()))?;
    let mut entry_count = 0usize;
    let mut entry_machine = None;
    for machine in &module.machines {
        if machine.id == checked_entry.terminal_entry() {
            entry_count += 1;
            entry_machine = Some(machine);
        }
    }
    if entry_count != 1 {
        return Err(NativeProgramEntrySettlementError::TerminalEntryMultiplicity(entry_count));
    }
    let Some(entry_machine) = entry_machine else {
        return Err(NativeProgramEntrySettlementError::SourceMachineSubstitution);
    };
    if entry_machine
        .declaration
        .as_ref()
        .is_none_or(|declaration| declaration.machine != *checked_entry.declaration())
    {
        return Err(NativeProgramEntrySettlementError::SourceMachineSubstitution);
    }
    terminal_semantics::validate_empty_erased_invocation_inputs(
        module,
        checked_entry.terminal_entry(),
    )
    .map_err(
        |reason| NativeProgramEntrySettlementError::UnsuppliedErasedInputs {
            machine: checked_entry.terminal_entry(),
            reason,
        },
    )?;
    if entry != checked_entry.terminal_entry() {
        terminal_semantics::validate_empty_erased_invocation_inputs(module, entry).map_err(
            |reason| NativeProgramEntrySettlementError::UnsuppliedErasedInputs {
                machine: entry,
                reason,
            },
        )?;
    }
    let direct_physical_inbound_ordinals =
        if slot.schema == target::ProgramEntrySchema::UefiPhysicalImage {
            let formals = entry_machine
                .runtime_parameter_formals()
                .map_err(|_| NativeProgramEntrySettlementError::CallingPlanPairingDrift)?;
            Some(formals)
        } else {
            None
        };
    Ok(ValidatedNativeProgramEntrySettlement {
        artifact: artifact.manifest().identity(),
        checked_entry: checked_entry.clone(),
        physical_adapter: program_entry.physical_adapter.cloned(),
        direct_physical_inbound_ordinals,
        target,
        source: program_entry.source.clone(),
        semantic_calling_application: program_entry.semantic_calling_application.cloned(),
        admitted_calling_plans,
        physical_calling_application: program_entry.physical_calling_application.cloned(),
        storage_entry: program_entry.storage_entry.cloned(),
        access_view_establishments: Vec::new(),
        private_entry_ram: Vec::new(),
    })
}

impl ValidatedNativeProgramEntrySettlement {
    pub fn admit_hosted_receiver(
        &self,
        target: target::NativeTarget,
        profile: Option<target::TargetProfile>,
        admission: &target_vocabulary::publication::EmissionAdmission,
        function: Option<&target_vocabulary::publication::EmissionFunctionFacts>,
        abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
    ) -> Result<
        program_entry_contracts::hosted_receiver::AdmittedHostedReceiver,
        diagnostics::Diagnostic,
    > {
        use program_entry_contracts::hosted_receiver::{
            AdmittedHostedReceiver, ReceiverArgumentInput, invalid, physical_contract_matches,
            validate_entry_arguments,
        };
        let invalid = || invalid(target);
        let physical = self
            .storage_entry()
            .and_then(|storage| storage.physical_contract())
            .ok_or_else(invalid)?;
        if !physical_contract_matches(physical, target)
            || profile != Some(physical.target_slot().owner)
            || physical.target_slot() != self.source().target_slot()
        {
            return Err(invalid());
        }
        validate_entry_arguments(
            ReceiverArgumentInput {
                target,
                admission: admission.entry_facts(),
                function: function.ok_or_else(invalid)?,
                abi: abi.ok_or_else(invalid)?,
            },
            self.source(),
            self.checked_entry(),
            self.private_entry_ram(),
        )?;
        Ok(AdmittedHostedReceiver::issue(
            program_entry_contracts::issuer::PROGRAM_ENTRY_CONTRACT_ISSUER,
            self.source().clone(),
            self.checked_entry().clone(),
            physical.clone(),
            self.private_entry_ram().to_vec(),
        ))
    }

    pub fn admit_physical_entry(
        &self,
        admission: &target_vocabulary::publication::EmissionAdmission,
    ) -> Result<program_entry_contracts::AdmittedPhysicalEntry, &'static str> {
        let checked = self.checked_entry();
        let entry_facts = admission.entry_facts();
        if self.source().target_slot().owner != target::TargetProfile::UefiX64
            || checked.terminal_psi_identity() != entry_facts.terminal
        {
            return Err("physical entry changed its selected UEFI contract");
        }
        if let Some(adapter) = self.physical_adapter() {
            if adapter.terminal() != entry_facts.terminal || adapter.machine() != entry_facts.entry
            {
                return Err("physical entry changed its selected UEFI contract");
            }
            return Ok(program_entry_contracts::AdmittedPhysicalEntry::issue(
                program_entry_contracts::issuer::PROGRAM_ENTRY_CONTRACT_ISSUER,
                program_entry_contracts::PhysicalEntrySelection {
                    psi: entry_facts.terminal,
                    adapter: adapter.machine(),
                    semantic_entry: checked.terminal_entry(),
                    inbound_ordinals: adapter.parameter_formals().to_vec(),
                },
            ));
        }
        if self.source().target_slot().schema == target::ProgramEntrySchema::UefiPhysicalImage {
            let inbound_ordinals = self
                .direct_physical_inbound_ordinals
                .as_ref()
                .ok_or("direct physical entry lost its inbound parameter ordinals")?;
            if checked.terminal_entry() != entry_facts.entry {
                return Err("physical entry changed its selected UEFI contract");
            }
            return Ok(program_entry_contracts::AdmittedPhysicalEntry::issue(
                program_entry_contracts::issuer::PROGRAM_ENTRY_CONTRACT_ISSUER,
                program_entry_contracts::PhysicalEntrySelection {
                    psi: entry_facts.terminal,
                    adapter: checked.terminal_entry(),
                    semantic_entry: checked.terminal_entry(),
                    inbound_ordinals: inbound_ordinals.clone(),
                },
            ));
        }
        Err("physical entry has no selected adapter")
    }
}
