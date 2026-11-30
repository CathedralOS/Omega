//! Admission identities needed after executable source graphs have been dropped.

pub use target_vocabulary::publication::EmissionAdmission;
use target_vocabulary::publication::{DeploymentEntryFacts, NativeEntryFacts};

impl super::AdmittedLoweringFacts {
    pub fn emission_admission(&self) -> EmissionAdmission {
        let module = self.module();
        let entry = module.machine(self.entry);
        let deployment =
            self.target_context.as_ref().map(|selection| {
                DeploymentEntryFacts {
                terminal: selection.terminal_psi(),
                profile: target::TargetProfile::from_canonical_target_name(selection.target())
                    .map_err(|_| Box::from(selection.target())),
                machine: selection
                    .entry(
                        self.terminal,
                        module,
                        terminal_psi::TargetMachineCallable::Machine(self.entry),
                    )
                    .map_err(|_| {
                        "native object entry has no executable member at its admitted deployment"
                    }),
            }
            });
        EmissionAdmission::from_parts(
            NativeEntryFacts {
                deployment,
                entry_has_body: entry.is_some(),
                terminal: self.terminal,
                entry: self.entry,
                original_entry: module.entry,
                identities: module.identities.clone(),
                entry_declaration: entry.and_then(|entry| entry.declaration.clone()),
                native_execution_scope: self
                    .native_execution_scope
                    .as_ref()
                    .map(|scope| std::sync::Arc::clone(scope.reach().emitted_reach())),
                selected_provider_closure: self.selected_provider_closure,
            },
            self.native_callbacks.clone(),
            self.installed_interrupts.clone(),
        )
    }
}

/// An explicit audit retains the exact lowering that issued these records.
/// Equal reached IDs from independent provider selections have distinct owners.
pub(super) fn admission_belongs_to(
    admission: &EmissionAdmission,
    lowering: &super::AdmittedLoweringFacts,
) -> bool {
    let same_scope = match (
        &admission.entry_facts().native_execution_scope,
        &lowering.native_execution_scope,
    ) {
        (Some(carried), Some(issued)) => {
            std::sync::Arc::ptr_eq(carried, issued.reach().emitted_reach())
        }
        (None, None) => true,
        _ => false,
    };
    same_scope && admission == &lowering.emission_admission()
}

/// The final body and the selected physical adapter must be the same terminal
/// machine. Keep just its ordinary entry, semantic entry and inbound formals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedPhysicalEntry(program_entry_contracts::PhysicalEntrySelection);
impl AsRef<program_entry_contracts::PhysicalEntrySelection> for AdmittedPhysicalEntry {
    fn as_ref(&self) -> &program_entry_contracts::PhysicalEntrySelection {
        &self.0
    }
}

pub fn admit_physical_entry(
    admission: &EmissionAdmission,
    entry: &crate::ValidatedNativeProgramEntrySettlement,
) -> Result<AdmittedPhysicalEntry, &'static str> {
    let adapter = entry
        .physical_adapter()
        .ok_or("physical entry has no selected adapter")?;
    let checked = entry.checked_entry();
    let entry_facts = admission.entry_facts();
    if entry.source().target_slot().owner != target::TargetProfile::UefiX64
        || adapter.terminal() != entry_facts.terminal
        || checked.terminal_psi_identity() != entry_facts.terminal
        || adapter.machine() != entry_facts.entry
    {
        return Err("physical entry changed its selected UEFI contract");
    }
    Ok(AdmittedPhysicalEntry(
        program_entry_contracts::PhysicalEntrySelection {
            psi: entry_facts.terminal,
            adapter: adapter.machine(),
            semantic_entry: checked.terminal_entry(),
            inbound_ordinals: adapter.parameter_formals().to_vec(),
        },
    ))
}
