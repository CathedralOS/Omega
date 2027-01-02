// Support module projecting `AdmittedLoweringFacts` into standalone `EmissionAdmission` records after source graphs are dropped.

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
                    .map_err(|_| std::sync::Arc::from(selection.target())),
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
            self.x86_features,
        )
        .with_x86_disabled_features(self.x86_disabled_features)
        .with_aarch64_features(self.aarch64_features)
        .with_aarch64_disabled_features(self.aarch64_disabled_features)
        .with_calls(self.boundary_calls.clone())
        .with_program_entry(self.settled_entry.clone())
        .with_crypto_rounds(
            if self.x86_features.contains(target::X86TargetFeature::AesNi)
                || self.x86_features.contains(target::X86TargetFeature::ShaNi)
            {
                module
                    .machines
                    .iter()
                    .filter_map(|machine| {
                        Some((machine.id, machine.declaration.as_ref()?.crypto_round?))
                    })
                    .collect::<std::sync::Arc<[_]>>()
            } else {
                std::sync::Arc::from([])
            },
        )
    }
    /// An explicit audit retains the exact lowering that issued these records.
    /// Equal reached IDs from independent provider selections have distinct owners.
    pub fn owns_emission_admission(&self, admission: &EmissionAdmission) -> bool {
        let entry_facts = admission.entry_facts();
        // We check `Arc::ptr_eq` on `emitted_reach()` before value equality so two independent
        // lowerings that happen to reach the same machine IDs cannot spoof each other's ownership.
        let same_scope = match (
            &entry_facts.native_execution_scope,
            &self.native_execution_scope,
        ) {
            (Some(carried), Some(issued)) => {
                std::sync::Arc::ptr_eq(carried, issued.reach().emitted_reach())
            }
            (None, None) => true,
            _ => false,
        };
        same_scope
            && entry_facts.entry == self.entry
            && entry_facts.terminal == self.terminal
            && entry_facts.selected_provider_closure == self.selected_provider_closure
            && admission == &self.emission_admission()
    }
}

/// Check the newly legalized ABI against the receiver sealed at entry admission.
pub fn validate_receiver_abi(
    facts: &target_vocabulary::publication::SemanticEmissionFacts,
    target: target::NativeTarget,
    profile: Option<target::TargetProfile>,
    abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
) -> Result<(), &'static str> {
    let Some(receiver) = facts
        .admission
        .program_entry()
        .and_then(|entry| entry.hosted_receiver.as_ref())
    else {
        return Ok(());
    };
    if profile != Some(receiver.source().target_slot().owner) {
        return Err("receiver ABI belongs to another target profile");
    }
    let function = facts
        .program
        .functions
        .iter()
        .find(|function| function.machine == facts.program.entry)
        .ok_or("receiver lost its admitted function")?;
    use target_bound_program::hosted_receiver::{ReceiverArgumentInput, validate_entry_arguments};
    validate_entry_arguments(
        ReceiverArgumentInput {
            target,
            admission: facts.admission.entry_facts(),
            function,
            abi: abi.ok_or("receiver lost its legalized ABI")?,
        },
        receiver.source(),
        receiver.checked_entry(),
        receiver.private_entry_ram(),
    )
    .map_err(|_| "legalized entry arguments differ from the admitted receiver")
}
