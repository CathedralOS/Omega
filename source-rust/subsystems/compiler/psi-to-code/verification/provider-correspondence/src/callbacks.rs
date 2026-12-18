// Matches native callback placements to their owning registrar operation and
// retained body in the published Psi artifact for later admission and lowering.

pub use provider_cohorts::placements::{
    BoundCallbackPrivateMaterialization, NativeCallbackEntryParameter, NativeCallbackPlacement,
    PrivateCallbackDestinationApplication,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallbackThunkArtifact {
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    entry: semantic_vocabulary::MachineId,
    parameter_formals: Vec<u32>, // Dense semantic formal ordinals in runtime parameter order.
}

impl TerminalCallbackThunkArtifact {
    pub fn for_application(
        artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
        application_index: u32,
    ) -> Result<Self, &'static str> {
        let module = artifact.semantic_module();
        let application = module
            .callback_application(application_index)
            .ok_or("Terminal callback thunk has no retained application")?;
        let mut bodies = module.machines.iter().filter(|machine| {
            machine.declaration.as_ref().is_some_and(|declaration| {
                declaration.same_identity_as(
                    &module.identities,
                    &application.body,
                    &module.identities,
                )
            })
        });
        let body = bodies
            .next()
            .ok_or("Terminal callback application has no exact retained body")?;
        if bodies.next().is_some() {
            return Err("Terminal callback application has ambiguous retained bodies");
        }
        let entry = body.id;
        let parameter_formals = body.runtime_parameter_formals()?;
        Ok(Self {
            artifact,
            entry,
            parameter_formals,
        })
    }

    pub fn artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        &self.artifact
    }

    pub fn parameter_formals(&self) -> &[u32] {
        &self.parameter_formals
    }

    pub const fn entry(&self) -> semantic_vocabulary::MachineId {
        self.entry
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCallbackOccurrenceProposal {
    placement_index: usize, // Private callback thunk placement index within the caller's Terminal program.
    application_index: u32,
    terminal_operation: semantic_vocabulary::OperationId,
    callback_thunk_identity: function_identity::MachineFunctionIdentity,
    callback_thunk_artifact: TerminalCallbackThunkArtifact,
    boundary_entry_plan: calling_conventions::BoundaryEntryPlan,
    entry_parameters: Vec<NativeCallbackEntryParameter>,
}

impl TerminalCallbackOccurrenceProposal {
    pub const fn new(
        placement_index: usize,
        application_index: u32,
        terminal_operation: semantic_vocabulary::OperationId,
        callback_thunk_identity: function_identity::MachineFunctionIdentity,
        callback_thunk_artifact: TerminalCallbackThunkArtifact,
        boundary_entry_plan: calling_conventions::BoundaryEntryPlan,
        entry_parameters: Vec<NativeCallbackEntryParameter>,
    ) -> Self {
        Self {
            placement_index,
            application_index,
            terminal_operation,
            callback_thunk_identity,
            callback_thunk_artifact,
            boundary_entry_plan,
            entry_parameters,
        }
    }

    pub const fn application_index(&self) -> u32 {
        self.application_index
    }

    pub const fn boundary_entry_plan(&self) -> &calling_conventions::BoundaryEntryPlan {
        &self.boundary_entry_plan
    }

    pub fn entry_parameters(&self) -> &[NativeCallbackEntryParameter] {
        &self.entry_parameters
    }

    pub const fn placement_index(&self) -> usize {
        self.placement_index
    }

    pub const fn terminal_operation(&self) -> semantic_vocabulary::OperationId {
        self.terminal_operation
    }

    pub const fn callback_thunk_identity(&self) -> function_identity::MachineFunctionIdentity {
        self.callback_thunk_identity
    }

    pub const fn callback_thunk_artifact(&self) -> &TerminalCallbackThunkArtifact {
        &self.callback_thunk_artifact
    }
}

pub fn validate_callback_thunk_joins(
    caller: terminal_codec::TerminalArtifactView<'_>,
    occurrences: &[TerminalCallbackOccurrenceProposal],
) -> Result<(), &'static str> {
    let module = caller.module();
    for occurrence in occurrences {
        let thunk = occurrence.callback_thunk_artifact();
        if thunk.artifact().view().identity() != caller.identity() {
            return Err("callback thunk must select a body in its caller's Terminal program");
        }
        let application = module
            .callback_application(occurrence.application_index)
            .ok_or("callback thunk has no portable application")?;
        let registrar = module
            .machine(application.registrar_machine)
            .and_then(|machine| {
                machine
                    .operations()
                    .find(|operation| operation.id == application.registrar)
            });
        if !registrar.is_some_and(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::BoundaryCall { .. }
            )
        }) {
            return Err("callback application lost its exact owning registrar machine");
        }
        let body = thunk.artifact().semantic_module();
        let declaration = body
            .machine(thunk.entry())
            .and_then(|machine| machine.declaration.as_ref())
            .ok_or("callback thunk has no entry declaration")?;
        let expected_function = function_identity::MachineFunctionIdentity::callback_thunk(
            caller.identity(),
            occurrence.placement_index(),
        );
        if !declaration.same_identity_as(&body.identities, &application.body, &module.identities)
            || application.registrar != occurrence.terminal_operation()
            || expected_function != Some(occurrence.callback_thunk_identity())
        {
            return Err(
                "callback thunk body or function identity drifted from its retained placement",
            );
        }
    }
    Ok(())
}
