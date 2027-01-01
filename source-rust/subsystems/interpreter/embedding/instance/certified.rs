// Certified execution dispatch (`CertifiedPsi`, `CertifiedStep`) and progress-checked `TerminalInstance` invocation.

use super::*;
use crate::{TerminalArtifactInterpretError, TerminalScalarValue, TerminalStructuralInputs};
use semantic_vocabulary::PlaceId;
use terminal_psi::StructuralAffineDiscard;

/// A checked, resumable program with no external import or completion demands.
/// The state and entry remain private for the lifetime of the program.
///
/// ```compile_fail
/// use terminal_interpreter::CertifiedPsi;
/// fn forge<'a>(execution: CertifiedPsi<'a>) -> CertifiedPsi<'a> {
///     CertifiedPsi { execution: execution.execution }
/// }
/// ```
pub struct CertifiedPsi<'artifact> {
    execution: TerminalExecution<'artifact>,
}

impl CertifiedPsi<'static> {
    /// Recompute admission on the authorized image. Producer trust and an
    /// earlier successful launch cannot substitute for this installation.
    pub fn start_artifact(
        artifact: &psi_authorization::AuthorizedTerminalArtifact,
        scalar_arguments: &[TerminalScalarValue],
        structural_inputs: TerminalStructuralInputs<'_>,
    ) -> Result<Self, TerminalArtifactInterpretError> {
        let execution = TerminalProgram::retain_authorized(artifact).start_execution(
            scalar_arguments,
            structural_inputs,
            None,
        )?;
        Ok(Self { execution })
    }
}

impl CertifiedPsi<'_> {
    /// Resume exactly this frame. Raw starts exclude provider demands, so
    /// the caller's handler cannot replace an installed component.
    pub fn resume(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        CertifiedStep {
            execution: &mut self.execution,
            handler,
            components: &mut ComponentBindings::new(),
        }
        .dispatch(meter)
    }

    pub fn effects(&self) -> &[TerminalEffect] {
        self.execution.effects()
    }

    /// Returns the leaf-allocated byte memory arena if this execution has
    /// touched byte memory (`None` for pure scalar runs).
    pub fn mem_arena(&self) -> Option<&crate::mem_arena::PsiMemArena> {
        self.execution.mem_arena()
    }

    /// Lazily allocates and returns the leaf-allocated byte memory arena.
    pub fn mem_arena_mut(&mut self) -> &mut crate::mem_arena::PsiMemArena {
        self.execution.mem_arena_mut()
    }

    /// Resets only the dirty prefix of the byte memory arena (O(1) no-op if
    /// never allocated).
    pub fn reset_mem_arena(&mut self) {
        self.execution.reset_mem_arena();
    }

    pub fn processor_state(&self) -> Option<&crate::TerminalProcessorStateEnvironment> {
        self.execution.processor_state()
    }

    pub fn x86_flags(&self) -> Option<crate::TerminalX86FlagsEnvironment> {
        self.execution.x86_flags()
    }

    pub fn live_affine_frontier(&self) -> impl Iterator<Item = &StructuralAffineDiscard> + '_ {
        self.execution.live_affine_frontier()
    }

    pub fn live_affine_discard_at(&self, place: PlaceId) -> Option<&StructuralAffineDiscard> {
        self.execution.live_affine_discard_at(place)
    }

    pub fn bind_provider_storage(
        &mut self,
        input: crate::TerminalProviderStorageInput,
    ) -> Result<(), crate::TerminalProviderStorageRejection> {
        self.execution.bind_provider_storage(input)
    }

    pub fn take_returned_provider_storage(
        &mut self,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<crate::TerminalReturnedProviderStorage, String> {
        self.execution.take_returned_provider_storage(path)
    }
}

/// Exclusive borrows bind the selected frame, handler and component table
/// together. There is no constructor accepting a caller's admission bit.
pub(crate) struct CertifiedStep<'step, 'host, 'artifact, H> {
    execution: &'step mut TerminalExecution<'artifact>, // Exclusive borrow ties one frame to one dispatch step.
    handler: &'step mut H,
    components: &'step mut ComponentBindings<'host, 'artifact>,
}

impl<'step, 'host, 'artifact, H> CertifiedStep<'step, 'host, 'artifact, H> {
    pub(crate) fn into_parts(
        self,
    ) -> (
        &'step mut TerminalExecution<'artifact>,
        &'step mut H,
        &'step mut ComponentBindings<'host, 'artifact>,
    ) {
        (self.execution, self.handler, self.components)
    }
}

/// Cached only in the owner that was checked. Successful binding changes
/// clear this value, including installation at a reserved readiness pause.
pub(super) struct CheckedProgress {
    entry: semantic_vocabulary::MachineId,
    scope: psi_provider_selections::ProgressScope,
}

impl TerminalInstance<'_, '_> {
    pub(super) fn invoke_in_scope(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
        scope: psi_provider_selections::ProgressScope,
    ) -> Result<TerminalExecutionStatus, TerminalInstanceError> {
        if self.closed {
            return Err(TerminalInstanceError::Closed);
        }
        if self.discard.is_some() {
            return Err(TerminalInstanceError::Discarded);
        }
        let missing = self
            .unbound_imports()
            .filter(|boundary| {
                self.execution
                    .as_ref()
                    .and_then(|execution| execution.boundary_supplies.get(boundary))
                    != Some(&crate::boundary::effects::AdmittedBoundarySupply::DeferredComponent)
            })
            .collect::<Vec<_>>();
        if !missing.is_empty() {
            return Err(TerminalInstanceError::UnboundImports { missing });
        }
        let missing = self.unbound_external_completions().collect::<Vec<_>>();
        if !missing.is_empty() {
            return Err(TerminalInstanceError::UnboundExternalCompletions { missing });
        }
        let execution = self
            .execution
            .as_mut()
            .ok_or(TerminalInstanceError::Closed)?;
        if !self
            .checked_progress
            .as_ref()
            .is_some_and(|proof| proof.entry == self.entry && proof.scope == scope)
        {
            if let Some(failure) = self
                .program
                .invocation_progress_failure(
                    execution,
                    self.entry,
                    scope,
                    self.components
                        .values()
                        .map(TerminalComponentBinding::selected),
                    |site| {
                        self.bindings
                            .get(&site.site().boundary)
                            .is_some_and(|binding| {
                                binding
                                    .adapter
                                    .serves_build_transfer(self.program.execution_identity(), site)
                            })
                    },
                )
                .map_err(TerminalInstanceError::Execution)?
            {
                return Err(TerminalInstanceError::Synchronization(failure));
            }
            self.checked_progress = Some(CheckedProgress {
                entry: self.entry,
                scope,
            });
        }
        self.invoked = true;
        let status = CertifiedStep {
            execution: &mut *execution,
            handler: &mut ImportDispatch {
                bindings: &mut self.bindings,
                storage_resolver: self.storage_resolver.as_deref(),
                runtime_callable_dispatcher: self.runtime_callable_dispatcher.as_deref(),
            },
            components: &mut self.components,
        }
        .dispatch(meter)
        .map_err(TerminalInstanceError::Execution);
        // Settle call observations into result custody only on normal completion;
        // keep them across work-budget pauses and drop them on any crash or error.
        if let Some(observations) = execution.call_observations.as_mut() {
            match &status {
                Ok(TerminalExecutionStatus::Complete(_)) => {
                    observations
                        .finish(execution.account.as_ref())
                        .map_err(TerminalInstanceError::Execution)?;
                }
                Ok(TerminalExecutionStatus::SponsorExhausted(_)) => {}
                _ => execution.call_observations = None,
            }
        }
        status
    }
}
