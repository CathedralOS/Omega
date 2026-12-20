// Authenticated return-value custody transferred from a completed component `TerminalInstance` to its caller.

use semantic_vocabulary::MachineId;
use terminal_psi::TerminalPsiIdentity;

use super::{TerminalInstance, TerminalInstanceError};
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::results::TerminalExecutionResult;

pub(crate) struct ComponentOwnedReturn<'host, 'artifact> {
    provider: TerminalPsiIdentity,
    candidate: MachineId,
    instance_namespace: u64,
    value: TerminalExecutionResult,
    owner: TerminalInstance<'host, 'artifact>, // Kept closed and alive until `acknowledge` reclaims its bindings and effects.
}

impl<'host, 'artifact> ComponentOwnedReturn<'host, 'artifact> {
    pub(crate) const fn provider(&self) -> TerminalPsiIdentity {
        self.provider
    }
    pub(crate) const fn candidate(&self) -> MachineId {
        self.candidate
    }
    pub(crate) const fn instance_namespace(&self) -> u64 {
        self.instance_namespace
    }
    pub(crate) const fn value(&self) -> &TerminalExecutionResult {
        &self.value
    }

    pub(crate) fn execution(&self) -> &crate::engine::execution::TerminalExecution<'artifact> {
        self.owner
            .execution
            .as_ref()
            .expect("completed component owns its execution")
    }

    pub(crate) fn returned_claims(&self) -> Option<&[terminal_psi::StructuralResultClaimBinding]> {
        self.owner
            .execution
            .as_ref()
            .map(|execution| execution.returned_claims.as_slice())
    }

    pub(crate) fn acknowledge(
        self,
    ) -> (TerminalExecutionResult, TerminalInstance<'host, 'artifact>) {
        let Self { value, owner, .. } = self;
        (value, owner)
    }
}

impl<'host, 'artifact> TerminalInstance<'host, 'artifact> {
    pub(crate) fn into_component_return(
        mut self,
        selected: &psi_provider_selections::AdmittedComponentProvider,
    ) -> Result<ComponentOwnedReturn<'host, 'artifact>, (Self, TerminalInstanceError)> {
        // Validate the entire return contract before mutating `self` so any
        // rejection hands the unmodified `TerminalInstance` back to the caller.
        let verified = (|| {
            if self.closed || !self.invoked || self.program.terminal_psi() != selected.provider() {
                return Err("component return belongs to another or inactive producing instance");
            }
            let execution = self
                .execution
                .as_ref()
                .ok_or("component return lost its producing execution")?;
            if self.entry != selected.candidate()
                || !execution.call_stack.is_empty()
                || !execution.live_claims.is_empty()
                || !execution.live_affine_frontier.is_empty()
            {
                return Err("component return has unfinished activation or custody");
            }
            let value = execution
                .result
                .as_ref()
                .ok_or("component entry has not returned normally")?;
            match value {
                TerminalExecutionResult::Unit | TerminalExecutionResult::Scalar(_) => {}
                TerminalExecutionResult::Structural(returned) => {
                    let declaration = execution
                        .structural_types()
                        .get(&returned.value.structural_type)
                        .ok_or("component return lost its structural declaration")?;
                    let signature = execution
                        .program
                        .verified_machine(self.entry)
                        .map_err(|_| "component return lost its entry")?
                        .result
                        .structural()
                        .ok_or("component return lost its structural signature")?;
                    let borrowed = !signature.reference_sources.is_empty();
                    let claims = &execution.returned_claims;
                    let borrowed_claims = borrowed
                        && !claims.is_empty()
                        && signature.multiplicity == terminal_psi::StructuralMultiplicity::Affine
                        && declaration.nominal_cleanup.is_none()
                        && !declaration.descriptor_cleanup;
                    if returned
                        .value
                        .qualifications
                        .iter()
                        .any(|domain| selected.result_membership(*domain).is_none())
                        || returned.value.projected_qualifications
                            != signature.projected_qualifications
                        || (!borrowed && !returned.value.projected_qualifications.is_empty())
                        || !returned.value.path.is_empty()
                        || (!declaration.owns_linear_claim
                            && !declaration.no_code_affine_cleanup
                            && !borrowed_claims)
                    {
                        return Err(
                            "internal compiler error: component return requires a checked claim, membership, or cleanup transfer type",
                        );
                    }
                    if declaration.owns_linear_claim {
                        if claims.len() != 1
                            || !claims[0].path.is_empty()
                            || returned.claims != [claims[0].claim]
                        {
                            return Err(
                                "linear component return lacks its exact whole owned claim",
                            );
                        }
                    } else if borrowed_claims {
                        if !claims
                            .iter()
                            .map(|binding| binding.claim)
                            .eq(returned.claims.iter().copied())
                            || claims.iter().any(|binding| binding.path.is_empty())
                        {
                            return Err("component return lost a projected linear claim");
                        }
                    } else if !claims.is_empty() || !returned.claims.is_empty() {
                        return Err("nonlinear component return carries unexpected claims");
                    }
                    let direct_opaque_match = !borrowed
                        && matches!(
                            execution.structural_host_atoms.get(
                                &crate::boundary::values::StructuralRuntimePlace::from(
                                    &returned.value
                                ),
                            ),
                            Some(
                                crate::storage::structural_storage::HostStructuralPayload::Opaque(
                                    identity
                                )
                            ) if *identity == returned.value.opaque_identity
                        );
                    if !borrowed
                        && !direct_opaque_match
                        && !execution.structural_host_atoms.values().any(|payload| {
                            matches!(payload,
                crate::storage::structural_storage::HostStructuralPayload::Opaque(identity)
                if *identity == returned.value.opaque_identity)
                        })
                    {
                        return Err(
                            "internal compiler error: component return requires concrete structural storage transfer",
                        );
                    }
                }
                TerminalExecutionResult::ScalarCase(_) if execution.returned_claims.is_empty() => {}
                TerminalExecutionResult::ScalarCase(_)
                | TerminalExecutionResult::ScalarArray(_) => {
                    return Err(
                        "internal compiler error: component return requires a case or array storage transfer type",
                    );
                }
            }
            execution
                .local_structural_identities
                .exposure_namespace
                .ok_or("component return has no live instance identity namespace")
        })();
        let namespace = match verified {
            Ok(namespace) => namespace,
            Err(reason) => {
                return Err((
                    self,
                    TerminalInstanceError::Execution(
                        TerminalInterpretError::UnsupportedSemanticVariant(reason),
                    ),
                ));
            }
        };
        let value = self
            .execution
            .as_mut()
            .and_then(|execution| execution.result.take())
            .expect("the completed instance was authenticated without mutation");
        self.closed = true;
        Ok(ComponentOwnedReturn {
            provider: selected.provider(),
            candidate: selected.candidate(),
            instance_namespace: namespace,
            value,
            owner: self,
        })
    }
}
