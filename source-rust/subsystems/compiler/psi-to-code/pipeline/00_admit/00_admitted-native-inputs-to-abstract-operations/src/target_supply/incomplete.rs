// Support module for `target_supply` that validates supplied providers on an
// incomplete deployment row and renders missing-provider diagnostics.
use diagnostics::Diagnostic;

/// Missing requirements and the selected providers joined to this publication.
/// Diagnostic names come from the source that declared each requirement.
#[derive(Debug)]
pub struct MissingTargetSupplies {
    pub(crate) review: Option<std::sync::Arc<crate::package_review::PackageTargetReview>>,
    pub(crate) target: target::TargetProfile, // Deployment target lacking one or more providers.
    pub(crate) artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>, // Published artifact whose requirements went unsatisfied.
    pub(crate) rows: std::sync::Arc<crate::SelectedProviderRealization>, // Partial provider realization that was supplied for `target`.
    pub(crate) requirements: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Option<std::sync::Arc<str>>,
    )>, // Unsatisfied boundaries paired with optional source labels.
}

impl MissingTargetSupplies {
    /// Check the supplied providers and entry on their target before Build decides
    /// whether this deployment must fill the remaining requirements.
    pub(crate) fn validate_declared_row(
        &self,
        settings: &crate::published_application::NativeApplicationSettings<'_>,
    ) -> Result<(), Vec<Diagnostic>> {
        let artifact = self.artifact.view();
        let module = artifact.module();
        let target = self.target.target_name();
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
            ]
        };
        let mut proposal = self
            .rows
            .provider_proposal(artifact, settings.optimizations.identity())
            .ok_or_else(|| {
                refuse("an incomplete deployment lost its target provider rows".to_owned())
            })?;
        let scalar = &module.scalars.scalar_applications;
        // With no scalar conditions, admitting the supplied provider selection
        // suffices; otherwise we still run constant checking over the entry
        // roots so scalar errors surface before Build treats the row as incomplete.
        if scalar.conditions.is_empty() {
            return proposal
                .selection
                .as_ref()
                .map_err(|reasons| refuse(reasons.join("; ")))?
                .admit(artifact, target)
                .map(|_| ())
                .map_err(refuse);
        }
        let entries: Vec<semantic_vocabulary::MachineId> =
            match module.program_entry_contract(target) {
                Ok(contract) => vec![contract.entry],
                Err(_)
                    if module.interfaces.program_entry_contracts.is_empty()
                        && module
                            .machines
                            .iter()
                            .any(|machine| !machine.blocks.is_empty()) =>
                {
                    module
                        .machines
                        .iter()
                        .filter(|machine| !machine.blocks.is_empty())
                        .map(|machine| machine.id)
                        .collect()
                }
                Err(reason) => return Err(refuse(reason)),
            };
        let mut roots = Vec::with_capacity(entries.len());
        for entry in entries {
            let root = scalar
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(entry))
                .ok_or_else(|| {
                    refuse("the Build row's entry has no checked declaration".to_owned())
                })?;
            roots.push(root);
        }
        // Scalar completion adds the admitted providers to this entry's proof scope.
        proposal.application_roots = Some(roots);
        crate::scalar_applications::complete(
            &self.artifact,
            target,
            &[],
            &[proposal],
            settings.x86_scalar_fma_provider,
            &mut Vec::new(),
        )
        .map(|_| ())
        .map_err(|reason| refuse(format!("constant checking: {reason}")))
    }
}

impl From<MissingTargetSupplies> for Vec<Diagnostic> {
    fn from(missing: MissingTargetSupplies) -> Self {
        let target = missing.target.target_name();
        let module = missing.artifact.view().module();
        missing.requirements.into_iter().map(|(boundary, label)| {
            // Both source and reopened publications carry unique callable identities.
            // Hide lowering's numeric disambiguator only when rendering the diagnostic.
            let label = label.as_deref().map(|identity| {
                identity
                    .rsplit_once('#')
                    .filter(|(_, ordinal)| {
                        !ordinal.is_empty() && ordinal.bytes().all(|byte| byte.is_ascii_digit())
                    })
                    .map_or(identity, |(name, _)| name)
            });
            let partial_service_selected = module
                .boundary_machine(boundary)
                .and_then(|row| row.owning_service)
                .and_then(|service_id| module.interfaces.services.iter().find(|service| service.id == service_id))
                .and_then(|service| module.identities.text(service.identity))
                .is_some_and(|service_name| {
                    missing.rows.provider_declarations().iter().any(|decl| {
                        decl.schema.declaration.identity_text(decl.schema.declaration.trait_name) == service_name
                    })
                });
            let message = match label {
                Some(label) if partial_service_selected => format!(
                    "boundary requirement `{label}` has no provider on target `{target}`: no provider is selected for boundary requirement `{label}` and the target package declares no default"
                ),
                Some(label) => format!("boundary requirement `{label}` has no provider on target `{target}`: the Build selects none and the target package declares no default"),
                None => match module
                    .boundary_machine(boundary)
                    .and_then(|row| module.identities.text(row.identity))
                    .filter(|identity| !identity.is_empty())
                {
                    Some(identity) => format!(
                        "reached boundary {} (`{identity}`) has no normalized chosen provider or exact native leaf on target `{target}`",
                        boundary.get()
                    ),
                    None => format!(
                        "reached boundary {} has no normalized chosen provider or exact native leaf on target `{target}`",
                        boundary.get()
                    ),
                },
            };
            Diagnostic::error(message).with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
        }).collect()
    }
}
