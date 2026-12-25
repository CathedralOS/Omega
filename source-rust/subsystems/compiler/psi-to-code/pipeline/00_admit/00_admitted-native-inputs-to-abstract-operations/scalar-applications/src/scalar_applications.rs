// Mechanism:
// We evaluate build-time scalar applications for a canonical Terminal artifact
// against its target provider proposals and retain the live evaluation context
// in `ProductScalarCompletion` until the native driver knows the executable's
// final application roots and scalar demand. `prepare` scans the proposals to
// see whether any deployment carries `application_roots`, collects the target
// names marked `application_required`, and feeds a per-scope callback into
// `build_time_evaluation::scalars::prepare_scalar_applications`. For each
// target scope we verify that the proposal's `terminal_psi` identity matches
// the artifact, admit its provider selection, close the target's scalar address
// model, attach its immutable layout and carrier-layout facts, and wrap its
// selected provider plans in `TargetRealizedIntrinsics` so constant evaluation
// can bind sealed numeric imports. `complete` is the one-shot shortcut that
// immediately unwraps `ProductScalarCompletion` into `AdmittedScalarApplications`.
//
// Scope boundary:
// We only close scalar evaluation and sealed numeric catalog imports here.
// Host- or device-reviewed runtime intrinsics are never admitted during
// constant evaluation (`TargetRealizedIntrinsics::admit` passes `None` for
// every row's reviewed execution), so any non-numeric intrinsic demanded by an
// initializer is refused by `numeric_intrinsic_admission`.

//! Complete scalar values for an artifact, a deployment and its selected provider inputs.
//! The native driver determines which applications its entry demands. Product completion
//! retains its actual execution inputs and can extend them with newly selected roots.

pub use build_time_evaluation::scalars::CanonicalScalarEvaluationReceipt as EvaluationReceipt;
use psi_target_layouts::terminal_target_context;
use runtime_abi::target_carrier_layout;
use std::sync::Arc;
use target_provider_admission::TerminalTargetProviderProposal;

mod completed;
pub use completed::ProductScalarCompletion;

pub fn complete<'scope>(
    artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
    primary: impl Into<Option<&'scope str>>,
    demand: &[semantic_vocabulary::ScalarApplicationId],
    proposals: &[TerminalTargetProviderProposal],
    x86_fma: Option<target::AdmittedX86ScalarFmaProvider>,
    accounting: &mut impl Extend<build_time_evaluation::scalars::CanonicalScalarEvaluationReceipt>,
) -> Result<psi_scalar_applications::AdmittedScalarApplications, String> {
    prepare(artifact, primary, demand, proposals, x86_fma, accounting)
        .map(|completion| completion.completed.into_admitted())
}

/// Preserve the evaluated scope with its actual target adapters until the
/// executable's application roots and native scalar demand are available.
pub fn prepare<'scope>(
    artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
    primary: impl Into<Option<&'scope str>>,
    demand: &[semantic_vocabulary::ScalarApplicationId],
    proposals: &[TerminalTargetProviderProposal],
    x86_fma: Option<target::AdmittedX86ScalarFmaProvider>,
    accounting: &mut impl Extend<build_time_evaluation::scalars::CanonicalScalarEvaluationReceipt>,
) -> Result<ProductScalarCompletion, String> {
    let deployed = proposals
        .iter()
        .any(|proposal| proposal.application_roots.is_some());
    let scopes = proposals
        .iter()
        .filter(|proposal| proposal.application_required)
        .map(|proposal| proposal.target.to_string())
        .collect::<Vec<_>>();
    build_time_evaluation::scalars::prepare_scalar_applications(
        artifact,
        primary,
        deployed.then_some(scopes.as_slice()),
        demand,
        None,
        accounting,
        |scope| {
            let Some(scope) = scope else {
                return Ok(build_time_evaluation::scalars::ScalarScopeEvaluation {
                    application_roots: None,
                    targets: None,
                    providers: psi_provider_selections::admit_provider_installation(
                        artifact.view(),
                        &[],
                    )
                    .map_err(|error| format!("unscoped scalar provider installation: {error:?}"))?,
                    address_model: Ok(None),
                    carrier_layout: None,
                    layout_target: None,
                    import_realizations: None,
                });
            };
            let proposal = proposals
                .iter()
                .find(|proposal| proposal.target.as_ref() == scope)
                .ok_or_else(|| format!("scalar checking has no provider inputs for {scope}"))?;
            if proposal.terminal_psi != artifact.view().identity() {
                return Err("scalar application roots belong to another artifact".into());
            }
            let selection = proposal
                .selection
                .as_ref()
                .map_err(|reasons| reasons.join("; "))?;
            let providers = selection.admit(artifact.view(), scope)?;
            let profile = target::TargetProfile::from_canonical_target_name(scope)
                .map_err(|diagnostic| diagnostic.message)?;
            let realizations =
                TargetRealizedIntrinsics::retain(artifact, selection, profile, x86_fma)?;
            let address_model =
                target::TargetSemantics::close_address_model(profile).map(|model| {
                    semantic_vocabulary::ScalarAddressModel {
                        target: scope.into(),
                        carrier: model.carrier(),
                        semantics_version: model.semantics_version(),
                        commitment: model.commitment(),
                    }
                });
            Ok(build_time_evaluation::scalars::ScalarScopeEvaluation {
                application_roots: proposal.application_roots.clone(),
                layout_target: Some(
                    profile
                        .layout_target_facts()
                        .ok_or("scalar evaluation target has no immutable layout catalogue")?,
                ),
                targets: Some(terminal_target_context(artifact.view(), scope)),
                providers,
                import_realizations: Some(realizations),
                address_model: Ok(address_model),
                carrier_layout: profile.native_realization().map(target_carrier_layout),
            })
        },
    )
    .map(|completed| ProductScalarCompletion {
        completed,
        proposals: proposals.to_vec(),
    })
}

/// The numeric catalog operations the scope's target selection realizes.
///
/// An initializer can call a sealed numeric declaration outside the runtime
/// entry's reach. Both that declaration and an authored provider selection
/// must have a realization on the selected target. Feature-dependent operations
/// also require the product's admitted deployment features.
pub(super) struct TargetRealizedIntrinsics {
    profile: target::TargetProfile, // Target profile governing numeric realization and feature support.
    x86_fma: Option<target::AdmittedX86ScalarFmaProvider>, // Admitted FMA provider when the deployment enables x86 scalar FMA.
    artifact: Arc<terminal_codec::CanonicalTerminalArtifact>, // Canonical artifact whose boundary-machine identities we resolve.
    selected: build_providers::selections::SelectedProviderPlanFacts, // Selected provider plans for this target scope.
}

impl TargetRealizedIntrinsics {
    fn retain(
        artifact: &Arc<terminal_codec::CanonicalTerminalArtifact>,
        selection: &target_provider_admission::TerminalTargetProviderSelection,
        profile: target::TargetProfile,
        x86_fma: Option<target::AdmittedX86ScalarFmaProvider>,
    ) -> Result<Self, String> {
        let selected = build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(
            selection.plans.clone(),
        )?;
        Ok(Self {
            profile,
            x86_fma,
            artifact: Arc::clone(artifact),
            selected,
        })
    }
}

impl build_time_evaluation::scalars::TargetImportRealizations for TargetRealizedIntrinsics {
    type Admitted = AdmittedIntrinsics;

    fn admit(
        &self,
        imports: &[semantic_vocabulary::BoundaryMachineId],
    ) -> Result<AdmittedIntrinsics, String> {
        use numeric_intrinsic_admission as admission;
        let module = self.artifact.view().module();
        // Catalog admission matches selected rows by callable identity. An
        // import with no identity cannot match one and stays unrealized.
        let mut demanded = imports
            .iter()
            .filter_map(|slot| {
                let boundary = terminal_psi::find_boundary_machine(
                    &module.interfaces.boundary_machines,
                    *slot,
                )?;
                module
                    .identities
                    .text(boundary.identity)
                    .filter(|identity| !identity.is_empty())
                    .map(str::to_owned)
            })
            .collect::<Vec<_>>();
        demanded.sort_unstable();
        demanded.dedup();
        // Constant evaluation holds no host or device review, so no row
        // carries a reviewed execution: numeric rows close their sealed
        // meaning through the catalog and any other demanded intrinsic is
        // refused by the admission below.
        let unreviewed = self
            .selected
            .plans()
            .iter()
            .map(|plan| vec![None; plan.rows.len()])
            .collect::<Vec<_>>();
        let intrinsics = admission::admit_terminal_intrinsics(
            self.artifact.view().into(),
            &self.selected,
            self.selected
                .plans()
                .iter()
                .zip(&unreviewed)
                .map(
                    |(declaration, executions)| admission::CompilerIntrinsicPlanProvenance {
                        plan: declaration,
                        semantic_schema: &declaration.schema,
                        row_executions: executions,
                    },
                ),
            &demanded,
        )
        .and_then(|admitted| {
            admitted.with_direct_numeric(
                self.artifact.view().into(),
                imports,
                self.profile,
                self.x86_fma,
            )
        })
        .map_err(|diagnostics| {
            diagnostics
                .into_iter()
                .map(|diagnostic| diagnostic.message)
                .collect::<Vec<_>>()
                .join("; ")
        })?;
        Ok(AdmittedIntrinsics(intrinsics))
    }
}

pub(super) struct AdmittedIntrinsics(numeric_intrinsic_admission::AdmittedTerminalIntrinsics);

impl build_time_evaluation::scalars::AdmittedImportRealizations for AdmittedIntrinsics {
    fn realizes(&self, boundary: semantic_vocabulary::BoundaryMachineId) -> bool {
        self.0.realizes(boundary)
    }

    fn bind(
        &self,
        instance: &mut terminal_interpreter::TerminalInstance<'_, '_>,
    ) -> Result<(), String> {
        let operations = self
            .0
            .operations_for(instance.program().execution_identity())
            .map_err(|reason| format!("constant evaluation intrinsic binding: {reason}"))?;
        for &(slot, operation) in operations {
            interpreter_numeric_imports::bind_numeric_import_slot(instance, slot, operation)
                .map_err(|reason| format!("constant evaluation intrinsic binding: {reason:?}"))?;
        }
        Ok(())
    }
}
