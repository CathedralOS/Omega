//! Compile each selected supplier root under its package's providers, then publish its callable image.
mod settlement;
pub(crate) use settlement::ComponentCall;

use crate::driver::inputs::components::VerifiedSuppliers;
use diagnostics::Diagnostic;
use provider_admission::realization_error;
use provider_realization::NativeApplicationSettings;
use std::sync::Arc;
use target_bound_proposal::{
    ComponentImport, RetainedTerminalArtifact, TerminalNativeRealizationProposal,
};

pub(crate) struct Export<'a> {
    import: &'a ComponentImport,
    index: usize,
    plan: &'a build_providers::plans::ProviderPlan,
    retained: RetainedTerminalArtifact,
    permissions: provider_admission::TerminalAuthorityPermissionPolicy,
}

pub(crate) fn bind<'a>(
    receiver: &'a TerminalNativeRealizationProposal,
    receiver_module: &terminal_psi::TerminalModule,
    execution: &target_bound_program::PreparedNativeExecution,
    suppliers: &VerifiedSuppliers,
) -> Result<Vec<Export<'a>>, Vec<Diagnostic>> {
    let mut exports = Vec::new();
    for import in receiver.component_imports() {
        let plan = receiver
            .providers()
            .selection
            .plans()
            .iter()
            .find(|plan| plan.identity_digest() == import.plan())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("component import lost its selected provider plan")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
                ]
            })?;
        let supplier = plan
            .provider_type_package_identity
            .and_then(|package| crate::driver::inputs::components::supplier(suppliers, package))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("component import lost its supplier Product")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
                ]
            })?;
        if supplier.component != *import.component() {
            return Err(vec![
                Diagnostic::error("component import differs from its verified supplier")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
            ]);
        }
        let mut effective_exclusions = supplier.exclusions.clone();
        if !receiver.behavior_exclusions().is_empty() {
            let supplier_module = supplier
                .selection
                .published_authorization()
                .shared_artifact()
                .semantic_module();
            effective_exclusions.extend(
                receiver
                    .behavior_exclusions()
                    .project_to_supplier(receiver_module, supplier_module)?,
            );
        }
        for (index, selected) in import.calls().iter().enumerate() {
            if !execution
                .scope()
                .reach()
                .contains_boundary(selected.receiving_boundary())
            {
                continue;
            }
            let (retained, permissions) =
                provider_realization::bind(provider_realization::ComponentExportBinding {
                    selection: &supplier.selection,
                    selected,
                    settings: NativeApplicationSettings {
                        application: Default::default(),
                        optimizations: &supplier.optimizations,
                        x86_features: supplier.x86_features,
                        x86_scalar_fma_provider: supplier.x86_scalar_fma_provider,
                    },
                    behavior_exclusions: &effective_exclusions,
                })?;
            exports.push(Export {
                import,
                index,
                plan,
                retained,
                permissions,
            });
        }
    }
    Ok(exports)
}

/// Physical images and optional replay inputs from all reached exports in this construction.
pub(crate) struct Emission<'request> {
    pub(crate) clock: &'request crate::driver::observations::NativeTimings,
    pub suppliers: &'request VerifiedSuppliers,
    pub isolated_execution_grant: Option<&'request provider_admission::IsolatedExecutionGrant>,
    pub authority: &'request provider_admission::TerminalAuthorityPolicy,
    pub permissions: &'request Option<provider_admission::TerminalAuthorityPermissionPolicy>,
    pub scalar_receipts:
        &'request mut Vec<provider_realization::scalar_applications::EvaluationReceipt>,
    pub retain_stage_inputs: bool,
    pub products: Vec<Arc<native_artifact::NativeComponentProduct>>,
    pub exclusion_receipts: Vec<Arc<native_behavior_exclusions::BehaviorExclusionReceipt>>,
    pub originals: Vec<(
        [u8; 32],
        Box<published_object_verification::RetainedPhysicalInputs>,
    )>,
}

impl Emission<'_> {
    fn record(
        &mut self,
        product: &Arc<native_artifact::NativeComponentProduct>,
        receipt: &Arc<native_behavior_exclusions::BehaviorExclusionReceipt>,
        originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
    ) -> Result<(), Vec<Diagnostic>> {
        let slot = *product.locator().slot_commitment();
        let previous = self
            .products
            .iter()
            .find(|other| *other.locator().slot_commitment() == slot);
        if previous.is_some_and(|other| {
            other.locator() != product.locator() || other.description() != product.description()
        }) {
            return Err(realization_error(
                "component emission",
                "a shared export has inconsistent physical products",
            ));
        }
        if let Some(originals) = originals {
            self.originals.push((slot, originals));
        }
        self.products.push(Arc::clone(product));
        self.exclusion_receipts.push(Arc::clone(receipt));
        Ok(())
    }
}

pub(crate) fn emit<'a>(
    emission: &mut Emission<'_>,
    receiver: &TerminalNativeRealizationProposal,
    exports: &'a [Export<'a>],
) -> Result<Vec<ComponentCall<'a>>, Vec<Diagnostic>> {
    let mut calls = Vec::new();
    for export in exports {
        let retained = &export.retained;
        let artifact = retained.shared_artifact();
        let proposal = retained.native_realization_proposal();
        let call = export
            .import
            .native_call(
                export.index,
                retained,
                export.plan,
                &receiver.boundary_applications().calling,
            )
            .map_err(|why| {
                vec![
                    Diagnostic::error(why)
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
                ]
            })?;
        // Check this supplier before either a cache hit or fresh lowering.
        let execution =
            provider_realization::bind(provider_realization::ProgramExecutionPreparation {
                proposal,
                authorization: retained.authorization(),
            })?;
        crate::driver::synchronization::admit(
            artifact.semantic_module(),
            execution.scope().reach().machines(),
            provider_admission::ExecutionEngine::Native,
        )?;
        // A diamond can reach the same receiving slot and provider export more than once.
        // Rejoin its checked occurrence only when the existing receipt also covers
        // this proposal's exclusion set; otherwise verify under the stricter policy.
        let required_canonical =
            native_behavior_exclusions::CanonicalBehaviorExclusionSet::from_behavior_exclusions(
                proposal.behavior_exclusions(),
                artifact.semantic_module(),
            )?;
        if let Some((product, receipt)) = emission
            .products
            .iter()
            .zip(&emission.exclusion_receipts)
            .find(|(product, receipt)| {
                product.selection() == call.selection()
                    && product.application() == call.application()
                    && product.artifact().manifest().identity() == artifact.manifest().identity()
                    && receipt.exclusions().covers(&required_canonical)
            })
        {
            calls.push(ComponentCall::join(
                Arc::clone(product),
                Arc::clone(receipt),
                call,
                export.plan,
                receiver.providers().selection.identities(),
            )?);
            continue;
        }
        let scalars = crate::driver::inputs::scalars::complete(
            artifact,
            proposal,
            execution.scope().reach().scalar_application_demand(),
            emission.scalar_receipts,
        )?;
        let selected = proposal.post_terminal_optimizations().selections();
        let (abstract_input, prepared) = provider_realization::abstract_lowering::lower(
            provider_realization::abstract_lowering::NativeRootLowering {
                proposal,
                inputs: provider_realization::abstract_lowering::RetainedNativeProviderInputs {
                    execution: &execution,
                    optimization_selections: selected,
                    accepted_package_permissions: &export.permissions,
                },
                private_entry_ram: &[],
                scalars: scalars.as_ref().map(|completed| {
                    provider_realization::abstract_lowering::NativeScalarApplications { completed }
                }),
            },
        )?;
        let dependencies = bind(
            proposal,
            artifact.semantic_module(),
            &execution,
            emission.suppliers,
        )?;
        let children = emit(emission, proposal, &dependencies)?;
        let mut settlements = prepared.program_settlements();
        settlements.extend(children.iter().map(ComponentCall::settlement));
        let child_exclusions: Vec<_> = children
            .iter()
            .map(ComponentCall::verified_exclusion)
            .collect();
        let mut admission = prepared.admission_request(
            &settlements,
            emission.authority,
            emission.permissions,
            emission.isolated_execution_grant,
            &[],
        );
        admission.verified_component_exclusions = &child_exclusions;
        let admitted = provider_realization::abstract_lowering::lower(
            provider_realization::abstract_lowering::NativeRealizationAdmission {
                input: abstract_input,
                artifact,
                request: &admission,
            },
        )?;
        let exclusion_receipt = admitted.behavior_exclusion_receipt.clone();
        let (target, evidence) = super::plan_callables::plan_callable(
            admitted,
            admission,
            selected,
            crate::driver::request::native_optimization_budget(),
            artifact,
            emission.retain_stage_inputs,
            emission.clock,
        )?;
        let physical =
            super::callable_objects::prepare_callable_physical(target, None, Vec::new())?;
        if !physical.body.stage.program().private_references.is_empty() {
            return Err(realization_error(
                "component export",
                "private callback references need their separately compiled bodies",
            ));
        }
        let inbound = export_ordinals(&call)?;
        let entry = entry_planning::plan(entry_planning::CallableEntryTransportPlanning {
            frame: &physical.body.stage.program().frame,
            installations: physical.body.stage.installations().for_entry_planning(),
            inbound: call.application().plan.plan(),
            inbound_ordinals: &inbound,
        })
        .map_err(|reason| realization_error("component entry ABI", reason))?;
        let entry = entry_planning::plan(entry_planning::CallableEntryBinding(entry));
        let entry = placement::encoding::encode(entry)
            .map_err(|reason| realization_error("component entry encoding", reason))?;
        let entry = placement::publish(entry)
            .map_err(|reason| realization_error("component entry layout", reason))?;
        let object = physical
            .bind(&Default::default())?
            .encode()?
            .publish_object()?;
        let slot = target::component_export_slot(
            artifact.view().identity().vocabulary_marker.get(),
            artifact.view().identity().program_fingerprint.as_bytes(),
            &call.application().commitment,
        );
        let function = image_emission::prepare_component_function_image(
            object.projection.into_object(),
            entry,
            slot,
        )
        .map_err(|why| vec![why])?;
        let image = image_emission::emit_component_shared_image(function)
            .map_err(|why| vec![why.diagnostic.clone()])?;
        let runtime = evidence
            .runtime
            .map_adapters(crate::driver::runtime::foreign_adapters::compile)
            .map_adapters(native_artifact::emit_runtime_adapter);
        let product = native_artifact::NativeComponentProduct::from_emitted(
            &call,
            image,
            runtime,
            evidence.authority,
            execution.selection(),
        )
        .map_err(|why| {
            vec![
                Diagnostic::error(why)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ComponentSupplyInvalid),
            ]
        })?;
        let exclusion_receipt = Arc::new(
            exclusion_receipt.with_realization_identity(*product.locator().identity_digest()),
        );
        let joined = ComponentCall::join(
            Arc::new(product),
            Arc::clone(&exclusion_receipt),
            call,
            export.plan,
            receiver.providers().selection.identities(),
        )?;
        emission.record(&joined.product, &exclusion_receipt, object.stage_originals)?;
        calls.push(joined);
    }
    Ok(calls)
}

fn export_ordinals(
    call: &target_bound_proposal::AdmittedNativeComponentCall<'_>,
) -> Result<Vec<u32>, Vec<Diagnostic>> {
    let selected = call.selection();
    let module = call.component().module();
    let boundary = module
        .boundary_machine(selected.provider_boundary())
        .ok_or_else(|| {
            realization_error("component entry ABI", "missing requirement declaration")
        })?;
    let body = module.machine(selected.candidate()).ok_or_else(|| {
        realization_error("component entry ABI", "missing selected supplier body")
    })?;
    if !boundary.has_valid_parameter_order()
        || boundary.scalar_parameters.len() != body.parameters.len()
        || boundary.structural_parameters.len() != body.structural_parameters.len()
    {
        return Err(realization_error(
            "component entry ABI",
            "export body and requirement formal lanes differ",
        ));
    }
    let projection = call
        .application()
        .call_projection()
        .map_err(|why| realization_error("component entry ABI", why))?;
    const UNASSIGNED_ORDINAL: u32 = u32::MAX;
    let mut ordinals: Vec<u32> = vec![UNASSIGNED_ORDINAL; boundary.parameter_order.len()];
    let mut populated = 0usize;
    for parameter in projection.parameters() {
        let calling_conventions::BoundaryNativeParameterOrigin::SemanticFormal { formal_ordinal } =
            parameter.origin
        else {
            return Err(realization_error(
                "component entry ABI",
                "private callback formals require component-owned thunks",
            ));
        };
        if parameter.native_ordinal == UNASSIGNED_ORDINAL {
            return Err(realization_error(
                "component entry ABI",
                "native parameter ordinal exceeds compact u32 table capacity",
            ));
        }
        let slot = ordinals.get_mut(formal_ordinal as usize).ok_or_else(|| {
            realization_error(
                "component entry ABI",
                "export formal roster differs from its calling application",
            )
        })?;
        if *slot == UNASSIGNED_ORDINAL {
            populated += 1;
        }
        *slot = parameter.native_ordinal;
    }
    if populated != boundary.parameter_order.len() {
        return Err(realization_error(
            "component entry ABI",
            "export formal roster differs from its calling application",
        ));
    }
    boundary
        .parameter_positions(terminal_psi::BoundaryParameterKind::Scalar)
        .chain(boundary.parameter_positions(terminal_psi::BoundaryParameterKind::Structural))
        .map(|formal| {
            ordinals
                .get(formal)
                .copied()
                .filter(|&ordinal| ordinal != UNASSIGNED_ORDINAL)
                .ok_or_else(|| {
                    realization_error(
                        "component entry ABI",
                        "export formal has no native parameter",
                    )
                })
        })
        .collect()
}
