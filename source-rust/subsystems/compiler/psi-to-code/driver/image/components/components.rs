//! Compile each selected supplier root under its package's providers, then publish its callable image.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// Independent component dependencies are compiled before the receiving program
// enters abstract lowering so their finite stack demands and verified behavior
// exclusions can be settled into the receiver's provider admission:
//   1. `bind` matches each `ComponentImport` against the receiver's selected
//      provider plans (`PlanDigestIndex`) and verified suppliers, projects the
//      receiver's behavior exclusions onto the supplier module, and binds only
//      the calls whose receiving boundary is reachable in `execution`.
//   2. `emit` compiles each bound export recursively (handling transitive
//      component dependencies). On a diamond dependency reaching the same
//      selection/application/artifact, we reuse the already-emitted product only
//      when its recorded `BehaviorExclusionReceipt` already covers the current
//      proposal's canonical exclusion set; otherwise we re-verify under the
//      stricter policy.
//   3. `Emission::record` tracks emitted products by their 32-byte slot
//      commitment (`slot_index`, sorted for binary search) and rejects any
//      shared export whose locator or description diverges.
//   4. `settlement::ComponentCall::join` ties each emitted shared image and its
//      same-stack contribution back to the receiving provider occurrence.

// Scope Boundary
//
// We compile and deduplicate reached independent component exports for one
// native invocation. Upfront verification of supplier packages lives in
// `driver::inputs::components`, and component exports with private callbacks
// are currently refused here because they need separately compiled thunk bodies.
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

enum PlanDigestIndex<'a> {
    Linear(&'a [build_providers::plans::ProviderPlan]),
    Sorted {
        plans: &'a [build_providers::plans::ProviderPlan],
        digests: Vec<([u8; 32], usize)>,
    },
}

impl<'a> PlanDigestIndex<'a> {
    fn new(plans: &'a [build_providers::plans::ProviderPlan], import_count: usize) -> Self {
        if import_count <= 1 || plans.len() <= 2 {
            return Self::Linear(plans);
        }
        let mut digests: Vec<([u8; 32], usize)> = plans
            .iter()
            .enumerate()
            .map(|(plan_index, plan)| (*plan.identity_digest().as_bytes(), plan_index))
            .collect();
        if !digests.is_sorted_by_key(|(digest, _)| *digest) {
            // Stable sort preserves first-match semantics if equal digests ever appear.
            digests.sort_by_key(|(digest, _)| *digest);
        }
        Self::Sorted { plans, digests }
    }

    fn find(
        &self,
        target: build_providers::plans::ProviderPlanDigest,
    ) -> Option<&'a build_providers::plans::ProviderPlan> {
        match self {
            Self::Linear(plans) => plans.iter().find(|plan| plan.identity_digest() == target),
            Self::Sorted { plans, digests } => {
                let target_bytes = *target.as_bytes();
                let digest_position = digests.partition_point(|(digest, _)| *digest < target_bytes);
                digests
                    .get(digest_position)
                    .filter(|(digest, _)| *digest == target_bytes)
                    .map(|&(_, plan_index)| &plans[plan_index])
            }
        }
    }
}

pub(crate) fn bind<'a>(
    receiver: &'a TerminalNativeRealizationProposal,
    receiver_module: &terminal_psi::TerminalModule,
    execution: &target_bound_program::PreparedNativeExecution,
    suppliers: &VerifiedSuppliers,
) -> Result<Vec<Export<'a>>, Vec<Diagnostic>> {
    let imports = receiver.component_imports();
    let plan_index = PlanDigestIndex::new(receiver.providers().selection.plans(), imports.len());
    let mut exports = Vec::new();
    for import in imports {
        let plan = plan_index.find(import.plan()).ok_or_else(|| {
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
                        x86_disabled_features: supplier.x86_disabled_features,
                        aarch64_features: supplier.aarch64_features,
                        aarch64_disabled_features: supplier.aarch64_disabled_features,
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
    pub products: Vec<Arc<native_artifact::NativeComponentProduct>>, // Parallel with `exclusion_receipts`.
    pub exclusion_receipts: Vec<Arc<native_behavior_exclusions::BehaviorExclusionReceipt>>, // Parallel with `products`; checked for diamond reuse.
    pub originals: Vec<(
        [u8; 32],
        Arc<published_object_verification::RetainedPhysicalInputs>,
    )>, // Keyed by slot commitment; populated only when `retain_stage_inputs` is true.
    pub(crate) slot_index: Vec<([u8; 32], usize)>, // Sorted `(slot_commitment, first_product_idx)` for collision checks.
}

fn slot_index_lookup(slot_index: &[([u8; 32], usize)], slot: &[u8; 32]) -> Result<usize, usize> {
    slot_index
        .binary_search_by(|(existing, _)| existing.cmp(slot))
        .map(|slot_position| slot_index[slot_position].1)
}

impl Emission<'_> {
    fn record(
        &mut self,
        product: &Arc<native_artifact::NativeComponentProduct>,
        receipt: &Arc<native_behavior_exclusions::BehaviorExclusionReceipt>,
        originals: Option<Arc<published_object_verification::RetainedPhysicalInputs>>,
    ) -> Result<(), Vec<Diagnostic>> {
        let slot = *product.locator().slot_commitment();
        let insert_position = match slot_index_lookup(&self.slot_index, &slot) {
            Ok(previous_idx) => {
                let other = &self.products[previous_idx];
                if other.locator() != product.locator()
                    || other.description() != product.description()
                {
                    return Err(realization_error(
                        "component emission",
                        "a shared export has inconsistent physical products",
                    ));
                }
                None
            }
            Err(missing_position) => Some(missing_position),
        };
        if let Some(originals) = originals {
            self.originals.push((slot, originals));
        }
        let product_index = self.products.len();
        self.products.push(Arc::clone(product));
        self.exclusion_receipts.push(Arc::clone(receipt));
        if let Some(insert_position) = insert_position {
            self.slot_index
                .insert(insert_position, (slot, product_index));
        }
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
                workers: crate::driver::register::RegisterWorkers,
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
        let pcc_index =
            super::verification_index(artifact, &execution, "component proof verification")?;
        let object = physical
            .bind(&Default::default())?
            .publish_object(&pcc_index)?;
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

#[cfg(test)]
mod tests {
    use super::slot_index_lookup;

    #[test]
    fn slot_index_lookup_tracks_first_product_per_commitment() {
        let mut slot_index: Vec<([u8; 32], usize)> = Vec::new();
        let slot_b = [0x22u8; 32];
        let slot_a = [0x11u8; 32];
        let slot_c = [0x33u8; 32];

        for (product_index, slot) in [(0usize, slot_b), (1usize, slot_a), (2usize, slot_c)] {
            let Err(pos) = slot_index_lookup(&slot_index, &slot) else {
                panic!("fresh slot should not collide");
            };
            slot_index.insert(pos, (slot, product_index));
        }

        assert_eq!(slot_index_lookup(&slot_index, &slot_a), Ok(1));
        assert_eq!(slot_index_lookup(&slot_index, &slot_b), Ok(0));
        assert_eq!(slot_index_lookup(&slot_index, &slot_c), Ok(2));
        assert!(slot_index_lookup(&slot_index, &[0x44u8; 32]).is_err());
    }
}
