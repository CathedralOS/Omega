// Support module for `calling_policy_plans`: materializes `CanonicalCallingSignature` from a `ClosedTerminalModule` declaration and target profile, assembling boundary shapes, inline/direct callback obligations, and opaque representation uses.

use super::CallingPolicySignature;
use super::callback_layouts::{CallbackStorageRoot, TerminalCallbackLayouts};
use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
use calling_conventions::validate_fresh_native_parameter_identity;
use calling_conventions::{
    BoundaryCallingApplication, BoundaryNativeParameterGeometry, BoundaryNativeParameterOrigin,
    BoundaryNativeParameterShape, BoundaryOpaqueApplication, ValidatedBoundaryEntryPlan,
    callback_nominal_report_fingerprint,
};
use native_binding_admission::layout::BoundaryValueLayout;
use terminal_semantics::inhabitation::{Inhabitation, Status, TerminalContracts};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalCallingSignature {
    pub abi: semantic_vocabulary::CallingAbiIdentity,
    pub declaration: semantic_vocabulary::CallingSignatureId,
    pub requirement_identity: std::sync::Arc<str>,
    pub policy: CallingPolicySignature,
    pub opaque_uses: Vec<CanonicalOpaqueUse>,
    pub callback_paths: Vec<native_binding_admission::layout::CallbackLayoutCoordinates>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CanonicalOpaqueUse {
    pub shape_root: u16, // Index into `policy.geometry.shapes` locating this opaque occurrence.
    pub application: application_identity::opaque_representations::SelectedOpaqueApplication,
}

impl CanonicalCallingSignature {
    pub fn validate_opaque_movements(
        &self,
        validated: &ValidatedBoundaryEntryPlan,
        dispatch_only_formal: Option<u32>,
    ) -> Result<(), String> {
        if self.opaque_uses.is_empty() {
            return Ok(());
        }
        let geometry = &self.policy.geometry;
        let movement =
            crate::calling_policy_plans::boundary_signatures::BoundaryOpaqueMovementGeometry {
                shapes: &geometry.shapes,
                fields: &geometry.fields,
                parameters: &geometry.parameters,
                result: geometry.result,
                native_parameters: self.policy.native_parameters()?,
            };
        for representation in &self.opaque_uses {
            movement.movement(representation.shape_root, validated, dispatch_only_formal)?;
        }
        Ok(())
    }

    pub fn native_application(
        self,
        validated: &ValidatedBoundaryEntryPlan,
        dispatch_only_formal: Option<u32>,
    ) -> Result<BoundaryCallingApplication, String> {
        self.build_application(validated, dispatch_only_formal, None)
    }

    pub fn native_application_with_owner(
        self,
        validated: &ValidatedBoundaryEntryPlan,
        dispatch_only_formal: Option<u32>,
        owner: &str,
    ) -> Result<BoundaryCallingApplication, String> {
        if owner.is_empty() {
            return Err("calling application has no exact selecting owner".into());
        }
        self.build_application(validated, dispatch_only_formal, Some(owner.to_owned()))
    }

    fn build_application(
        self,
        validated: &ValidatedBoundaryEntryPlan,
        dispatch_only_formal: Option<u32>,
        owner: Option<String>,
    ) -> Result<BoundaryCallingApplication, String> {
        let CallingPolicySignature {
            target,
            geometry,
            callbacks,
        } = self.policy;
        let callback_context_closed =
            !callbacks.binders.is_empty() || !callbacks.demands.is_empty();
        let mut application = BoundaryCallingApplication {
            abi: self.abi,
            calling_owner_application: owner,
            requirement_identity: self.requirement_identity.to_string(),
            target,
            report_fingerprint: 0,
            commitment: [0; 32],
            plan: validated.clone(),
            dispatch_only_formal,
            signature: geometry,
            opaque_applications: self
                .opaque_uses
                .into_iter()
                .map(|occurrence| BoundaryOpaqueApplication {
                    shape_root: occurrence.shape_root,
                    application_report_fingerprint: occurrence
                        .application
                        .application_report_fingerprint,
                    selected_application_commitment: occurrence
                        .application
                        .selected_application_commitment,
                    conformance_application_commitment: occurrence
                        .application
                        .conformance_application_commitment,
                    representation_schema_version: occurrence.application.schema_version,
                    checked_semantic_copy: matches!(
                        occurrence.application.copy_disposition,
                        OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
                    ),
                })
                .collect(),
            callback_context: callbacks,
            callback_context_closed,
        };
        application.commitment = application.recomputed_commitment()?;
        application.report_fingerprint = callback_nominal_report_fingerprint(
            b"omega.boundary-plan-application-report.v3",
            &[&application.commitment],
        );
        Ok(application)
    }

    pub fn materialize(
        closed: &terminal_codec::ClosedTerminalModule,
        declaration: semantic_vocabulary::CallingSignatureId,
        target: target::TargetProfile,
        extents: &impl Fn(
            semantic_vocabulary::ScalarApplicationId,
        ) -> Result<u64, terminal_semantics::StorageGeometryError>,
        shared_inhabitation: Option<&Inhabitation>,
    ) -> Result<Self, String> {
        let module = closed.module();
        let signature = module
            .calling_abi_signature(declaration)
            .ok_or("calling signature lost its exact declaration application")?;
        let storage = signature.storage.as_ref().map_err(Clone::clone)?;
        let telescope = &storage.telescope;
        if storage.parameters.len() != telescope.parameters.len() {
            return Err(
                "calling telescope differs from its exact boundary parameter roster".into(),
            );
        }
        let scalar_projection = |scalar| closed.closed_types().scalar(scalar).ok();
        let mut recipes =
            native_binding_admission::layout::TerminalBoundaryRecipes::with_closed_scalars(
                module,
                target.target_name(),
                extents,
                &scalar_projection,
            );
        let layout_target = native_binding_admission::layout::LayoutTarget::for_profile(target)?;
        let mut values = BoundaryValueLayout::new(layout_target);
        let mut parameters = Vec::with_capacity(telescope.parameters.len());
        let mut native_formals =
            Vec::<BoundaryNativeParameterGeometry>::with_capacity(telescope.parameters.len());
        let mut callback_storage = TerminalCallbackLayouts::new(module, target, extents);
        let mut private_layouts = Vec::new();
        let mut callback_paths = Vec::new();
        for (formal_ordinal, (parameter, formal)) in storage
            .parameters
            .iter()
            .zip(&telescope.parameters)
            .enumerate()
        {
            if let Some(storage_root) = parameter.callback_backing {
                for layout in callback_storage.for_parameter(CallbackStorageRoot {
                    record: storage_root,
                    parameter: formal.identity,
                    formal_ordinal: u32::try_from(formal_ordinal)
                        .map_err(|_| "calling signature has too many formals")?,
                    native_ordinal: formal.native_ordinal,
                })? {
                    private_layouts.push(layout.geometry);
                    callback_paths.push(layout.coordinates);
                }
            }
            let recipe = match parameter.access {
                terminal_psi::StructuralAccess::Owned => {
                    recipes.value(parameter.structural_type)?
                }
                terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                    recipes.reference(parameter.structural_type)?
                }
            };
            let (_, root) = values.value_type(recipes.recipes(), recipe)?;
            validate_fresh_native_parameter_identity(
                native_formals.iter().map(|parameter| parameter.identity),
                formal.identity,
                formal.native_ordinal,
            )?;
            parameters.push(root);
            native_formals.push(BoundaryNativeParameterGeometry {
                identity: formal.identity,
                native_ordinal: formal.native_ordinal,
                shape: BoundaryNativeParameterShape::Semantic(root),
                origin: BoundaryNativeParameterOrigin::SemanticFormal {
                    formal_ordinal: u32::try_from(formal_ordinal)
                        .map_err(|_| "calling signature has too many formals")?,
                },
            });
        }
        // External completion must retain the exact declared logical result,
        // even when that result has no physical calling slot.
        for binding in module
            .interfaces
            .calling_signatures
            .iter()
            .filter(|binding| binding.application.as_ref() == Ok(&declaration))
        {
            let boundary = module
                .boundary_machine(binding.boundary)
                .ok_or("calling result lost its exact boundary declaration")?;
            if matches!(
                boundary.completion,
                semantic_vocabulary::BoundaryCompletion::External(_)
            ) {
                let terminal_psi::BoundaryMachineResult::Structural(result) = &boundary.result
                else {
                    return Err("external completion lost its structural logical result".into());
                };
                if storage.result != Some(result.structural_type) {
                    return Err(
                        "external calling result differs from its logical declaration".into(),
                    );
                }
                terminal_semantics::inhabitation::external_result_is_erased(
                    boundary.completion,
                    storage.result,
                    &module.types.structural_types,
                )?;
            }
        }
        // Calling geometry carries no result slot for a result domain that
        // admits no value. Keep the declared logical storage unchanged; an
        // unknown domain and an inhabited zero-sized record still take their
        // ordinary layout path. This runs once per declaration application,
        // independently of how many executable calls use that application.
        let physical_result = match storage.result {
            Some(result) => {
                let local;
                let inhabitation = match shared_inhabitation {
                    Some(inhabitation) => inhabitation,
                    None => {
                        let contracts = TerminalContracts::new(&module.types.structural_types);
                        local = Inhabitation::prepare(&contracts).map_err(|error| {
                            format!("calling result domain is malformed: {error:?}")
                        })?;
                        &local
                    }
                };
                (inhabitation.status(result) != Status::ProvedEmpty).then_some(result)
            }
            None => None,
        };
        let result = physical_result
            .map(|result| recipes.value(result))
            .transpose()?
            .map(|recipe| {
                values
                    .value_type(recipes.recipes(), recipe)
                    .map(|(_, root)| root)
            })
            .transpose()?;
        module
            .identities
            .text(signature.requirement_identity)
            .filter(|identity| !identity.is_empty())
            .ok_or("calling signature has no exact requirement identity")?;
        let (shapes, fields, occurrences) = values.into_parts();
        let opaque_uses = occurrences
            .into_iter()
            .map(|occurrence| {
                let selection = module
                    .types
                    .opaque_representations
                    .get(occurrence.selection_ordinal)
                    .ok_or("boundary opaque occurrence lost its exact canonical selection")?;
                Ok(CanonicalOpaqueUse {
                    shape_root: occurrence.shape_root,
                    application: selection.application.clone(),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let closed = calling_conventions::NativeParameterTelescope::close(
            native_formals,
            telescope.direct_callbacks.iter().cloned(),
            target.native_target(),
        )?;
        let binders =
            calling_conventions::TerminalCallingTelescope::callback_bindings(module, telescope)?;
        let mut requirements = Vec::new();
        for (report, identity) in binders
            .iter()
            .map(|binder| (binder.requirement, binder.requirement_identity.as_str()))
            .chain(private_layouts.iter().map(|layout| {
                (
                    layout.terminal.requirement,
                    layout.terminal.requirement_identity.as_str(),
                )
            }))
        {
            validate_callback_requirement_report_collision(&requirements, report, identity)?;
            if !requirements.iter().any(|(prior, _)| *prior == report) {
                requirements.push((report, identity.to_owned()));
            }
        }
        let mut callbacks = calling_conventions::CallbackMaterializationContext {
            binders: binders
                .iter()
                .map(|binder| calling_conventions::CallbackBinderRequirement {
                    binder: binder.binder,
                    requirement: binder.requirement,
                })
                .collect(),
            demands: closed.direct_demands().collect(),
        };
        callbacks
            .demands
            .extend(private_layouts.iter().map(|layout| {
                calling_conventions::NativeCallbackDemand {
                    destination: layout.destination.clone(),
                    requirement: layout.terminal.requirement,
                }
            }));
        callbacks
            .demands
            .sort_by(|left, right| left.destination.cmp(&right.destination));
        private_layouts.sort_by(|left, right| left.destination.cmp(&right.destination));
        let mut callback_bindings = arena::Arena::with_capacity(binders.len());
        let callback_binding_rows = callback_bindings.insert_many(binders);
        let mut callback_layouts = arena::Arena::with_capacity(private_layouts.len());
        let callback_layout_rows = callback_layouts.insert_many(private_layouts);
        let mut native_parameters = arena::Arena::with_capacity(closed.parameters.len());
        let native_parameter_rows = native_parameters.insert_many(closed.parameters);
        Ok(Self {
            abi: signature.identity(&module.identities)?,
            declaration,
            requirement_identity: module
                .identities
                .text(signature.requirement_identity)
                .ok_or("canonical signature lost its exact requirement identity")?
                .into(),
            opaque_uses,
            callback_paths,
            policy: CallingPolicySignature {
                target: target.native_target(),
                geometry: calling_conventions::BoundarySignatureGeometry {
                    shapes,
                    fields,
                    parameters,
                    result,
                    native_parameters,
                    native_parameter_rows,
                    callback_bindings,
                    callback_binding_rows,
                    callback_layouts,
                    callback_layout_rows,
                },
                callbacks,
            },
        })
    }
}

fn validate_callback_requirement_report_collision(
    exact_catalog: &[(calling_conventions::CallbackRequirementId, String)],
    report: calling_conventions::CallbackRequirementId,
    exact: &str,
) -> Result<(), String> {
    if exact_catalog
        .iter()
        .any(|(prior_report, prior_exact)| *prior_report == report && prior_exact != exact)
    {
        return Err(
            "distinct exact callback requirements collide on one compact report identity"
                .to_owned(),
        );
    }
    Ok(())
}
