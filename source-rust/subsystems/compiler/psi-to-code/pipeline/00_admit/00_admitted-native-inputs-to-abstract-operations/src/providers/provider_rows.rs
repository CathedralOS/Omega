// Support module for `providers` that projects canonical direct-boundary inputs
// and builds `DirectBoundaryLeaf` bindings for requested core/numeric primitives.
use build_providers::plans::ProviderPlan;
use diagnostics::Diagnostic;

pub(crate) struct DirectBoundaryInput {
    declaration_identity: std::sync::Arc<str>, // Canonical semantic declaration identity for the boundary.
    callable_identity: std::sync::Arc<str>, // Exact callable identity used to key the projected leaf plan.
    provider_declaration: Option<std::sync::Arc<str>>, // `None` for direct callables; `Some` for target-bound checked float machines.
    realization_owner: std::sync::Arc<str>, // Owning machine/provider type identity (empty for direct Build requirements).
    realization_package: Option<semantic_vocabulary::PackageKeyIdentity>, // Package identity owning the realization, if any.
}

impl DirectBoundaryInput {
    /// A Build binds this requirement itself; there is no forwarding machine
    /// or supplied conformance to invent for its external execution.
    pub(crate) fn from_boundary(
        module: &terminal_psi::TerminalModule,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
        realization_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> Result<Self, Diagnostic> {
        let declaration = boundary.declaration.as_ref().ok_or_else(|| {
            Diagnostic::error("direct binding lost its source declaration")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
        })?;
        let text = |id| {
            module
                .identities
                .text(id)
                .filter(|value| !value.is_empty())
                .map(std::sync::Arc::<str>::from)
                .ok_or_else(|| {
                    Diagnostic::error("direct binding has an unresolved source identity")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
                })
        };
        Ok(Self {
            declaration_identity: text(declaration.source.semantic_declaration)?,
            callable_identity: text(declaration.source.callable)?,
            provider_declaration: None,
            // A direct requirement has no selected named implementation.
            realization_owner: std::sync::Arc::from(""),
            realization_package,
        })
    }

    /// Preserves the checked external declaration for a native leaf; receiving
    /// execution still verifies its binding.
    pub(crate) fn from_checked(
        source: &terminal_psi::ExternalProviderConformance,
        identities: &terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, Diagnostic> {
        source.validate(identities).map_err(|message| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
        })?;
        let text = |identity| {
            identities
                .text(identity)
                .filter(|value| !value.is_empty())
                .map(std::sync::Arc::<str>::from)
                .ok_or_else(|| {
                    Diagnostic::error("native leaf lost a complete checked declaration identity")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
                })
        };
        Ok(Self {
            declaration_identity: text(source.realization.machine.identity())?,
            callable_identity: text(source.realization.callable)?,
            provider_declaration: None,
            realization_owner: source
                .provider
                .as_ref()
                .map(|provider| text(provider.identity))
                .transpose()?
                .unwrap_or_else(|| std::sync::Arc::from("")),
            realization_package: source
                .provider
                .as_ref()
                .and_then(|provider| provider.package),
        })
    }
    pub(crate) fn finish(
        &self,
        original: &ProviderPlan,
        mut execution: direct_boundary_bindings::DirectBoundaryExecution,
    ) -> Result<direct_boundary_bindings::DirectBoundaryLeaf, Diagnostic> {
        let row = original.rows.first().ok_or_else(|| {
            Diagnostic::error("direct boundary projection lost its original provider row")
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
        })?;
        let requirement = original.identities.text(row.declared_requirement_identity);
        let satisfied_schema = original.schema.clone();
        let mut plan = ProviderPlan {
            name: format!(
                "direct-boundary:{}:{}",
                original.target, self.callable_identity
            )
            .into_boxed_str(),
            provider_type: Box::from(self.realization_owner.as_ref()),
            provider_application: Default::default(),
            provider_type_package_identity: self.realization_package,
            // Direct callables carry no external provider declaration; target-bound
            // checked float machines keep their verified candidate declaration.
            provider_declaration: self.provider_declaration.as_deref().map(Box::from),
            row_numeric_realizations: vec![None],
            target: original.target.clone(),
            schema: original.schema.clone(),
            identities: original.identities.clone(),
            rows: vec![row.clone()],
            origin_package_identity: self.realization_package,
            origin_package: original.origin_package.clone(),
        };
        let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        declaration.methods.retain(|method| {
            original.schema.identity_text(method.requirement_identity) == requirement
        });
        declaration.receiver_applications.clear();
        plan.provider_application = plan.identities.intern(&self.realization_owner);
        declaration.trait_name = declaration.identities.intern(&self.callable_identity);
        declaration.trait_package_identity = self.realization_package;
        plan.rows[0].requirement_identity = plan.identities.intern(&self.callable_identity);
        if plan.rows[0].calling_signature.is_none() {
            plan.rows[0].declared_requirement_identity = plan.rows[0].requirement_identity;
        }
        let [method] = declaration.methods.as_mut_slice() else {
            return Err(Diagnostic::error(
                "boundary leaf does not bind one exact requirement contract",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid));
        };
        // An ABI-selected native instance still implements the original method;
        // a concrete binding without one keeps its private callable projection.
        if plan.rows[0].calling_signature.is_none() {
            method.requirement_identity = declaration.identities.intern(&self.callable_identity);
        }
        plan.schema.calling_applications.clear();
        if let direct_boundary_bindings::DirectBoundaryExecution::Foreign(Ok(binding)) =
            &mut execution
        {
            binding.trait_name = std::sync::Arc::clone(&self.callable_identity);
            binding.requirement_identity = std::sync::Arc::clone(&self.callable_identity);
            binding.provider_type = std::sync::Arc::clone(&self.realization_owner);
        }
        let leaf = direct_boundary_bindings::DirectBoundaryLeaf {
            declaration_identity: std::sync::Arc::clone(&self.declaration_identity),
            callable_identity: std::sync::Arc::clone(&self.callable_identity),
            satisfied_schema,
            plan,
            satisfied_requirement_identity: std::sync::Arc::from(requirement),
            execution,
            target_realization: None,
        };
        leaf.validate_calling_custody().map_err(|message| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid)
        })?;
        Ok(leaf)
    }
}

/// Builds native leaf bindings for requested core primitives while keeping each
/// canonical requirement schema as its semantic owner.
///
/// Only requested declarations receive target bindings; unused library
/// declarations remain available for checking without being deployed.
pub fn direct_compiler_primitive_leaves(
    module: &terminal_psi::TerminalModule,
    schemas: &[build_providers::plans::ServiceSchema],
    target: &str,
    requested: impl IntoIterator<Item = semantic_vocabulary::BoundaryMachineId>,
) -> Result<Vec<direct_boundary_bindings::DirectBoundaryLeaf>, Vec<Diagnostic>> {
    let fail = |reason: &str| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSupplyInvalid),
        ]
    };
    if target.is_empty() {
        return Err(fail("hosted primitive requires one explicit native target"));
    }
    let mut requested = requested.into_iter().collect::<Vec<_>>();
    if requested.is_empty() {
        return Ok(Vec::new());
    }
    if requested.len() > 1 {
        if !requested.is_sorted() {
            requested.sort_unstable();
        }
        if requested.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(fail("requested primitive declaration is repeated"));
        }
    }
    let text = |identity| {
        module
            .identities
            .text(identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| fail("hosted primitive lost its exact declaration identity"))
    };
    let mut leaves = Vec::new();
    for boundary_id in requested {
        let boundary = module
            .boundary_machine(boundary_id)
            .ok_or_else(|| fail("requested primitive has no declaration in this module"))?;
        let Some(declaration) = &boundary.declaration else {
            continue;
        };
        enum PrimitiveTarget<'module> {
            Intrinsic {
                canonical: &'module terminal_psi::BoundaryMachineDeclaration,
                execution: native_intrinsics::CompilerIntrinsicExecutionIdentity,
                target_realization: Option<target::CanonicalFloatRealization>,
            },
            CheckedFloat {
                canonical: &'module terminal_psi::BoundaryMachineDeclaration,
                candidate: &'module terminal_psi::ProviderCandidateConformance,
                target_realization: target::CanonicalFloatRealization,
            },
        }
        let target_kind = match declaration.execution {
            terminal_psi::CheckedBoundaryExecution::HostedPrimitive {
                operation,
                requirement,
            } => {
                let execution = match operation {
                    language_core::sealed_intrinsics::HostedOperation::ProcessExit => {
                        native_intrinsics::CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
                    }
                    language_core::sealed_intrinsics::HostedOperation::ConsoleWriteByte
                    | language_core::sealed_intrinsics::HostedOperation::ConsoleReadByte => {
                        return Err(fail("hosted primitive has no native catalog projection"));
                    }
                };
                let canonical = module
                    .boundary_machine(requirement)
                    .ok_or_else(|| fail("hosted primitive lost its canonical requirement link"))?;
                PrimitiveTarget::Intrinsic {
                    canonical,
                    execution,
                    target_realization: None,
                }
            }
            terminal_psi::CheckedBoundaryExecution::NumericPrimitive => {
                let meaning = boundary
                    .numeric_intrinsic
                    .ok_or_else(|| fail("numeric primitive lost its semantic meaning"))?;
                let entry = provider_admission::direct_numeric_target(module, boundary, target)?;
                match entry {
                    target::CanonicalFloatRealization::CatalogIntrinsic { .. } => {
                        PrimitiveTarget::Intrinsic {
                            canonical: boundary,
                            execution: native_intrinsics::CompilerIntrinsicExecutionIdentity::from(
                                meaning,
                            ),
                            target_realization: Some(entry),
                        }
                    }
                    // Some targets realize canonical float operations via a
                    // checked Omega machine rather than a hardware intrinsic.
                    target::CanonicalFloatRealization::CheckedMachine { machine, .. } => {
                        let (_, candidate) =
                            terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                                module,
                                boundary.id,
                                machine,
                            )
                            .map_err(|reason| {
                                let operation = module
                                    .identities
                                    .text(boundary.identity)
                                    .unwrap_or("<unnamed>");
                                fail(&format!(
                                    "canonical float operation `{operation}` on target `{target}` requires checked machine `{}`: {reason}",
                                    machine.machine
                                ))
                            })?;
                        PrimitiveTarget::CheckedFloat {
                            canonical: boundary,
                            candidate,
                            target_realization: entry,
                        }
                    }
                    target::CanonicalFloatRealization::Unsupported { .. } => {
                        unreachable!("direct_numeric_target rejects unsupported entries")
                    }
                }
            }
            terminal_psi::CheckedBoundaryExecution::Provider
            | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
            | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
            | terminal_psi::CheckedBoundaryExecution::AccessView
            | terminal_psi::CheckedBoundaryExecution::CoreResident(_)
            | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
            | terminal_psi::CheckedBoundaryExecution::CoreEach(_)
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
            | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte => continue,
        };
        let canonical = match target_kind {
            PrimitiveTarget::Intrinsic { canonical, .. }
            | PrimitiveTarget::CheckedFloat { canonical, .. } => canonical,
        };
        let requirement = text(canonical.identity)?;
        let mut originals = schemas.iter().flat_map(|schema| {
            schema.declaration.methods.iter().filter_map(move |method| {
                (schema.identity_text(method.requirement_identity) == requirement)
                    .then_some((schema, method))
            })
        });
        let (Some((schema, method)), None) = (originals.next(), originals.next()) else {
            return Err(fail(
                "hosted primitive needs one exact canonical requirement schema",
            ));
        };
        let mut original = build_providers::plans::ProviderPlan {
            target: Box::from(target),
            schema: schema.clone(),
            ..Default::default()
        };
        let coordinate = original.identities.intern(requirement);
        let (input, direct_execution, target_realization) = match target_kind {
            PrimitiveTarget::Intrinsic {
                execution,
                target_realization,
                ..
            } => {
                original.rows.push(build_providers::plans::ProviderPlanRow {
                    method: Box::from(method.name.as_ref()),
                    requirement_identity: coordinate,
                    declared_requirement_identity: coordinate,
                    calling_signature: None,
                    requirement_lifetime_partition: Vec::new(),
                    admitted_same_stack_bytes: 0,
                    binding: build_providers::plans::ProviderBinding::CompilerIntrinsic {
                        machine: Box::from(text(declaration.source.semantic_declaration)?),
                    },
                });
                let input = DirectBoundaryInput {
                    declaration_identity: std::sync::Arc::from(text(
                        declaration.source.semantic_declaration,
                    )?),
                    callable_identity: std::sync::Arc::from(text(declaration.source.callable)?),
                    provider_declaration: None,
                    realization_owner: std::sync::Arc::from(text(
                        declaration.source.machine.identity(),
                    )?),
                    // Receiving already verified both declarations as core
                    // members; the canonical schema keeps their package identity.
                    realization_package: original.schema.declaration.trait_package_identity,
                };
                (
                    input,
                    direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(Some(execution)),
                    target_realization,
                )
            }
            PrimitiveTarget::CheckedFloat {
                candidate,
                target_realization,
                ..
            } => {
                let provider_declaration = text(candidate.provider_declaration.identity())?;
                let provider_identity = text(candidate.provider_identity)?;
                let machine_identity = text(candidate.candidate_identity)?;
                let machine_coordinate = original.identities.intern(machine_identity);
                original.provider_declaration = Some(Box::from(provider_declaration));
                original.provider_type = Box::from(provider_identity);
                original.origin_package_identity = candidate.source_candidate_package_identity;
                original.rows.push(build_providers::plans::ProviderPlanRow {
                    method: Box::from(method.name.as_ref()),
                    requirement_identity: coordinate,
                    declared_requirement_identity: coordinate,
                    calling_signature: None,
                    requirement_lifetime_partition: Vec::new(),
                    admitted_same_stack_bytes: 0,
                    binding: build_providers::plans::ProviderBinding::CheckedAdapter {
                        machine_identity: machine_coordinate,
                        machine_package_identity: candidate.source_candidate_package_identity,
                    },
                });
                let provider_declaration_arc: std::sync::Arc<str> =
                    std::sync::Arc::from(provider_declaration);
                let provider_identity_arc: std::sync::Arc<str> =
                    std::sync::Arc::from(provider_identity);
                let input = DirectBoundaryInput {
                    declaration_identity: std::sync::Arc::from(text(
                        declaration.source.semantic_declaration,
                    )?),
                    callable_identity: std::sync::Arc::from(text(declaration.source.callable)?),
                    provider_declaration: Some(std::sync::Arc::clone(&provider_declaration_arc)),
                    realization_owner: std::sync::Arc::clone(&provider_identity_arc),
                    realization_package: candidate.source_candidate_package_identity,
                };
                (
                    input,
                    direct_boundary_bindings::DirectBoundaryExecution::CheckedMachine {
                        provider_declaration: provider_declaration_arc,
                        provider_identity: provider_identity_arc,
                        machine_identity: std::sync::Arc::from(machine_identity),
                    },
                    Some(target_realization),
                )
            }
        };
        let mut leaf = input
            .finish(&original, direct_execution)
            .map_err(|diagnostic| vec![diagnostic])?;
        leaf.target_realization = target_realization;
        if !leaf
            .bind_to_terminal(module)
            .map_err(|reason| fail(&reason))?
        {
            return Err(fail(
                "hosted primitive lost its exact receiving declaration",
            ));
        }
        leaves.push(leaf);
    }
    Ok(leaves)
}

// Verify target preparation and native publication use the same canonical
// table, and unreachable declarations impose no target requirement.
#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::ProviderPlanRow;
    use build_providers::plans::{ProviderBinding, ServiceMethod, ServiceSchema, ServiceSurface};
    use semantic_vocabulary::{BoundaryCompletion, ExternalCompletionKind};

    /// Tests contract projection alone: mutating any part of the exit contract
    /// must fail validation.
    #[test]
    fn direct_projection_preserves_completion_nominal_result_and_progress() {
        let mut surface = ServiceSurface::default();
        surface.trait_name = surface.identities.intern("core::ProcessExit");
        let requirement = surface.identities.intern("core::ProcessExit::exit_process");
        let parameter = surface.identities.intern("i32");
        let result = surface.identities.intern("core::Never");
        surface.methods.push(ServiceMethod {
            completion: BoundaryCompletion::External(ExternalCompletionKind::ProcessExit),
            name: "exit_process".into(),
            requirement_owner: "core::ProcessExit".into(),
            requirement_identity: requirement,
            parameter_count: 1,
            parameter_type_identities: vec![parameter],
            has_result: true,
            result_type_identity: result,
            service_reach: vec!["core::ProcessExit".into()],
            terminates_guarantee: true,
            ..Default::default()
        });
        let mut original = ProviderPlan {
            target: "linux_x86_64".into(),
            schema: ServiceSchema::from_declaration(std::sync::Arc::new(surface)),
            ..Default::default()
        };
        let requirement = original
            .identities
            .intern("core::ProcessExit::exit_process");
        original.rows.push(ProviderPlanRow {
            method: "exit_process".into(),
            requirement_identity: requirement,
            declared_requirement_identity: requirement,
            calling_signature: None,
            requirement_lifetime_partition: Vec::new(),
            admitted_same_stack_bytes: 0,
            binding: ProviderBinding::CompilerIntrinsic {
                machine: "core::ProcessExitPrimitive".into(),
            },
        });
        let input = DirectBoundaryInput {
            declaration_identity: "primitive declaration".into(),
            callable_identity: "primitive callable(i32)->core::Never".into(),
            provider_declaration: None,
            realization_owner: "core::ProcessExitPrimitive".into(),
            realization_package: None,
        };
        let leaf = input
            .finish(
                &original,
                direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(Some(
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::HostedExitProcessI32,
                )),
            )
            .unwrap();
        assert_eq!(leaf.satisfied_schema, original.schema);
        assert!(leaf.validate_calling_custody().is_ok());
        let errors = leaf.plan.validate_against_schema();
        assert!(
            errors.is_empty(),
            "the complete logical exit contract: {errors:?}"
        );
        let mut missing_result_identity = leaf.clone();
        std::sync::Arc::make_mut(&mut missing_result_identity.plan.schema.declaration).methods[0]
            .result_type_identity = Default::default();
        assert!(
            missing_result_identity
                .plan
                .validate_against_schema()
                .iter()
                .any(|error| error
                    .contains("result presence disagrees with its exact result type identity"))
        );
        for change in 0..3 {
            let mut changed = leaf.clone();
            let schema = std::sync::Arc::make_mut(&mut changed.plan.schema.declaration);
            match change {
                0 => schema.methods[0].completion = BoundaryCompletion::NormalReturn,
                1 => schema.methods[0].terminates_guarantee = false,
                _ => schema.methods[0].result_type_identity = schema.identities.intern("Unit"),
            }
            assert!(changed.validate_calling_custody().is_err());
        }
    }
}
