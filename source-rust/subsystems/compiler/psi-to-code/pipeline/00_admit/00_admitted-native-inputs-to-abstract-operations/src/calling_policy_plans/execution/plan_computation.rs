// Support module for `calling_policy_plans`: materializes default native ABI plans from canonical Terminal declarations via `evaluate_ordinary_boundary_entry_plan` (never substitutes for a missing custom policy).

use calling_conventions::{CallingPolicy, evaluate_ordinary_boundary_entry_plan};

pub(crate) fn evaluate_default_calling_applications(
    program: &super::CallingProgram,
    declarations: &[semantic_vocabulary::CallingAbiIdentity],
    target: target::TargetProfile,
    policy: CallingPolicy,
    dispatch_only_formal: Option<u32>,
) -> Result<Vec<calling_conventions::BoundaryCallingApplication>, String> {
    evaluate_default_calling_applications_with_owner(
        program,
        declarations,
        target,
        policy,
        dispatch_only_formal,
        None,
    )
}

pub(crate) fn evaluate_default_calling_applications_with_owner(
    program: &super::CallingProgram,
    declarations: &[semantic_vocabulary::CallingAbiIdentity],
    target: target::TargetProfile,
    policy: CallingPolicy,
    dispatch_only_formal: Option<u32>,
    owner: Option<&str>,
) -> Result<Vec<calling_conventions::BoundaryCallingApplication>, String> {
    let evaluate_one = |declaration: &semantic_vocabulary::CallingAbiIdentity| -> Result<calling_conventions::BoundaryCallingApplication, String> {
        let canonical = program.materialize_default(declaration, target)?;
        let signature = &canonical.policy;
        let geometry = &signature.geometry;
        let projection = calling_conventions::NativeCallProjection::new(
            signature.native_parameters()?,
            geometry.parameters.len(),
            dispatch_only_formal,
        )?;
        let graph = calling_conventions::BoundaryValueGraph {
            shapes: &geometry.shapes,
            fields: &geometry.fields,
        };
        let mut parameters = Vec::new();
        for parameter in projection.parameters() {
            let shape = match parameter.shape {
                calling_conventions::BoundaryNativeParameterShape::Semantic(root) => {
                    graph.classify(root, policy)?
                }
                calling_conventions::BoundaryNativeParameterShape::TargetFunctionPointer {
                    byte_size,
                    alignment,
                } => calling_conventions::ValueShape::integer(u32::from(byte_size), alignment),
            };
            parameters.push(shape);
        }
        let classified = calling_conventions::CallSignature {
            parameters,
            result: geometry
                .result
                .map(|root| graph.classify(root, policy))
                .transpose()?,
        };
        let ordinary = evaluate_ordinary_boundary_entry_plan(policy, &classified)
            .map_err(|diagnostic| diagnostic.to_string())?;
        // Direct callback slots already declare their binder and native
        // destination. The default ABI must carry that exact mapping alongside
        // its placements; it neither chooses an inbound entry plan nor guesses
        // which binder supplies a private layout field.
        let mut plan = ordinary.plan().clone();
        for parameter in projection.parameters() {
            if let calling_conventions::BoundaryNativeParameterOrigin::PrivateCallback {
                binder,
                ..
            } = parameter.origin
            {
                plan.call.callback_materializations.push(
                    calling_conventions::CallbackMaterialization {
                        binder,
                        destination: calling_conventions::NativePlace::Parameter(
                            parameter.identity,
                        ),
                    },
                );
            }
        }
        let validated =
            calling_conventions::validate_boundary_entry_plan_with_callback_materializations(
                plan,
                &classified,
                &signature.callbacks,
            )
            .map_err(|diagnostic| diagnostic.to_string())?;
        canonical.validate_opaque_movements(&validated, dispatch_only_formal)?;
        match owner {
            Some(owner) => {
                canonical.native_application_with_owner(&validated, dispatch_only_formal, owner)
            }
            None => canonical.native_application(&validated, dispatch_only_formal),
        }
    };
    let workers = worker_budget::current_workers().max(1);
    if workers <= 1 || declarations.len() < 4 {
        declarations.iter().map(evaluate_one).collect()
    } else {
        use worker_budget::prelude::*;
        let chunk_size = declarations.len().div_ceil(workers).max(1);
        let chunks = declarations
            .par_chunks(chunk_size)
            .map(|chunk| {
                chunk
                    .iter()
                    .map(evaluate_one)
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect_vec();
        let mut applications = Vec::with_capacity(declarations.len());
        for chunk in chunks {
            applications.extend(chunk?);
        }
        Ok(applications)
    }
}

#[test]
fn default_plans_and_deferred_owner_errors_follow_declaration_order() {
    use terminal_psi::{
        CallingAbiDeclaration, CallingAbiStorage, CallingSignatureTelescope, TerminalModule,
    };
    let mut module = TerminalModule::declarations();
    let mut identities = module.identities.clone().into_builder();
    let mut declarations = Vec::new();
    for name in ["third", "first", "fourth", "second", "missing", "later"] {
        let identity = semantic_vocabulary::CallingAbiIdentity {
            requirement_identity: name.into(),
            declaring_application: "Fixture".into(),
            operands: Vec::new(),
        };
        let physical_owner = if matches!(name, "missing" | "later") {
            Err(name.into())
        } else {
            Ok(semantic_vocabulary::CallingDeclarationOwner::BoundaryTrait)
        };
        module
            .interfaces
            .calling_abi_signatures
            .push(CallingAbiDeclaration {
                id: identity.id(),
                requirement_identity: identities.intern(name),
                declaring_application: identities.intern("Fixture"),
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner,
                storage: Ok(CallingAbiStorage {
                    parameters: Vec::new(),
                    result: None,
                    telescope: CallingSignatureTelescope {
                        parameters: Vec::new(),
                        binders: Vec::new(),
                        direct_callbacks: Vec::new(),
                    },
                }),
            });
        declarations.push(identity);
    }
    module.identities = identities.build();
    module
        .interfaces
        .calling_abi_signatures
        .sort_unstable_by_key(|row| row.id);
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let program = super::CallingProgram::new(artifact.into());
    let target = target::TargetProfile::from_canonical_target_name("linux_arm64").unwrap();
    let run = |workers, count| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                evaluate_default_calling_applications(
                    &program,
                    &declarations[..count],
                    target,
                    CallingPolicy::native_for_target(target.native_target()),
                    None,
                )
            })
    };
    let plans = run(1, 4).unwrap();
    assert!(plans.iter().map(|plan| &plan.abi).eq(&declarations[..4]));
    assert_eq!(run(16, 4).unwrap(), plans);
    assert_eq!(run(1, 6).unwrap_err(), "missing");
    assert_eq!(run(16, 6).unwrap_err(), "missing");
}
