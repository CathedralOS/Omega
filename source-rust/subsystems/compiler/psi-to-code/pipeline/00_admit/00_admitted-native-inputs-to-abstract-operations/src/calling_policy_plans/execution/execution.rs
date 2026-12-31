//! Execute an already admitted policy over its exact native signature.
//! No source producer or Build callback participates in this invocation.

// Support module for `calling_policy_plans`: prepares interpreter runtime supplies and scalar inputs once per policy, then executes the policy on an encoded `CallingPolicySignature`, charges result custody, and decodes/validates the returned plan.

use super::values::{
    decode_direct_accepted_plan, encode_sparse_signature, plan_value, signature_contents,
};
use super::{
    CallingScalarScope, TerminalCallingPolicyInvocation, complete_calling_scalar_inputs,
    decode_boundary_plan_result, encode_calling_policy_signature, validate_calling_policy_result,
};
use calling_conventions::ValidatedBoundaryEntryPlan;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation,
    TerminalRuntimeSupplyRequest, TerminalStructuralInputs, TerminalStructuralValue,
};
use terminal_psi::TargetMachineCallable;
use terminal_work::WorkUsage;

pub(super) struct PreparedTerminalCallingPolicy<'input> {
    program: terminal_interpreter::TerminalProgram<'input>,
    analysis: &'input terminal_interpreter::TerminalCallableAnalysis<'input, 'input>,
    target: target::TargetProfile,
    installation: terminal_interpreter::TerminalRuntimeSupplies,
    scalars: psi_scalar_applications::AdmittedScalarApplications,
    parameter_type: semantic_vocabulary::StructuralTypeId,
    result_type: semantic_vocabulary::StructuralTypeId,
}

pub(super) fn prepare_terminal_calling_policy<'input>(
    artifact: &'input terminal_codec::CanonicalTerminalArtifact,
    analysis: &'input terminal_interpreter::TerminalCallableAnalysis<'input, 'input>,
    entry: TargetMachineCallable,
    target: target::TargetProfile,
    admission: &build_model::admission::AdmittedCompilerEvaluation,
    meter: &mut build_model::work::EvaluationWorkMeter,
) -> Result<PreparedTerminalCallingPolicy<'input>, String> {
    let selected =
        psi_target_layouts::terminal_target_context(artifact.view(), target.target_name());
    let facts = target
        .layout_target_facts()
        .ok_or("calling policy target has no layout facts")?;
    let layouts = psi_target_layouts::admit_target_layouts(artifact.view(), &selected, &facts)
        .map_err(|error| format!("calling policy target layouts: {error:?}"))?;
    let selected_entry = selected
        .entry(selected.terminal_psi(), artifact.semantic_module(), entry)
        .map_err(|error| format!("calling policy canonical selection: {error}"))?;
    admission.require_invocation(
        artifact.view(),
        target.target_name(),
        TargetMachineCallable::Machine(selected_entry),
    )?;
    let providers = admission.providers();
    let program = analysis.program();
    let installation = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            installation: Some(providers),
            host_imports: &[],
            external_completions: &[],
            entry: Some(entry),
            target_machines: Some(&selected),
            target_layouts: Some(&layouts),
        })
        .map_err(|error| format!("calling policy selection: {error:?}"))?;
    let requirements = program
        .execution_requirements(terminal_interpreter::TerminalExecutionRequirementsRequest {
            installation: Some(&installation),
            callable_analysis: Some(analysis),
            ..Default::default()
        })
        .map_err(|error| format!("calling policy demands: {error:?}"))?;
    let missing_boundary = requirements.missing_providers.first().copied().or_else(|| {
        requirements.imports.iter().copied().find(|boundary| {
            artifact
                .semantic_module()
                .boundary_machine(*boundary)
                .is_some_and(|decl| {
                    decl.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                })
        })
    });
    if let Some(boundary) = missing_boundary {
        let module = artifact.semantic_module();
        let declaration = module
            .boundary_machine(boundary)
            .ok_or("calling policy's missing provider has no boundary declaration")?;
        let identity = module
            .identities
            .text(declaration.identity)
            .ok_or("calling policy's missing provider has no callable identity")?;
        let display = application_identity::type_identity::callable_display_path(identity);
        let display = if !display.contains(".omg::")
            && let Some(proof_decl) = module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(TargetMachineCallable::Boundary(boundary))
            && let Some(Ok(facts)) = module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_headers
                .iter()
                .find(|(_, header)| header.declaration == proof_decl)
                .map(|(_, header)| &header.compiler_evaluation)
            && facts.name.contains(".omg::")
        {
            std::borrow::Cow::Borrowed(facts.name.as_ref())
        } else {
            display
        };
        return Err(format!(
            "calling policy calls `{display}` without a selected provider for target `{}`",
            target.target_name(),
        ));
    }
    let mut demanded = requirements.scalar_applications;
    for application in requirements.scalar_entry_conditions {
        if !demanded.contains(&application) {
            demanded.push(application);
        }
    }
    let declaration = artifact
        .semantic_module()
        .scalars
        .scalar_applications
        .proof_scope
        .callable_declaration(TargetMachineCallable::Machine(selected_entry))
        .ok_or("calling policy entry has no exact checked proof declaration")?;
    let scalars = complete_calling_scalar_inputs(
        artifact,
        target,
        CallingScalarScope::Invocation {
            declaration,
            applications: &demanded,
        },
        providers,
        meter,
    )?;
    // Reuse the initial runtime supply installation unless scalar completion resolved a different layout set.
    let installation = if scalars.primary().layouts() == Some(&layouts) {
        installation
    } else {
        program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                native_code_layouts: None,
                x86_flags: None,
                memory_ordering: None,
                installation: Some(providers),
                host_imports: &[],
                external_completions: &[],
                entry: Some(entry),
                target_machines: Some(&selected),
                target_layouts: scalars.primary().layouts(),
            })
            .map_err(|error| format!("calling policy scalar installation: {error:?}"))?
    };
    let installed_entry = program
        .entry_installed(&installation)
        .map_err(|error| format!("calling policy entry: {error:?}"))?;
    if !installed_entry.scalar_parameters.is_empty() {
        return Err("calling policy entry must have one structural signature argument".into());
    }
    let [parameter] = installed_entry.structural_parameters else {
        return Err("calling policy entry must have one structural signature argument".into());
    };
    let result_type = installed_entry
        .result
        .structural()
        .ok_or("calling policy result must be structural")?
        .structural_type;
    // Both entry signatures use this exact installation and scalar geometry.
    // Share only the immutable program. Each evaluation still instantiates
    // and checks its own arguments, account, requirements and returned plan.
    let program = program.with_execution_context(Some(&installation), Some(&scalars));
    Ok(PreparedTerminalCallingPolicy {
        program,
        analysis,
        target,
        installation,
        scalars,
        parameter_type: parameter.structural_type,
        result_type,
    })
}

impl PreparedTerminalCallingPolicy<'_> {
    pub(super) fn execute(
        &self,
        signature: &super::CallingPolicySignature,
        account: build_model::accounting::EvaluationInvocationAccount,
        meter: &mut build_model::work::EvaluationWorkMeter,
    ) -> Result<(ValidatedBoundaryEntryPlan, Option<u32>), String> {
        if signature.target != self.target.native_target() {
            return Err("calling policy target differs from its materialized signature".into());
        }
        let program = self.analysis.program();
        let sparse_overrides = encode_sparse_signature(program, 0, self.parameter_type, signature)?;
        let full_contents;
        let zero_args: &[u32];
        let leaf_overrides: &[terminal_interpreter::TerminalStructuralContents];
        let contents_slice: &[terminal_interpreter::TerminalStructuralContents];
        if let Some(ref sparse) = sparse_overrides {
            zero_args = &[0];
            leaf_overrides = std::slice::from_ref(sparse);
            contents_slice = &[];
        } else {
            let argument = encode_calling_policy_signature(signature)?;
            full_contents = [signature_contents(program, self.parameter_type, &argument)?];
            zero_args = &[];
            leaf_overrides = &[];
            contents_slice = &full_contents;
        }
        let arguments = [TerminalStructuralValue::minted(
            1,
            self.parameter_type,
            Vec::new(),
        )];
        let mut instance = self
            .program
            .instantiate_with_callable_analysis(
                TerminalInstantiation {
                    float_evaluation:
                        terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
                    structural_inputs: TerminalStructuralInputs {
                        arguments: &arguments,
                        contents: contents_slice,
                        zero_initialized_arguments: zero_args,
                        zero_initialized_leaf_overrides: leaf_overrides,
                        ..Default::default()
                    },
                    installation: Some(&self.installation),
                    account: Some(&account),
                    scalar_admission: Some(&self.scalars),
                    ..Default::default()
                },
                self.analysis,
            )
            .map_err(|error| format!("calling policy arguments: {error:?}"))?;
        let result = instance
            .invoke(meter)
            .map_err(|error| format!("calling policy execution: {error:?}"))?;
        match result {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Structural(_))
            | TerminalExecutionStatus::Complete(TerminalExecutionResult::ScalarCase(_)) => {}
            status @ TerminalExecutionStatus::Complete(_)
            | status @ TerminalExecutionStatus::SponsorExhausted(_)
            | status @ TerminalExecutionStatus::AwaitingEffect(_)
            | status @ TerminalExecutionStatus::HostComputationPending(_)
            | status @ TerminalExecutionStatus::Crashed(_)
            | status @ TerminalExecutionStatus::ExternalCompletion(_) => {
                return Err(format!(
                    "calling policy did not return a structural plan: {status:?}"
                ));
            }
        }
        let (plan, dispatch) = if let Some((plan, dispatch, cells, bytes)) =
            decode_direct_accepted_plan(&instance, self.result_type, self.target.native_target())?
        {
            account
                .charge_result_custody(cells, bytes)
                .map_err(|error| format!("calling policy result custody: {error}"))?;
            (plan, dispatch)
        } else {
            let value = plan_value(&instance, self.result_type)?;
            let cells = value
                .retained_cell_count()
                .ok_or("calling policy result cell count overflowed")?;
            let bytes = value
                .retained_text_byte_count()
                .ok_or("calling policy result payload count overflowed")?;
            account
                .charge_result_custody(cells, bytes)
                .map_err(|error| format!("calling policy result custody: {error}"))?;
            decode_boundary_plan_result(&value, self.target.native_target())?
        };
        let (validated, dispatch_only) = validate_calling_policy_result(plan, signature, dispatch)?;
        instance
            .close()
            .map_err(|error| format!("calling policy close: {error:?}"))?;
        Ok((validated, dispatch_only))
    }
}

pub(super) fn evaluate_terminal_calling_policy(
    invocation: TerminalCallingPolicyInvocation<'_>,
) -> Result<(ValidatedBoundaryEntryPlan, Option<u32>, WorkUsage), String> {
    let TerminalCallingPolicyInvocation {
        artifact,
        analysis,
        entry,
        target,
        signature,
        account,
        admission,
    } = invocation;
    if signature.target != target.native_target() {
        return Err("calling policy target differs from its materialized signature".into());
    }
    let mut meter = build_model::work::sponsored_meter(account.clone(), None)
        .map_err(|error| format!("calling policy work: {error:?}"))?;
    let prepared =
        prepare_terminal_calling_policy(artifact, analysis, entry, target, &admission, &mut meter)?;
    let (validated, dispatch_only) = prepared.execute(signature, account, &mut meter)?;
    Ok((validated, dispatch_only, meter.into_usage()))
}
