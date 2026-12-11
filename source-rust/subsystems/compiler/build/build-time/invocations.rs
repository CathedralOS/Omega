//! Execute one admitted call without acquiring or compiling source.
//!
//! The caller supplies accepted immutable code, its sealed selection admission,
//! arguments and already admitted target supplies. Preparation and execution have
//! separate ownership: this package cannot depend on a source representation or
//! a compiler producer. Sharing code never shares an execution or its work account.
use build_model::values::BuildTimeValue;

use build_model::accounting::EvaluationInvocationAccount;
use build_model::admission::AdmittedCompilerEvaluation;
use build_model::work::EvaluationWorkMeter;
use psi_scalar_applications::AdmittedScalarApplications;
use std::sync::Arc;
use terminal_codec::TerminalExecutionView;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalRuntimeSupplies,
};
use terminal_work::WorkUsage;

/// Values and observations offered for one call. `bind` checks these against
/// the independently admitted code and supplies before sealing the invocation.
pub struct InvocationInput<'input> {
    pub code: TerminalExecutionView<'input>,
    pub admission: &'input AdmittedCompilerEvaluation,
    pub target: Option<&'input str>,
    pub layout_target: Option<&'input layout_plans::LayoutTargetFacts>,
    pub arguments: &'input Arc<[BuildTimeValue]>,
    pub inputs: &'input Arc<[BuildTimeValue]>,
    pub supplies: &'input TerminalRuntimeSupplies,
    pub scalars: Option<&'input AdmittedScalarApplications>,
    pub observed_calls: &'input [terminal_interpreter::TerminalCallObservation],
}

/// One invocation, including its actual account. Execution accepts no replacement
/// inputs or meter and consumes the binding, so it cannot quietly replay a call.
pub struct ArtifactInvocation<'input> {
    entry: terminal_psi::TargetMachineCallable,
    input: InvocationInput<'input>,
    meter: &'input mut EvaluationWorkMeter,
}

#[derive(Debug, Clone)]
pub struct InvocationReceipt {
    code: terminal_codec::TerminalExecutionIdentity,
    requester: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    entry: terminal_psi::TargetMachineCallable,
    target: Option<String>,
    arguments: Arc<[BuildTimeValue]>,
    inputs: Arc<[BuildTimeValue]>,
    account: Option<EvaluationInvocationAccount>,
    usage: WorkUsage,
}

impl InvocationReceipt {
    pub fn code(&self) -> &terminal_codec::TerminalExecutionIdentity {
        &self.code
    }
    pub fn require_inputs(
        &self,
        arguments: &Arc<[BuildTimeValue]>,
        inputs: &Arc<[BuildTimeValue]>,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), String> {
        if !Arc::ptr_eq(&self.arguments, arguments)
            || !Arc::ptr_eq(&self.inputs, inputs)
            || !self.same_account(account)
        {
            return Err("internal compiler error: invocation record changed its bound arguments, inputs, or accounting".into());
        }
        Ok(())
    }
    pub fn arguments(&self) -> &[BuildTimeValue] {
        &self.arguments
    }
    pub fn usage(&self) -> &WorkUsage {
        &self.usage
    }
    pub fn same_account(&self, account: Option<&EvaluationInvocationAccount>) -> bool {
        match (self.account.as_ref(), account) {
            (Some(expected), Some(actual)) => expected.same_invocation(actual),
            (None, None) => true,
            _ => false,
        }
    }
    pub fn require_admission(
        &self,
        code: TerminalExecutionView<'_>,
        admission: &AdmittedCompilerEvaluation,
    ) -> Result<(), String> {
        admission.require_invocation(code, self.target.as_deref(), self.entry)?;
        if self.code != code.custody_identity() || self.requester != admission.requester() {
            return Err(
                "internal compiler error: invocation record changed its allowed caller or code"
                    .into(),
            );
        }
        Ok(())
    }
}

/// A failed execution returns its actual charges and the same bound invocation.
pub struct InvocationOutcome {
    value: Result<InvocationValue, String>,
    receipt: InvocationReceipt,
}

pub type InvocationValue = (
    BuildTimeValue,
    Vec<terminal_interpreter::ObservedTerminalCall>,
);

impl InvocationOutcome {
    pub fn value(&self) -> &Result<InvocationValue, String> {
        &self.value
    }

    pub fn receipt(&self) -> &InvocationReceipt {
        &self.receipt
    }

    pub fn into_parts(self) -> (Result<InvocationValue, String>, InvocationReceipt) {
        (self.value, self.receipt)
    }
}

impl<'input> ArtifactInvocation<'input> {
    pub fn bind(
        input: InvocationInput<'input>,
        meter: &'input mut EvaluationWorkMeter,
    ) -> Result<Self, String> {
        let entry = input.supplies.require_compiler_evaluation(
            input.code,
            input.admission,
            input.scalars,
        )?;
        input
            .admission
            .require_invocation(input.code, input.target, entry)?;
        if input.target.is_none() && input.layout_target.is_some() {
            return Err("target-independent evaluation cannot carry target observations".into());
        }
        for argument in input.inputs.iter() {
            if let BuildTimeValue::LayoutTarget(facts) = argument
                && (input.target != Some(facts.profile.as_str())
                    || input.layout_target != Some(facts))
            {
                return Err(
                    "issued layout context differs from the actual invocation target".into(),
                );
            }
        }
        Ok(Self {
            input,
            meter,
            entry,
        })
    }

    pub fn execute(mut self) -> InvocationOutcome {
        let value = self.run();
        let input = &self.input;
        // bind established the entry; execution cannot change this immutable code.
        let entry = self.entry;
        let receipt = InvocationReceipt {
            code: input.code.custody_identity(),
            requester: input.admission.requester(),
            entry,
            target: input.target.map(str::to_owned),
            arguments: Arc::clone(input.arguments),
            inputs: Arc::clone(input.inputs),
            account: self.meter.payment().invocation().cloned(),
            usage: self.meter.usage().clone(),
        };
        InvocationOutcome { value, receipt }
    }

    fn run(
        &mut self,
    ) -> Result<
        (
            BuildTimeValue,
            Vec<terminal_interpreter::ObservedTerminalCall>,
        ),
        String,
    > {
        let view = self.input.code;
        let meter = &mut *self.meter;
        let program = TerminalProgram::borrow(view).map_err(|error| error.to_string())?;
        let entry = program
            .entry_installed(self.input.supplies)
            .map_err(|error| format!("source invocation entry: {error:?}"))?;
        if !entry.scalar_parameters.is_empty()
            || entry.structural_parameters.len() != self.input.inputs.len()
        {
            return Err(
                "internal compiler error: source invocation has unmatched host input parameters"
                    .into(),
            );
        }
        let inputs = entry
            .structural_parameters
            .iter()
            .enumerate()
            .map(|(position, parameter)| {
                let declaration = program
                    .module()
                    .structural_type(parameter.structural_type)
                    .ok_or("source input lost its canonical declaration")?;
                let issued = matches!(self.input.inputs[position], BuildTimeValue::LayoutTarget(_));
                if (issued
                    && (declaration.shape != terminal_psi::StructuralTypeShape::Opaque
                        || parameter.access != terminal_psi::StructuralAccess::Owned))
                    || !matches!(
                        parameter.access,
                        terminal_psi::StructuralAccess::Owned
                            | terminal_psi::StructuralAccess::SharedBorrow
                    )
                    || !parameter.qualifications.is_empty()
                    || !parameter.projected_qualifications.is_empty()
                    || !parameter.additional_input_qualifications.is_empty()
                {
                    return Err("source input changed its checked input contract");
                }
                let identity = u64::try_from(position)
                    .ok()
                    .and_then(|position| position.checked_add(1))
                    .ok_or("source input identity exceeds its host namespace")?;
                Ok(terminal_interpreter::TerminalStructuralValue::minted(
                    identity,
                    parameter.structural_type,
                    Vec::new(),
                ))
            })
            .collect::<Result<Vec<_>, &str>>()?;
        let contents = entry
            .structural_parameters
            .iter()
            .zip(self.input.inputs.iter())
            .enumerate()
            .filter(|(_, (_, value))| !matches!(value, BuildTimeValue::LayoutTarget(_)))
            .map(|(position, (parameter, value))| {
                crate::projection::input_contents(
                    &program,
                    u32::try_from(position)
                        .map_err(|_| "source input exceeds its argument namespace")?,
                    parameter.structural_type,
                    value,
                )
            })
            .collect::<Result<Vec<_>, String>>()?;
        let result_type = entry
            .result
            .structural()
            .map(|result| result.structural_type);
        let account = meter.payment().invocation().cloned();
        let request = TerminalInstantiation {
            account: account.as_ref(),
            installation: Some(self.input.supplies),
            scalar_admission: self.input.scalars,
            structural_inputs: terminal_interpreter::TerminalStructuralInputs {
                arguments: &inputs,
                contents: &contents,
                ..Default::default()
            },
            ..Default::default()
        };
        let target_arguments: Vec<usize> = if self.input.layout_target.is_some() {
            self.input
                .inputs
                .iter()
                .enumerate()
                .filter_map(|(argument_index, input)| {
                    matches!(input, BuildTimeValue::LayoutTarget(_)).then_some(argument_index)
                })
                .collect()
        } else {
            Vec::new()
        };
        let issued = if target_arguments.is_empty() {
            None
        } else {
            Some((
                self.input
                    .layout_target
                    .ok_or("issued layout argument lost its immutable facts")?,
                target_arguments.as_slice(),
            ))
        };
        let mut instance = program
            .instantiate_compiler_evaluation(
                request,
                self.input.admission,
                issued,
                self.input.observed_calls,
            )
            .map_err(|error| format!("source invocation preparation: {error:?}"))?;
        let status = instance
            .invoke(meter)
            .map_err(|error| format!("source invocation execution: {error:?}"))?;
        let value = match status {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
                Ok(BuildTimeValue::Unit)
            }
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) => {
                crate::projection::scalar_result(instance.program(), value)
            }
            TerminalExecutionStatus::Complete(
                TerminalExecutionResult::Structural(_)
                | TerminalExecutionResult::ScalarCase(_)
                | TerminalExecutionResult::ScalarArray(_),
            ) => {
                let opaque_inputs = inputs
                    .iter()
                    .zip(self.input.inputs.iter())
                    .collect::<Vec<_>>();
                crate::projection::result_value(
                    &instance,
                    result_type.ok_or("source invocation lost its structured result type")?,
                    &opaque_inputs,
                )
            }
            other => Err(format!(
                "source invocation did not complete normally: {other:?}"
            )),
        }?;
        Ok((value, instance.take_call_observations()))
    }
}
