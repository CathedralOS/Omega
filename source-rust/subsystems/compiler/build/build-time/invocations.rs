// Executes a single admitted compile-time Psi invocation without acquiring or compiling source.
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
    pub target: Option<&'input str>, // `None` means target-independent evaluation; layout_target must also be `None`.
    pub layout_target: Option<&'input layout_plans::LayoutTargetFacts>,
    pub arguments: &'input Arc<[BuildTimeValue]>, // Caller-level arguments retained verbatim in the receipt.
    pub inputs: &'input Arc<[BuildTimeValue]>, // Structural parameters passed to the Psi entry, including any issued LayoutTarget.
    pub supplies: &'input TerminalRuntimeSupplies,
    pub scalars: Option<&'input AdmittedScalarApplications>,
    pub observed_calls: &'input [terminal_interpreter::TerminalCallObservation],
}

/// One invocation, including its actual account. Execution accepts no replacement
/// inputs or meter and consumes the binding, so it cannot quietly replay a call.
pub struct ArtifactInvocation<'input> {
    entry: terminal_psi::TargetMachineCallable, // Sealed by `bind`; immutable across execution.
    layout_arguments: LayoutArguments,
    input: InvocationInput<'input>,
    meter: &'input mut EvaluationWorkMeter,
}

#[derive(Debug, Clone)]
pub struct InvocationReceipt {
    code: terminal_codec::TerminalExecutionIdentity,
    requester: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    entry: terminal_psi::TargetMachineCallable,
    target: Option<Box<str>>,
    arguments: Arc<[BuildTimeValue]>, // Checked by `Arc::ptr_eq` in `require_inputs` so callers cannot swap equal-looking slices.
    inputs: Arc<[BuildTimeValue]>,    // Same pointer-identity check as `arguments`.
    account: Option<EvaluationInvocationAccount>,
    usage: WorkUsage, // Actual metered charges even when execution fails.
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
    value: Result<InvocationValue, Box<str>>,
    receipt: InvocationReceipt,
}

pub type InvocationValue = (
    BuildTimeValue,
    Vec<terminal_interpreter::ObservedTerminalCall>,
);

impl InvocationOutcome {
    pub fn value(&self) -> &Result<InvocationValue, Box<str>> {
        &self.value
    }

    pub fn receipt(&self) -> &InvocationReceipt {
        &self.receipt
    }

    pub fn into_parts(self) -> (Result<InvocationValue, Box<str>>, InvocationReceipt) {
        (self.value, self.receipt)
    }
}

// FixedLayout::plan takes one target. Keep that position inline and
// reserve an exact span only for calls that issue several layout arguments.
#[derive(Debug)]
enum LayoutArguments {
    None,
    One(usize),
    Multiple(Box<[usize]>),
}

impl LayoutArguments {
    fn positions(&self) -> &[usize] {
        match self {
            Self::None => &[],
            Self::One(position) => std::slice::from_ref(position),
            Self::Multiple(positions) => positions,
        }
    }
}

fn bind_layout_arguments(
    target: Option<&str>,
    layout_target: Option<&layout_plans::LayoutTargetFacts>,
    inputs: &[BuildTimeValue],
) -> Result<LayoutArguments, &'static str> {
    if target.is_none() && layout_target.is_some() {
        return Err("target-independent evaluation cannot carry target observations");
    }
    let mut count = 0;
    let mut position = 0;
    for (index, input) in inputs.iter().enumerate() {
        let BuildTimeValue::LayoutTarget(facts) = input else {
            continue;
        };
        if target != Some(facts.profile.as_ref()) || layout_target != Some(facts) {
            return Err("issued layout context differs from the actual invocation target");
        }
        position = index;
        count += 1;
    }
    Ok(match count {
        0 => LayoutArguments::None,
        1 => LayoutArguments::One(position),
        _ => {
            let mut positions = Vec::with_capacity(count);
            positions.extend(inputs.iter().enumerate().filter_map(|(index, input)| {
                matches!(input, BuildTimeValue::LayoutTarget(_)).then_some(index)
            }));
            LayoutArguments::Multiple(positions.into_boxed_slice())
        }
    })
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
        let layout_arguments =
            bind_layout_arguments(input.target, input.layout_target, input.inputs)?;
        Ok(Self {
            layout_arguments,
            input,
            meter,
            entry,
        })
    }

    pub fn execute(mut self) -> InvocationOutcome {
        let value = self.run().map_err(String::into_boxed_str);
        let input = &self.input;
        // bind established the entry; execution cannot change this immutable code.
        let entry = self.entry;
        let receipt = InvocationReceipt {
            code: input.code.custody_identity(),
            requester: input.admission.requester(),
            entry,
            target: input.target.map(Box::from),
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
        let target_arguments = self.layout_arguments.positions();
        // We validate every structural parameter contract before projecting any
        // contents so contract mismatches report cleanly rather than failing
        // midway through projection. Minted identities are 1-based (`position + 1`)
        // to match `OpaqueInputs::Invocation` in `projection.rs`.
        let mut inputs = Vec::with_capacity(entry.structural_parameters.len());
        for (position, parameter) in entry.structural_parameters.iter().enumerate() {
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
                return Err("source input changed its checked input contract".into());
            }
            let identity = u64::try_from(position)
                .ok()
                .and_then(|position| position.checked_add(1))
                .ok_or("source input identity exceeds its host namespace")?;
            inputs.push(terminal_interpreter::TerminalStructuralValue::minted(
                identity,
                parameter.structural_type,
                Vec::new(),
            ));
        }
        // Preserve input contract diagnostics before attempting any projection.
        let mut contents = Vec::with_capacity(inputs.len() - target_arguments.len());
        for (position, (parameter, value)) in entry
            .structural_parameters
            .iter()
            .zip(self.input.inputs.iter())
            .enumerate()
        {
            if matches!(value, BuildTimeValue::LayoutTarget(_)) {
                continue;
            }
            contents.push(crate::projection::input_contents(
                &program,
                u32::try_from(position)
                    .map_err(|_| "source input exceeds its argument namespace")?,
                parameter.structural_type,
                value,
            )?);
        }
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
        let issued = if target_arguments.is_empty() {
            None
        } else {
            Some((
                self.input
                    .layout_target
                    .ok_or("issued layout argument lost its immutable facts")?,
                target_arguments,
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
            ) => crate::projection::invocation_result_value(
                &instance,
                result_type.ok_or("source invocation lost its structured result type")?,
                &inputs,
                self.input.inputs,
            ),
            TerminalExecutionStatus::SponsorExhausted(_)
            | TerminalExecutionStatus::AwaitingEffect(_)
            | TerminalExecutionStatus::HostComputationPending(_)
            | TerminalExecutionStatus::Crashed(_)
            | TerminalExecutionStatus::ExternalCompletion(_) => Err(format!(
                "source invocation did not complete normally: {status:?}"
            )),
        }?;
        Ok((value, instance.take_call_observations()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use layout_plans::LayoutTargetFacts;

    fn facts() -> LayoutTargetFacts {
        LayoutTargetFacts {
            profile: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        }
    }

    #[test]
    fn layout_arguments_retain_structural_positions() {
        let layout = facts();
        let target = Some(layout.profile.as_ref());
        let inputs = [
            BuildTimeValue::Unit,
            BuildTimeValue::LayoutTarget(layout.clone()),
            BuildTimeValue::Int(17),
            BuildTimeValue::LayoutTarget(layout.clone()),
        ];
        assert!(
            bind_layout_arguments(None, None, &inputs[..1])
                .unwrap()
                .positions()
                .is_empty()
        );
        assert!(
            bind_layout_arguments(target, Some(&layout), &inputs[..1])
                .unwrap()
                .positions()
                .is_empty()
        );
        assert_eq!(
            bind_layout_arguments(target, Some(&layout), &inputs[..3])
                .unwrap()
                .positions(),
            &[1]
        );
        assert_eq!(
            bind_layout_arguments(target, Some(&layout), &inputs)
                .unwrap()
                .positions(),
            &[1, 3]
        );
        assert_eq!(
            bind_layout_arguments(target, Some(&layout), &inputs[1..2])
                .unwrap()
                .positions(),
            &[0]
        );
    }

    #[test]
    fn issued_layout_checks_the_profile_and_all_geometry() {
        let layout = facts();
        let target = Some(layout.profile.as_ref());
        let issued = BuildTimeValue::LayoutTarget(layout.clone());
        let inputs = std::slice::from_ref(&issued);
        assert_eq!(
            bind_layout_arguments(None, Some(&layout), inputs).unwrap_err(),
            "target-independent evaluation cannot carry target observations"
        );
        assert!(bind_layout_arguments(None, None, inputs).is_err());
        assert!(bind_layout_arguments(target, None, inputs).is_err());
        assert!(bind_layout_arguments(Some("linux_arm64"), Some(&layout), inputs).is_err());
        for changed in [
            LayoutTargetFacts {
                profile: "linux_arm64".into(),
                ..layout.clone()
            },
            LayoutTargetFacts {
                pointer_size: 16,
                ..layout.clone()
            },
            LayoutTargetFacts {
                pointer_alignment: 4,
                ..layout.clone()
            },
            LayoutTargetFacts {
                case_tag_size: 8,
                ..layout.clone()
            },
            LayoutTargetFacts {
                case_tag_alignment: 2,
                ..layout.clone()
            },
            LayoutTargetFacts {
                little_endian: false,
                ..layout.clone()
            },
        ] {
            let inputs = [issued.clone(), BuildTimeValue::LayoutTarget(changed)];
            assert_eq!(
                bind_layout_arguments(target, Some(&layout), &inputs).unwrap_err(),
                "issued layout context differs from the actual invocation target"
            );
        }
    }
}
