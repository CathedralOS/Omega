// Binds Terminal IEEE float and integer comparisons in the execution scope to settled compiler-intrinsic provider plans.

use super::comparison_occurrences::{
    TerminalIeeeFloatComparisonOccurrenceProposal, TerminalIntegerComparisonOccurrenceProposal,
};
use boundary_applications::{BoundaryApplicationRealization, TerminalBoundaryApplicationCoverage};
use diagnostics::Diagnostic;
use native_intrinsics::{
    CompilerIntrinsicExecutionIdentity, CompilerPrimitiveFloatBinaryOperation,
};
use semantic_vocabulary::{IeeeFloatComparisonOperation, IeeeFloatFormat};

pub struct SelectedComparisonOccurrences {
    pub ieee_float: Vec<TerminalIeeeFloatComparisonOccurrenceProposal>, // Must cover every `IeeeFloatCompare` in `execution_machines`.
    pub integer: Vec<TerminalIntegerComparisonOccurrenceProposal>, // Only integer comparisons backed by an explicit boundary realization; builtins may be omitted.
}

pub fn settle_comparison_occurrences(
    module: &terminal_psi::TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    coverage: &TerminalBoundaryApplicationCoverage,
    execution_machines: &[semantic_vocabulary::MachineId],
) -> Result<SelectedComparisonOccurrences, Vec<Diagnostic>> {
    let plans = selected.plans();
    let plan_digests = selected.plan_digests();
    let mut plan_indices = plan_digests
        .iter()
        .enumerate()
        .map(|(index, digest)| (*digest.as_bytes(), index))
        .collect::<Vec<_>>();
    if plan_indices.len() > 1 {
        plan_indices.sort_unstable_by_key(|(identity, _)| *identity);
    }
    let realizations = coverage.realizations().rows();
    let mut occurrences = SelectedComparisonOccurrences {
        ieee_float: Vec::new(),
        integer: Vec::new(),
    };
    for machine in module
        .machines
        .iter()
        .filter(|machine| execution_machines.binary_search(&machine.id).is_ok())
    {
        for operation in machine.operations() {
            use terminal_psi::OperationKind;
            if !matches!(
                operation.kind,
                OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::IntegerEqual { .. }
                    | terminal_psi::integer_less_or_equal_pair_pattern!(..)
            ) {
                continue;
            }
            let fail = |reason: &str| {
                vec![
                    Diagnostic::error(format!(
                        "Terminal comparison {}: {reason}",
                        operation.id.get()
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            };
            // Every IEEE float comparison requires a settled provider plan,
            // whereas integer comparisons may fall back to builtin lowering
            // when no boundary realization row is present.
            let Ok(row_index) = realizations
                .binary_search_by_key(&operation.id.get(), |row| row.terminal_operation().get())
            else {
                if matches!(operation.kind, OperationKind::IeeeFloatCompare { .. }) {
                    return Err(fail("has no selected boundary execution"));
                }
                continue;
            };
            let row = &realizations[row_index];
            let identity = row
                .selected_plan_digest()
                .ok_or_else(|| fail("comparison requires a checked or intrinsic provider plan"))?;
            let position = plan_indices.partition_point(|(digest, _)| digest < identity);
            let Some((digest, provider_plan_index)) = plan_indices.get(position) else {
                return Err(fail("selected execution names an absent provider plan"));
            };
            if digest != identity
                || plan_indices
                    .get(position + 1)
                    .is_some_and(|(next, _)| next == identity)
            {
                return Err(fail(
                    "selected execution does not name one exact provider plan",
                ));
            }
            let provider_plan_index = *provider_plan_index;
            let provider_plan_commitment = plan_digests[provider_plan_index];
            let BoundaryApplicationRealization::ExactCompilerIntrinsic { execution } =
                row.realization()
            else {
                return Err(fail("requires an exact comparison execution"));
            };
            match (&operation.kind, execution) {
                (
                    OperationKind::IeeeFloatCompare { comparison, .. },
                    CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary {
                        operation: selected_operation,
                        format,
                    },
                ) => {
                    use CompilerPrimitiveFloatBinaryOperation as Selected;
                    let selected_comparison = match selected_operation {
                        Selected::Equal => IeeeFloatComparisonOperation::Equal,
                        Selected::NotEqual => IeeeFloatComparisonOperation::NotEqual,
                        Selected::Less => IeeeFloatComparisonOperation::Less,
                        Selected::LessOrEqual => IeeeFloatComparisonOperation::LessOrEqual,
                        Selected::Greater => IeeeFloatComparisonOperation::Greater,
                        Selected::GreaterOrEqual => IeeeFloatComparisonOperation::GreaterOrEqual,
                        Selected::Add
                        | Selected::Subtract
                        | Selected::Multiply
                        | Selected::Divide => {
                            return Err(fail("selected execution is not a float comparison"));
                        }
                    };
                    if *comparison != selected_comparison {
                        return Err(fail("selected float execution changes comparison meaning"));
                    }
                    occurrences
                        .ieee_float
                        .push(TerminalIeeeFloatComparisonOccurrenceProposal {
                            terminal_machine: machine.id,
                            terminal_operation: operation.id,
                            provider_plan_index,
                            provider_plan_commitment,
                            comparison: *comparison,
                            format: match format {
                                numeric_literals::FloatFormat::F32 => IeeeFloatFormat::Binary32,
                                numeric_literals::FloatFormat::F64 => IeeeFloatFormat::Binary64,
                            },
                        });
                }
                (
                    OperationKind::IntegerEqual { .. }
                    | terminal_psi::integer_less_or_equal_pair_pattern!(..),
                    CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
                        operation: comparison,
                        integer_type,
                    },
                ) => {
                    occurrences
                        .integer
                        .push(TerminalIntegerComparisonOccurrenceProposal {
                            terminal_machine: machine.id,
                            terminal_operation: operation.id,
                            provider_plan_index,
                            provider_plan_commitment,
                            comparison: *comparison,
                            integer_type: *integer_type,
                        });
                }
                _ => return Err(fail("selected execution has the wrong comparison family")),
            }
        }
    }
    TerminalIeeeFloatComparisonOccurrenceProposal::validate_roster_with_digests(
        module,
        plans,
        Some(plan_digests),
        &occurrences.ieee_float,
        execution_machines,
    )
    .and_then(|()| {
        TerminalIntegerComparisonOccurrenceProposal::validate_roster_with_digests(
            module,
            plans,
            Some(plan_digests),
            &occurrences.integer,
            execution_machines,
        )
    })
    .map_err(|message| {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    Ok(occurrences)
}
