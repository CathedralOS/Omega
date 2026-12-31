use std::borrow::Cow;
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

pub fn settle_comparison_occurrences<'module>(
    module: &'module terminal_psi::TerminalModule,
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
    // Dense `MachineId` membership table for O(1) scope filtering, with binary
    // search for out-of-range sparse IDs.
    let dense_limit = execution_machines
        .len()
        .saturating_mul(4)
        .saturating_add(64);
    let mut dense_scope = vec![false; dense_limit];
    for &machine_id in execution_machines {
        if let Ok(raw) = usize::try_from(machine_id.get())
            && raw < dense_limit
        {
            dense_scope[raw] = true;
        }
    }
    let in_scope = |machine_id: semantic_vocabulary::MachineId| -> bool {
        if let Ok(raw) = usize::try_from(machine_id.get())
            && raw < dense_scope.len()
        {
            return dense_scope[raw];
        }
        execution_machines.binary_search(&machine_id).is_ok()
    };
    let scan_machines = |start_slot: usize, machines: &'module [terminal_psi::TerminalMachine]| {
        let mut comparisons: Vec<(
            usize,
            &'module terminal_psi::TerminalMachine,
            Cow<'module, terminal_psi::Operation>,
        )> = Vec::new();
        let mut local = SelectedComparisonOccurrences {
            ieee_float: Vec::new(),
            integer: Vec::new(),
        };
        for (offset, machine) in machines.iter().enumerate() {
            if !in_scope(machine.id) {
                continue;
            }
            let machine_slot = start_slot + offset;
            let mut visit_operation =
                |operation: Cow<'module, terminal_psi::Operation>| -> Result<(), Vec<Diagnostic>> {
                    use terminal_psi::OperationKind;
                    if !matches!(
                        operation.kind,
                        OperationKind::IeeeFloatCompare { .. }
                            | OperationKind::IntegerEqual { .. }
                            | terminal_psi::integer_less_or_equal_pair_pattern!(..)
                    ) {
                        return Ok(());
                    }
                    if matches!(operation.kind, OperationKind::IeeeFloatCompare { .. }) {
                        comparisons.push((machine_slot, machine, operation.clone()));
                    }
                    let fail = |reason: &str| {
                        vec![
                            Diagnostic::error(format!(
                                "Terminal comparison {}: {reason}",
                                operation.id.get()
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                        ]
                    };
                    // Every IEEE float comparison requires a settled provider plan,
                    // whereas integer comparisons may fall back to builtin lowering
                    // when no boundary realization row is present.
                    let Ok(row_index) = realizations
                        .binary_search_by_key(&operation.id.get(), |row| {
                            row.terminal_operation().get()
                        })
                    else {
                        if matches!(operation.kind, OperationKind::IeeeFloatCompare { .. }) {
                            return Err(fail("has no selected boundary execution"));
                        }
                        return Ok(());
                    };
                    let row = &realizations[row_index];
                    let identity = row.selected_plan_digest().ok_or_else(|| {
                        fail("comparison requires a checked or intrinsic provider plan")
                    })?;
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
                                Selected::GreaterOrEqual => {
                                    IeeeFloatComparisonOperation::GreaterOrEqual
                                }
                                Selected::Add
                                | Selected::Subtract
                                | Selected::Multiply
                                | Selected::Divide => {
                                    return Err(fail(
                                        "selected execution is not a float comparison",
                                    ));
                                }
                            };
                            if *comparison != selected_comparison {
                                return Err(fail(
                                    "selected float execution changes comparison meaning",
                                ));
                            }
                            local
                                .ieee_float
                                .push(TerminalIeeeFloatComparisonOccurrenceProposal {
                                    terminal_machine: machine.id,
                                    terminal_operation: operation.id,
                                    provider_plan_index,
                                    provider_plan_commitment,
                                    comparison: *comparison,
                                    format: match format {
                                        numeric_literals::FloatFormat::F32 => {
                                            IeeeFloatFormat::Binary32
                                        }
                                        numeric_literals::FloatFormat::F64 => {
                                            IeeeFloatFormat::Binary64
                                        }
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
                            local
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
                        _ => {
                            return Err(fail("selected execution has the wrong comparison family"));
                        }
                    }
                    Ok(())
                };
            if let Some((slab, span)) = module.machine_body(machine_slot) {
                for op_row in slab.ops(span) {
                    use terminal_psi::machines::body_slab::OpTag;
                    if !matches!(
                        op_row.op_tag(),
                        Some(
                            OpTag::IeeeFloatCompare
                                | OpTag::IntegerEqual
                                | OpTag::IntegerLessOrEqual
                                | OpTag::IntegerLessThan
                        )
                    ) {
                        continue;
                    }
                    visit_operation(Cow::Owned(op_row.decode_operation(slab)))?;
                }
            } else {
                for operation in machine.operations() {
                    visit_operation(Cow::Borrowed(operation))?;
                }
            }
        }
        Ok::<_, Vec<Diagnostic>>((local, comparisons))
    };
    let workers = worker_budget::current_workers().max(1);
    let (occurrences, comparisons) = if workers <= 1 || module.machines.len() < 64 {
        scan_machines(0, &module.machines)?
    } else {
        use worker_budget::prelude::*;
        let chunk_size = module.machines.len().div_ceil(workers).max(1);
        let chunks = module
            .machines
            .par_chunks(chunk_size)
            .enumerate()
            .map(|(chunk_index, chunk)| scan_machines(chunk_index * chunk_size, chunk))
            .collect_vec();
        let mut combined = SelectedComparisonOccurrences {
            ieee_float: Vec::new(),
            integer: Vec::new(),
        };
        let mut comparisons = Vec::new();
        for chunk in chunks {
            let (local, sources) = chunk?;
            comparisons.extend(sources);
            combined.ieee_float.extend(local.ieee_float);
            combined.integer.extend(local.integer);
        }
        (combined, comparisons)
    };
    super::comparison_occurrences::validate_comparison_scope(module, execution_machines)
        .and_then(|()| {
            TerminalIeeeFloatComparisonOccurrenceProposal::validate_scanned(
                module,
                plans,
                Some(plan_digests),
                &occurrences.ieee_float,
                execution_machines,
                comparisons,
            )
        })
        .and_then(|()| {
            TerminalIntegerComparisonOccurrenceProposal::validate_in_scope(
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
