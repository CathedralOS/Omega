//! Side-table compile-time call planning, source-free lowering, and pure
//! interpreter execution over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`.
//!
//! Plans compile-time invocations directly from [`prepared_source::side_table::PreparedSideTable`]
//! (`specs`, `closed_calls`, `provider_bindings`), lowers any entry specialization
//! through `prepared_typed_trees_to_lowered_program::lower_from_side_tables`,
//! checks it in Stage 06 (`judge_publication`), publishes a sealed Terminal Psi
//! artifact via Stage 07 (`publish_checked_program`), and executes it in
//! `terminal_interpreter` without touching `TypedTrees`.

use artifacts::compile_timings::CompileTimings;
use checked_program_to_psi::publish_checked_program;
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_program_to_checked_program::{ProofWorkPolicy, judge_publication};
use optimization::PsiOptimizationSelections;
use prepared_source::side_table::{PreparedCallTarget, SpecId};
use prepared_typed_trees_to_lowered_program::{
    SideTableLoweringInput, lower_from_side_tables_entry_only, lower_from_side_tables_initializer,
};
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{PreparedCompilation, RootPurpose, TerminalCompilation};
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalRuntimeSupplyRequest, TerminalScalarValue, TerminalStructuralInputs,
    TerminalStructuralValue,
};

use super::execution::pure_terminal_invocation_account;
use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::SideTableContext;

/// One closed compile-time call planned directly from [`prepared_source::side_table::PreparedSideTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTablePlannedInvocation {
    pub caller_spec: SpecId,
    pub caller_symbol_id: u32,
    pub local_expression_index: u32,
    pub target: PreparedCallTarget,
}

/// Source-free lowered Terminal Psi wrapper for Stage 06 checking of side-table invocations.
struct SideTableInvocationCompilation {
    program: TerminalCompilation,
}

impl SideTableInvocationCompilation {
    fn from_elaboration(elaboration: Elaboration) -> Self {
        let prepared = PreparedCompilation {
            root_purpose: RootPurpose::Execution,
            synchronization_providers: Vec::new(),
            closure: Ok(elaboration),
            further: Vec::new(),
            arrivals: Vec::new(),
            forms: Vec::new(),
            witnesses: Vec::new(),
            specializations: arena::IdTable::default(),
            selection_witnesses: Vec::new(),
            mathematics: Default::default(),
        };
        Self {
            program: TerminalCompilation::Prepared(prepared),
        }
    }
}

impl CompilationForPublication for SideTableInvocationCompilation {
    type Source = ();

    fn into_program_and_source(self) -> (TerminalCompilation, Self::Source) {
        (self.program, ())
    }
}

/// Collects all closed call sites across every prepared specialization in
/// `context.prepared` without touching `TypedTrees`.
pub fn plan_calls_from_side_tables(
    context: &SideTableContext<'_>,
) -> Vec<SideTablePlannedInvocation> {
    let mut planned = Vec::with_capacity(context.prepared.closed_calls.len());
    for entry in &context.prepared.closed_calls {
        let caller_symbol_id = context
            .prepared
            .specialization(entry.caller_spec)
            .map_or(0, |spec| spec.declaration_symbol_id);
        planned.push(SideTablePlannedInvocation {
            caller_spec: entry.caller_spec,
            caller_symbol_id,
            local_expression_index: entry.local_expression_index,
            target: entry.target,
        });
    }
    planned
}

/// Lowers one prepared compile-time entry specialization directly to canonical
/// Terminal Psi ([`Elaboration`]) via the zero-copy additive side-table Stage 05
/// lowering pass, with zero `TypedTrees` involvement.
pub fn lower_side_table_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
) -> Result<Elaboration, Vec<Diagnostic>> {
    lower_invocation(context, entry_specialization, None)
}

fn lower_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
    initializer: Option<syntax_trees::item::ItemHandle>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    if !context.prepared.is_ok() {
        return Err(context
            .prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "compile-time side-table preparation refused ({:?})",
                    refusal.kind
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed)
            })
            .collect());
    }
    let input = SideTableLoweringInput {
        syntax: context.syntax,
        dense_index: context.dense_index,
        resolved: context.resolved,
        typed: context.typed,
        prepared: context.prepared,
        entry_specialization: Some(entry_specialization),
    };
    match initializer {
        Some(item) => lower_from_side_tables_initializer(input, item),
        None => lower_from_side_tables_entry_only(input),
    }
    .map_err(|refusal| {
        vec![
            Diagnostic::error(format!(
                "compile-time side-table lowering refused ({:?}: {})",
                refusal.reason, refusal.detail
            ))
            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })
}

/// Executes a pure compile-time entry specialization end-to-end through
/// Stage 05 (`lower_side_table_invocation`) -> Stage 06 (`judge_publication`) ->
/// Stage 07 (`publish_checked_program`) -> `terminal_interpreter` without
/// touching `TypedTrees`.
pub fn execute_side_table_invocation(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
    scalar_arguments: &[TerminalScalarValue],
    structural_inputs: &[BuildTimeValue],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    let elaboration = lower_side_table_invocation(context, entry_specialization)?;
    execute_lowered(elaboration, scalar_arguments, structural_inputs)
}

pub(crate) fn execute_initializer(
    context: &SideTableContext<'_>,
    entry_specialization: SpecId,
    item: syntax_trees::item::ItemHandle,
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    let elaboration = lower_invocation(context, entry_specialization, Some(item))?;
    execute_lowered(elaboration, &[], &[])
}

fn execute_lowered(
    elaboration: Elaboration,
    scalar_arguments: &[TerminalScalarValue],
    structural_inputs: &[BuildTimeValue],
) -> Result<BuildTimeValue, Vec<Diagnostic>> {
    let invocation_err = |reason: String| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    };

    let compilation = SideTableInvocationCompilation::from_elaboration(elaboration);
    let (checked, _advisories) = judge_publication(
        compilation,
        PsiOptimizationSelections::default(),
        ProofWorkPolicy::default(),
    )?;
    let mut timings = CompileTimings::default();
    let produced = publish_checked_program(
        checked.program(),
        terminal_codec::TerminalPublication::default(),
        &mut timings,
    )?;

    let view = produced.view();
    let program =
        TerminalProgram::borrow(view).map_err(|error| invocation_err(error.to_string()))?;
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: None,
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .map_err(|error| invocation_err(format!("side-table invocation supplies: {error:?}")))?;
    let entry = program
        .entry_installed(&supplies)
        .map_err(|error| invocation_err(format!("side-table invocation entry: {error:?}")))?;
    if entry.scalar_parameters.len() != scalar_arguments.len()
        || entry.structural_parameters.len() != structural_inputs.len()
    {
        return Err(invocation_err(
            "side-table invocation argument count does not match entry signature".into(),
        ));
    }

    let mut structural_handles = Vec::with_capacity(entry.structural_parameters.len());
    let mut structural_contents = Vec::with_capacity(entry.structural_parameters.len());
    for (position, (parameter, value)) in entry
        .structural_parameters
        .iter()
        .zip(structural_inputs.iter())
        .enumerate()
    {
        let identity = u64::try_from(position)
            .ok()
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| {
                invocation_err("side-table structural input identity exceeds u64".into())
            })?;
        structural_handles.push(TerminalStructuralValue::minted(
            identity,
            parameter.structural_type,
            Vec::new(),
        ));
        let content = build_time_evaluation::projection::input_contents(
            &program,
            u32::try_from(position).map_err(|_| {
                invocation_err("side-table structural input position exceeds u32".into())
            })?,
            parameter.structural_type,
            value,
        )
        .map_err(invocation_err)?;
        structural_contents.push(content);
    }

    let result_structural_type = entry
        .result
        .structural()
        .map(|result| result.structural_type);
    let sponsor = pure_terminal_invocation_account().map_err(invocation_err)?;
    let mut meter = build_model::work::sponsored_meter(sponsor, None)
        .map_err(|error| invocation_err(format!("side-table invocation meter: {error:?}")))?;
    let account = meter.payment().invocation().cloned();
    let request = TerminalInstantiation {
        account: account.as_ref(),
        installation: Some(&supplies),
        scalar_arguments,
        structural_inputs: TerminalStructuralInputs {
            arguments: &structural_handles,
            contents: &structural_contents,
            ..Default::default()
        },
        ..Default::default()
    };

    const LATE_CODE_LAYOUT_REASON: &str = "late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation";
    let mut instance = program.instantiate(request).map_err(|error| match error {
        terminal_interpreter::TerminalArtifactInterpretError::Execution(
            terminal_interpreter::TerminalInterpretError::UnsupportedCapability(
                terminal_interpreter::TerminalUnsupportedCapability::NativeCodeLayout { .. },
            ),
        ) => invocation_err(LATE_CODE_LAYOUT_REASON.to_owned()),
        other => invocation_err(format!("side-table invocation instantiation: {other:?}")),
    })?;
    let status = instance.invoke(&mut meter).map_err(|error| match error {
        terminal_interpreter::TerminalInstanceError::Execution(
            terminal_interpreter::TerminalInterpretError::UnsupportedCapability(
                terminal_interpreter::TerminalUnsupportedCapability::NativeCodeLayout { .. },
            ),
        ) => invocation_err(LATE_CODE_LAYOUT_REASON.to_owned()),
        other => invocation_err(format!("side-table invocation execution: {other:?}")),
    })?;

    match status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
            Ok(BuildTimeValue::Unit)
        }
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) => {
            build_time_evaluation::projection::scalar_result(instance.program(), value)
                .map_err(invocation_err)
        }
        TerminalExecutionStatus::Complete(
            TerminalExecutionResult::Structural(_)
            | TerminalExecutionResult::ScalarCase(_)
            | TerminalExecutionResult::ScalarArray(_),
        ) => {
            let structural_type = result_structural_type.ok_or_else(|| {
                invocation_err("side-table invocation lost its structured result type".into())
            })?;
            let opaque_pairs: Vec<(&TerminalStructuralValue, &BuildTimeValue)> = structural_handles
                .iter()
                .zip(structural_inputs.iter())
                .collect();
            build_time_evaluation::projection::result_value(
                &instance,
                structural_type,
                &opaque_pairs,
            )
            .map_err(invocation_err)
        }
        other => Err(invocation_err(format!(
            "side-table invocation did not complete normally: {other:?}"
        ))),
    }
}
