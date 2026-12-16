//! Side-table compile-time call planning and source-free lowering over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`.
//!
//! Plans compile-time invocations directly from [`prepared_source::side_table::PreparedSideTable`]
//! (`specs`, `closed_calls`, `provider_bindings`) and lowers any entry
//! specialization directly through `prepared_typed_trees_to_lowered_program::lower_from_side_tables`
//! without touching `TypedTrees`.

use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_source::side_table::{PreparedCallTarget, SpecId};
use prepared_typed_trees_to_lowered_program::{SideTableLoweringInput, lower_from_side_tables};
use terminal_check_tables::program::Elaboration;

use crate::compile_time_invocations::side_table::SideTableContext;

/// One closed compile-time call planned directly from [`prepared_source::side_table::PreparedSideTable`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTablePlannedInvocation {
    pub caller_spec: SpecId,
    pub caller_symbol_id: u32,
    pub local_expression_index: u32,
    pub target: PreparedCallTarget,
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
    lower_from_side_tables(SideTableLoweringInput {
        syntax: context.syntax,
        dense_index: context.dense_index,
        resolved: context.resolved,
        typed: context.typed,
        prepared: context.prepared,
        entry_specialization: Some(entry_specialization),
    })
    .map_err(|refusal| {
        vec![
            Diagnostic::error(format!(
                "compile-time side-table lowering refused ({:?})",
                refusal.reason
            ))
            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })
}
