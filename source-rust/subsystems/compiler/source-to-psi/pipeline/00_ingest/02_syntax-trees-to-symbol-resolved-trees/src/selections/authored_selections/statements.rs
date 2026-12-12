//! Statement-level authored call selections, normalized static operands,
//! conformance-reference selections, and statement static-argument attachments.

use super::candidates::{
    has_authored_static_declaration, path_span, record_diagnostic,
    requirement_binding_static_argument_candidate, resolved_or_late, static_argument_kind,
};
use super::groups::attach_static_argument;
use super::{CandidateTarget, StaticArgumentStep, reconcile_copy_targets};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionExposure as Exposure, AuthoredDeclarationSelectionKind as Kind,
    AuthoredDeclarationSelectionLateBinding as LateBinding, BuildOperation,
};
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_selections::{
    AuthoredDeclarationSelection, AuthoredDeclarationSelectionOccurrenceId,
    CompilerDerivedSelectionPartition,
};
use crate::tables::body_expressions;
use diagnostics::Diagnostic;
use source_text::SourceSpan;

#[derive(Debug, Clone, Copy)]
enum AuthoredStatementCallSite {
    Statement {
        statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
        offset: usize,
    },
    TransitionTarget {
        statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
        offset: usize,
        continuation: bool,
    },
}

#[derive(Debug, Clone, Copy)]
struct AuthoredStatementCallCandidate {
    site: AuthoredStatementCallSite,
    source_span: SourceSpan,
    compiler_partition: Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    target: CandidateTarget,
}

fn collect_authored_statement_call_candidates(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    partition: Option<CompilerDerivedSelectionPartition>,
    candidates: &mut Vec<AuthoredStatementCallCandidate>,
) {
    if statements.is_empty() {
        return;
    }
    use crate::source_resolved::statement::Statement;
    for (offset, statement) in program
        .construction_statements(statements)
        .iter()
        .enumerate()
    {
        match statement {
            Statement::Call(call)
                if call.operational_acknowledgement.origin
                    == language_core::CallOperationalAcknowledgementOrigin::Source
                    && !program
                        .symbols
                        .builtin_function_for_symbol(call.target_symbol)
                        .is_some_and(symbols::BuiltinFunction::is_source_special_form)
                    && call.authored_call_selection.is_none()
                    && nonempty(call.target.source_span()) =>
            {
                candidates.push(AuthoredStatementCallCandidate {
                    site: AuthoredStatementCallSite::Statement { statements, offset },
                    source_span: call.target.source_span(),
                    compiler_partition: partition,
                    target: resolved_or_late(call.target_symbol, LateBinding::CheckedCall),
                });
            }
            Statement::Transition(transition) => {
                collect_authored_transition_call_candidate(
                    program,
                    statements,
                    offset,
                    false,
                    &transition.target,
                    partition,
                    candidates,
                );
                if let Some(continuation) = &transition.continuation {
                    collect_authored_transition_call_candidate(
                        program,
                        statements,
                        offset,
                        true,
                        continuation,
                        partition,
                        candidates,
                    );
                }
            }
            Statement::Assembly(handle) => {
                let declarations = &program.tables.declarations;
                let graph = declarations.assembly_graphs.get(*handle);
                for block in declarations.assembly_blocks.span_or_empty(graph.blocks) {
                    collect_authored_statement_call_candidates(
                        program,
                        block.instructions,
                        partition,
                        candidates,
                    );
                }
            }
            _ => {}
        }
        for block in program.statement_block_spans(statement) {
            collect_authored_statement_call_candidates(program, block, partition, candidates);
        }
    }
}

pub(super) fn finalize_authored_statement_call_selections(
    program: &mut SymbolResolvedTrees,
    first_machine: usize,
    seeded_completed_machines: Option<&crate::resolver::SelectedMachines>,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    let mut candidates = Vec::new();
    for (ordinal, machine) in program.machines.iter().enumerate() {
        if ordinal < first_machine
            && seeded_completed_machines
                .is_some_and(|completed| !completed.contains(machine.symbol))
        {
            continue;
        }
        for state_handle in program.machine_state_handles(machine.states) {
            let state = program.machine_state(*state_handle);
            collect_authored_statement_call_candidates(
                program,
                state.construction_statement_span(),
                machine.compiler_selection_partition,
                &mut candidates,
            );
        }
    }

    for candidate in candidates {
        let occurrence = if let Some(selection) = existing_occurrence(
            program,
            candidate.source_span,
            Kind::Call,
            Some(Exposure::PrivateImplementation),
            candidate.compiler_partition,
            candidate.target,
        )? {
            selection.occurrence_id()
        } else {
            match candidate.target {
                CandidateTarget::Resolved(symbol) => program
                    .record_resolved_authored_declaration_selection_in_partition(
                        candidate.source_span,
                        Exposure::PrivateImplementation,
                        Kind::Call,
                        candidate.compiler_partition,
                        symbol,
                    ),
                CandidateTarget::LateBound(binding) => program
                    .record_late_bound_authored_declaration_selection_in_partition(
                        candidate.source_span,
                        Exposure::PrivateImplementation,
                        Kind::Call,
                        candidate.compiler_partition,
                        binding,
                    ),
            }
            .map_err(record_diagnostic)?
        };
        attach_statement_call_occurrence(program, candidate.site, occurrence)?;
    }
    Ok(())
}

pub(super) fn existing_occurrence(
    program: &SymbolResolvedTrees,
    source_span: SourceSpan,
    kind: Kind,
    exposure: Option<Exposure>,
    compiler_partition: Option<CompilerDerivedSelectionPartition>,
    target: CandidateTarget,
) -> Result<Option<AuthoredDeclarationSelection>, Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;

    let mut retained = None;
    for selection in program
        .authored_declaration_selections()
        .at_source_span(source_span)
    {
        if selection.kind() != kind
            || selection.compiler_partition() != compiler_partition
            || exposure.is_some_and(|exposure| selection.exposure() != exposure)
        {
            continue;
        }
        let existing_target = match selection.target() {
            Target::Resolved(existing) => CandidateTarget::Resolved(existing.selected_symbol()),
            Target::LateBound(binding) => CandidateTarget::LateBound(binding),
            Target::Intrinsic(intrinsic) => {
                return Err(Diagnostic::error(format!(
                    "internal compiler error: {kind:?} reclassification conflicted with intrinsic selection at {source_span:?}: existing {:?} {intrinsic:?}, candidate {target:?}, exposure {exposure:?}, partition {compiler_partition:?}", selection.occurrence_id(),
                ))
                .with_source_span(source_span)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            }
        };
        reconcile_copy_targets(program, source_span, kind, existing_target, target)?;
        if kind == Kind::Call
            && let CandidateTarget::Resolved(previous) = existing_target
            && let CandidateTarget::Resolved(current) = target
            && previous != current
            && is_machine_call_target(program, current)
            && !program.symbols.symbol_source_is_selected(previous)
            && program.symbols.symbol_source_is_selected(current)
        {
            // This call was resolved again against the active declaration
            // cohort. Keep the earlier occurrence for the retained body and
            // let the new body claim an occurrence for its exact symbol.
            continue;
        }
        if retained.is_some() {
            return Err(Diagnostic::error(format!(
                "internal compiler error: duplicate {kind:?} selections at {source_span:?}: earlier {retained:?}, repeated {:?} {:?}, candidate {target:?}, exposure {exposure:?}, partition {compiler_partition:?}", selection.occurrence_id(), selection.target(),
            ))
            .with_source_span(source_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
        retained = Some(*selection);
    }
    Ok(retained)
}

fn is_machine_call_target(program: &SymbolResolvedTrees, symbol: symbols::SymbolHandle) -> bool {
    use symbols::SymbolKind;

    let declaration = program.symbols.get(symbol);
    match declaration.kind {
        SymbolKind::Machine => true,
        SymbolKind::State => program.symbols.get(declaration.parent).kind == SymbolKind::Machine,
        _ => false,
    }
}

fn collect_authored_transition_call_candidate(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    offset: usize,
    continuation: bool,
    target: &crate::source_resolved::statement::TransitionTarget,
    compiler_partition: Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    candidates: &mut Vec<AuthoredStatementCallCandidate>,
) {
    let crate::source_resolved::statement::TransitionTarget::Named(target) = target else {
        return;
    };
    if target.authored_call_selection.is_none() && nonempty(target.source_span) {
        candidates.push(AuthoredStatementCallCandidate {
            site: AuthoredStatementCallSite::TransitionTarget {
                statements,
                offset,
                continuation,
            },
            source_span: target.source_span,
            compiler_partition,
            target: resolved_or_late(
                program
                    .machine(target.symbol)
                    .and_then(|machine| program.machine_state_handles(machine.states).first())
                    .map(|state| program.machine_state(*state).symbol)
                    .unwrap_or(target.symbol),
                LateBinding::CheckedCall,
            ),
        });
    }
}

fn attach_statement_call_occurrence(
    program: &mut SymbolResolvedTrees,
    site: AuthoredStatementCallSite,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::statement::{Statement, TransitionTarget};

    let (statements, offset) = match site {
        AuthoredStatementCallSite::Statement { statements, offset }
        | AuthoredStatementCallSite::TransitionTarget {
            statements, offset, ..
        } => (statements, offset),
    };
    let Some(statement) = program
        .tables
        .declarations
        .state_statements
        .span_mut_or_empty(statements)
        .get_mut(offset)
    else {
        return Err(Diagnostic::error(
            "internal compiler error: call-selection site no longer points to a statement",
        )
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
    };
    match (site, statement) {
        (AuthoredStatementCallSite::Statement { .. }, Statement::Call(call)) => {
            call.authored_call_selection = Some(occurrence);
        }
        (
            AuthoredStatementCallSite::TransitionTarget { continuation, .. },
            Statement::Transition(transition),
        ) => {
            let target = if continuation {
                transition.continuation.as_mut()
            } else {
                Some(&mut transition.target)
            };
            let Some(TransitionTarget::Named(target)) = target else {
                return Err(Diagnostic::error(
                    "internal compiler error: call-selection site no longer points to a named transition",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            };
            target.authored_call_selection = Some(occurrence);
        }
        _ => {
            return Err(Diagnostic::error(
                "internal compiler error: call-selection site changed kind during symbol resolution",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
    }
    Ok(())
}

fn nonempty(source_span: SourceSpan) -> bool {
    source_span.span.start < source_span.span.end
}

/*
    Complete the original operand occurrences after normalized map selection.
    Attachments retain copy identity; a span-only lookup cannot issue custody.
*/
pub(in crate::selections) fn finalize_normalized_static_operands(
    program: &mut SymbolResolvedTrees,
    occurrences: &[AuthoredDeclarationSelectionOccurrenceId],
    exposure: Option<crate::declaration_selection::AuthoredDeclarationSelectionExposure>,
    partition: Option<CompilerDerivedSelectionPartition>,
    operands: &[super::super::static_arguments::ResolvedStaticOperand],
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    for operand in operands {
        let mut candidates = occurrences
            .iter()
            .filter_map(|occurrence| program.authored_declaration_selections().get(*occurrence))
            .filter(|row| {
                row.source_span() == operand.source
                    && row.kind() == Kind::StaticArgument
                    && row.exposure() == exposure.unwrap_or(crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation)
                    && (exposure.is_none() || row.compiler_partition() == partition)
            });
        let original = candidates.next().copied().ok_or_else(|| {
            Diagnostic::error("normalized member has no attached static selection occurrence")
                .with_source_span(operand.source)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
        if candidates.next().is_some() {
            return Err(Diagnostic::error(
                "normalized member has ambiguous attached static selection occurrences",
            )
            .with_source_span(operand.source)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
        match original.target() {
            Target::LateBound(LateBinding::CheckedStaticArgument) => program
                .finalize_authored_declaration_selection(
                    original.occurrence_id(),
                    LateBinding::CheckedStaticArgument,
                    operand.entry,
                )
                .map_err(|reason| {
                    Diagnostic::error(format!(
                        "internal compiler error: failed to finalize static selection: {reason:?}"
                    ))
                    .with_source_span(operand.source)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?,
            Target::Resolved(target) if target.selected_symbol() == operand.entry => {}
            _ => {
                return Err(Diagnostic::error(
                    "normalized member conflicts with its original static selection",
                )
                .with_source_span(operand.source)
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            }
        }
    }
    Ok(())
}

/*
    Retain explicit realization-machine references only after closed
    conformance normalization has resolved each target to one exact machine.
    The referenced member remains private implementation even when the complete
    conformance itself is public.
*/
pub(crate) fn finalize_conformance_reference_selections(
    program: &mut SymbolResolvedTrees,
    first_conformance: usize,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;

    if program.conformances.len() <= first_conformance {
        return Ok(());
    }
    let selections = program
        .conformances
        .iter()
        .skip(first_conformance)
        .flat_map(|conformance| {
            conformance.rows.iter().filter_map(|row| {
                row.authored_realization_source_span
                    .map(|source_span| (source_span, row.realization_machine))
            })
        })
        .collect::<Vec<_>>();
    for (source_span, realization_machine) in selections {
        if !realization_machine.is_valid() {
            return Err(Diagnostic::error(
                "explicit conformance realization remained unresolved after normalization",
            )
            .with_source_span(source_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
        let candidate = UnattachedCandidate {
            source_span,
            exposure: Exposure::PrivateImplementation,
            kind: Kind::StaticPathSegment,
            target: CandidateTarget::Resolved(realization_machine),
        };
        record_unattached_candidate(program, candidate)?;
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
pub(super) struct UnattachedCandidate {
    source_span: SourceSpan,
    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    kind: Kind,
    target: CandidateTarget,
}

pub(super) fn record_unattached_candidate(
    program: &mut SymbolResolvedTrees,
    candidate: UnattachedCandidate,
) -> Result<(), Diagnostic> {
    if selection_already_recorded(program, candidate) {
        return Ok(());
    }
    match candidate.target {
        CandidateTarget::Resolved(symbol) => program
            .record_resolved_authored_declaration_selection(
                candidate.source_span,
                candidate.exposure,
                candidate.kind,
                symbol,
            ),
        CandidateTarget::LateBound(binding) => program
            .record_late_bound_authored_declaration_selection(
                candidate.source_span,
                candidate.exposure,
                candidate.kind,
                binding,
            ),
    }
    .map(|_| ())
    .map_err(record_diagnostic)
}

pub(super) fn selection_already_recorded(
    program: &SymbolResolvedTrees,
    candidate: UnattachedCandidate,
) -> bool {
    use crate::source_resolved::AuthoredDeclarationSelectionTarget;

    program
        .authored_declaration_selections()
        .at_source_span(candidate.source_span)
        .any(|row| {
            row.exposure() == candidate.exposure
                && row.kind() == candidate.kind
                && row.compiler_partition().is_none()
                && match (row.target(), candidate.target) {
                    (
                        AuthoredDeclarationSelectionTarget::Resolved(existing),
                        CandidateTarget::Resolved(candidate),
                    ) => existing.selected_symbol() == candidate,
                    (
                        AuthoredDeclarationSelectionTarget::LateBound(existing),
                        CandidateTarget::LateBound(candidate),
                    ) => existing == candidate,
                    _ => false,
                }
        })
}

pub(super) fn conformance_bound_candidates(
    program: &SymbolResolvedTrees,
    first_roots: crate::lowering::lowerer::RootWatermarks,
) -> Vec<UnattachedCandidate> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;

    let mut candidates = Vec::new();
    for machine in program.machines.iter().skip(first_roots.machines) {
        collect_conformance_bound_candidates(
            &machine.conformance_bounds,
            machine.interface_exposure,
            &mut candidates,
        );
    }
    for trait_definition in program.traits.iter().skip(first_roots.traits) {
        collect_conformance_bound_candidates(
            &trait_definition.conformance_bounds,
            if trait_definition.is_public {
                Exposure::PublicInterface
            } else {
                Exposure::PrivateImplementation
            },
            &mut candidates,
        );
    }
    for data_definition in program
        .data_definitions
        .iter()
        .skip(first_roots.data_definitions)
    {
        let Some(selection) = data_definition
            .quotient
            .as_ref()
            .and_then(|quotient| quotient.equivalence.as_ref())
        else {
            continue;
        };
        if selection.conformance_name.is_source_backed() {
            candidates.push(UnattachedCandidate {
                source_span: selection.conformance_name.source_span(),
                exposure: Exposure::PrivateImplementation,
                kind: Kind::Conformance,
                target: resolved_or_late(
                    selection.conformance_symbol,
                    LateBinding::CheckedConformance,
                ),
            });
        }
    }
    candidates
}

fn collect_conformance_bound_candidates(
    bounds: &[crate::source_resolved::machine::GenericConformanceBound],
    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    candidates: &mut Vec<UnattachedCandidate>,
) {
    for bound in bounds {
        if bound.trait_name.is_source_backed() {
            candidates.push(UnattachedCandidate {
                source_span: bound.trait_name.source_span(),
                exposure,
                kind: Kind::TypeReference,
                target: resolved_or_late(bound.trait_symbol, LateBinding::CheckedStaticPathSegment),
            });
        }
    }
}

pub(super) fn finalize_statement_static_argument_selections(
    program: &mut SymbolResolvedTrees,
    first_machine: usize,
    seeded_completed_machines: Option<&crate::resolver::SelectedMachines>,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    use crate::source_resolved::statement::Statement;
    let mut sites = Vec::new();
    let mut path_scratch = Vec::new();
    for (ordinal, machine) in program.machines.iter().enumerate() {
        if ordinal < first_machine
            && seeded_completed_machines
                .is_some_and(|completed| !completed.contains(machine.symbol))
        {
            continue;
        }
        for state in program.machine_state_handles(machine.states) {
            let statements = program.machine_state(*state).construction_statement_span();
            collect_statement_static_sites(
                program,
                statements,
                machine.compiler_selection_partition,
                &mut path_scratch,
                &mut sites,
            );
        }
    }
    for (statements, offset, partition, candidates) in sites {
        let mut occurrences = Vec::with_capacity(candidates.len());
        let mut attachments = Vec::with_capacity(candidates.len());
        for (candidate, path) in candidates {
            let existing = {
                let mut iter = program
                    .authored_declaration_selections()
                    .at_source_span(candidate.source_span)
                    .filter(|selection| {
                        selection.exposure() == Exposure::PrivateImplementation
                            && selection.kind() == candidate.kind
                            && selection.compiler_partition() == partition
                    })
                    .copied();
                (iter.next(), iter.next())
            };
            let occurrence = match existing {
                (Some(retained), None) => {
                    let target = match retained.target() {
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(target) => CandidateTarget::Resolved(target.selected_symbol()),
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::LateBound(binding) => CandidateTarget::LateBound(binding),
                        _ => {
                            return Err(Diagnostic::error(
                                "statement static input cannot reuse an intrinsic source selection",
                            )
                            .with_source_span(candidate.source_span)
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                            ));
                        }
                    };
                    reconcile_copy_targets(
                        program,
                        candidate.source_span,
                        candidate.kind,
                        target,
                        candidate.target,
                    )?;
                    retained.occurrence_id()
                }
                (None, _) => match candidate.target {
                    CandidateTarget::Resolved(symbol) => program
                        .record_resolved_authored_declaration_selection_in_partition(
                            candidate.source_span,
                            Exposure::PrivateImplementation,
                            candidate.kind,
                            partition,
                            symbol,
                        ),
                    CandidateTarget::LateBound(binding) => program
                        .record_late_bound_authored_declaration_selection_in_partition(
                            candidate.source_span,
                            Exposure::PrivateImplementation,
                            candidate.kind,
                            partition,
                            binding,
                        ),
                }
                .map_err(record_diagnostic)?,
                (Some(_), Some(_)) => {
                    return Err(Diagnostic::error(
                        "original statement static input has ambiguous source custody",
                    )
                    .with_source_span(candidate.source_span)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
                }
            };
            if let [StaticArgumentStep::Argument(position)] = path.as_slice() {
                program
                    .retain_top_level_static_argument_position(occurrence, *position)
                    .map_err(|error| {
                        Diagnostic::error(format!("internal compiler error: static input position changed during resolution: {error:?}"))
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                            )
                    })?;
            }
            attachments.push((path, occurrence));
            if !occurrences.contains(&occurrence) {
                occurrences.push(occurrence);
            }
        }
        let mut arguments = {
            let Some(Statement::Call(call)) = program
                .tables
                .declarations
                .state_statements
                .span_mut_or_empty(statements)
                .get_mut(offset)
            else {
                return Err(Diagnostic::error(
                    "static input attachments lost their statement call",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            };
            std::mem::take(&mut call.machine_arguments)
        };
        for (path, occurrence) in attachments {
            let Some((StaticArgumentStep::Argument(position), tail)) = path.split_first() else {
                return Err(
                    Diagnostic::error("statement input has no exact argument address")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                );
            };
            let argument = arguments.get_mut(*position).ok_or_else(|| {
                Diagnostic::error("statement input lost its exact argument")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })?;
            attach_static_argument(
                &mut program.tables.bodies.expressions,
                argument,
                tail,
                occurrence,
            )?;
        }
        let Some(Statement::Call(call)) = program
            .tables
            .declarations
            .state_statements
            .span_mut_or_empty(statements)
            .get_mut(offset)
        else {
            return Err(Diagnostic::error(
                "original static-input site no longer identifies a statement call",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        };
        call.machine_arguments = arguments;
        call.authored_static_argument_selections = occurrences.into_boxed_slice();
    }
    Ok(())
}

type StatementStaticSite = (
    arena::HandleSpan<crate::source_resolved::statement::Statement>,
    usize,
    Option<CompilerDerivedSelectionPartition>,
    Vec<(UnattachedCandidate, Vec<StaticArgumentStep>)>,
);
fn collect_statement_static_sites(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    partition: Option<CompilerDerivedSelectionPartition>,
    path_scratch: &mut Vec<StaticArgumentStep>,
    sites: &mut Vec<StatementStaticSite>,
) {
    if statements.is_empty() {
        return;
    }
    use crate::source_resolved::statement::Statement;
    for (offset, statement) in program
        .construction_statements(statements)
        .iter()
        .enumerate()
    {
        match statement {
            Statement::Call(call) => {
                if call.machine_arguments.is_empty()
                    && call.authored_static_argument_selections.is_empty()
                {
                    // Common case: ordinary calls carry no static arguments, so
                    // avoid recording a no-op site that would clone statement
                    // pages on mutation.
                } else {
                    let mut candidates = Vec::new();
                    path_scratch.clear();
                    collect_statement_static_argument_candidates(
                        program,
                        &call.machine_arguments,
                        path_scratch,
                        call.target.source_span(),
                        BuildOperation::from_call_target(call.target.as_str())
                            .is_some_and(BuildOperation::selects_product_declarations)
                            && !call.target_symbol.is_valid(),
                        &mut candidates,
                    );
                    if !candidates.is_empty()
                        || !call.authored_static_argument_selections.is_empty()
                    {
                        sites.push((statements, offset, partition, candidates));
                    }
                }
            }
            Statement::Assembly(handle) => {
                let declarations = &program.tables.declarations;
                for block in declarations
                    .assembly_blocks
                    .span_or_empty(declarations.assembly_graphs.get(*handle).blocks)
                {
                    collect_statement_static_sites(
                        program,
                        block.instructions,
                        partition,
                        path_scratch,
                        sites,
                    );
                }
            }
            _ => {}
        }
        for block in program.statement_block_spans(statement) {
            collect_statement_static_sites(program, block, partition, path_scratch, sites);
        }
    }
}

fn collect_statement_static_argument_candidates(
    program: &SymbolResolvedTrees,
    arguments: &[crate::source_resolved::expression::StaticMachineArgument],
    path: &mut Vec<StaticArgumentStep>,
    fallback_span: SourceSpan,
    defer: bool,
    candidates: &mut Vec<(UnattachedCandidate, Vec<StaticArgumentStep>)>,
) {
    for (position, argument) in arguments.iter().enumerate() {
        path.push(StaticArgumentStep::Argument(position));
        if has_authored_static_declaration(program, argument) {
            candidates.push((
                UnattachedCandidate {
                    source_span: path_span(&argument.path, fallback_span),
                    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                    kind: static_argument_kind(program, argument.symbol),
                    target: if defer {
                        CandidateTarget::LateBound(LateBinding::CheckedStaticArgument)
                    } else {
                        resolved_or_late(argument.symbol, LateBinding::CheckedStaticArgument)
                    },
                },
                path.clone(),
            ));
        } else if let Some((source_span, symbol)) =
            requirement_binding_static_argument_candidate(program, argument)
        {
            candidates.push((
                UnattachedCandidate {
                    source_span,
                    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                    kind: Kind::StaticArgument,
                    target: if defer {
                        CandidateTarget::LateBound(LateBinding::CheckedStaticArgument)
                    } else {
                        resolved_or_late(symbol, LateBinding::CheckedStaticArgument)
                    },
                },
                path.clone(),
            ));
        }
        if let Some(application) = &argument.application {
            collect_statement_static_argument_candidates(
                program,
                &application.arguments,
                path,
                fallback_span,
                defer,
                candidates,
            );
            if application.member.is_valid()
                && let Some(member) = body_expressions(program).static_member(application.member)
            {
                path.push(StaticArgumentStep::Member);
                let member_depth = path.len();
                let start = candidates.len();
                collect_statement_static_argument_candidates(
                    program,
                    std::slice::from_ref(member),
                    path,
                    fallback_span,
                    defer,
                    candidates,
                );
                for (_, address) in &mut candidates[start..] {
                    address.remove(member_depth);
                }
                path.pop();
            }
        }
        path.pop();
    }
}

/*
    Every expression handle inside a signature-contract clause (requires,
    ensures, and membership facts), including nested operands. A call token
    inside one of these clauses may name an uninterpreted proof application
    rather than a package declaration, so declaration-selection recording
    cannot assume a callee symbol exists for it.
*/
