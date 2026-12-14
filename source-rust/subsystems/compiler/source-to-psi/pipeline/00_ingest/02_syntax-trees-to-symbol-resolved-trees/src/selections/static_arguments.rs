/*
    Named member operands select normalized implementation rows, independently
    of the private spelling used to store an inline realization machine.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::{
    ExpressionNode, ExpressionTable, ProjectedRequirement, StaticMachineArgument,
};
use crate::source_resolved::statement::Statement;
use crate::source_resolved::types::TypeReference;
use crate::source_symbols::{JoinedPath, SymbolLookup, SymbolTable};
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};

#[derive(Clone, Copy)]
struct Member {
    machine: SymbolHandle,
    entry: SymbolHandle,
    projection: Option<ProjectedRequirement>,
    complete: bool,
}

#[derive(Clone, Copy)]
enum MemberSlot {
    Unique(Member),
    Ambiguous,
}

struct MemberRow {
    owner: (u32, u32),
    name: Box<str>,
    slot: MemberSlot,
}

struct Members {
    rows: Vec<MemberRow>,
}

impl Members {
    fn collect(program: &SymbolResolvedTrees) -> Self {
        let total_rows: usize = program
            .conformances
            .iter()
            .map(|implementation| implementation.rows.len())
            .sum();
        if total_rows == 0 {
            return Self { rows: Vec::new() };
        }
        let mut rows = Vec::with_capacity(total_rows);
        for implementation in program.conformances.iter() {
            let owner = (
                implementation.symbol.arena_index(),
                implementation.symbol.generation(),
            );
            for row in &implementation.rows {
                let complete = row.declaring_trait.is_valid()
                    && row.requirement.is_valid()
                    && row.realization_state.is_valid()
                    && program
                        .machine(row.realization_machine)
                        .is_some_and(|machine| {
                            program
                                .machine_state_handles(machine.states)
                                .iter()
                                .any(|state| {
                                    program.machine_state(*state).symbol == row.realization_state
                                })
                        });
                rows.push(MemberRow {
                    owner,
                    name: row.requirement_name.as_str().into(),
                    slot: MemberSlot::Unique(Member {
                        machine: row.realization_machine,
                        entry: row.realization_state,
                        // Applied implementation operands retain their own substitutions.
                        projection: (!row.source.owns_realization()
                            && implementation.type_parameters.is_empty()
                            && implementation.lifetime_parameters.is_empty())
                        .then_some(ProjectedRequirement {
                            conformance: implementation.symbol,
                            requirement: row.requirement,
                        }),
                        complete,
                    }),
                });
            }
        }
        Self::from_rows(rows)
    }

    fn from_rows(mut rows: Vec<MemberRow>) -> Self {
        if rows.len() > 1
            && !rows.windows(2).all(|pair| {
                (pair[0].owner, pair[0].name.as_ref()) < (pair[1].owner, pair[1].name.as_ref())
            })
        {
            rows.sort_unstable_by(|left, right| {
                left.owner
                    .cmp(&right.owner)
                    .then_with(|| left.name.cmp(&right.name))
            });
            let mut write = 1usize;
            for read in 1..rows.len() {
                if rows[write - 1].owner == rows[read].owner
                    && rows[write - 1].name == rows[read].name
                {
                    rows[write - 1].slot = MemberSlot::Ambiguous;
                } else {
                    if write != read {
                        rows.swap(write, read);
                    }
                    write += 1;
                }
            }
            rows.truncate(write);
        }
        Self { rows }
    }

    fn in_owner(
        &self,
        owner: SymbolHandle,
        name: &str,
        at: SourceSpan,
    ) -> Result<Member, Diagnostic> {
        let owner_key = (owner.arena_index(), owner.generation());
        match self.rows.binary_search_by(|row| {
            row.owner
                .cmp(&owner_key)
                .then_with(|| row.name.as_ref().cmp(name))
        }) {
            Ok(index) => match self.rows[index].slot {
                MemberSlot::Unique(member) if member.complete => Ok(member),
                MemberSlot::Unique(_) => Err(error(
                    at,
                    "named implementation member lost its exact normalized realization",
                )),
                MemberSlot::Ambiguous => Err(error(
                    at,
                    "named implementation member is ambiguous between requirement overloads",
                )),
            },
            Err(_) => Err(error(
                at,
                "named implementation has no such requirement member",
            )),
        }
    }

    fn path(
        &self,
        symbols: &SymbolTable,
        owner: &str,
        name: &str,
        at: SourceSpan,
    ) -> Result<Option<Member>, Diagnostic> {
        match symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            owner,
            &[SymbolKind::Conformance],
            at,
            |_| true,
        ) {
            SymbolLookup::Unique(owner) => self.in_owner(owner, name, at).map(Some),
            SymbolLookup::Ambiguous { .. } => {
                Err(error(at, "named implementation owner is ambiguous"))
            }
            SymbolLookup::NotFound => Ok(None),
        }
    }
}

pub(super) struct ResolvedStaticOperand {
    pub(super) source: SourceSpan,
    pub(super) entry: SymbolHandle,
}

fn argument_may_need_member_lookup(
    argument: &StaticMachineArgument,
    table: &ExpressionTable,
    active: &mut Vec<arena::Handle<StaticMachineArgument>>,
) -> bool {
    if argument.type_reference.is_valid()
        || argument.const_literal.is_some()
        || argument.evidence_projection.is_some()
    {
        return false;
    }
    if !argument.symbol.is_valid() && !argument.path.is_empty() {
        return true;
    }
    let Some(application) = &argument.application else {
        return false;
    };
    for nested in &application.arguments {
        if argument_may_need_member_lookup(nested, table, active) {
            return true;
        }
    }
    if application.member.is_valid()
        && !active.contains(&application.member)
        && let Some(member) = table.static_member(application.member)
    {
        active.push(application.member);
        let needed = argument_may_need_member_lookup(member, table, active);
        active.pop();
        if needed {
            return true;
        }
    }
    false
}

/*
    Rejoin all declaration-owned static operand graphs after row normalization.
    The receiving telescope continues to check operand categories and contracts.
*/
pub(super) fn bind(
    program: &mut SymbolResolvedTrees,
    first_storage: crate::lowering::lowerer::StorageWatermarks,
    first_roots: crate::lowering::lowerer::RootWatermarks,
) -> Result<(), Diagnostic> {
    let mut expressions = Vec::new();
    let mut name_static_applications = Vec::new();
    for (handle, node) in program
        .tables
        .bodies
        .expressions
        .iter_expressions_from(first_storage.expressions)
    {
        match node {
            ExpressionNode::Call(call) if !call.machine_arguments.is_empty() => {
                expressions.push(handle);
            }
            ExpressionNode::Name(path) if path.static_application.is_valid() => {
                name_static_applications.push((handle, path.static_application));
            }
            _ => {}
        }
    }
    let statements = program
        .tables
        .declarations
        .state_statements
        .iter_from(first_storage.state_statements)
        .filter_map(|(handle, statement)| {
            matches!(statement, Statement::Call(call) if !call.machine_arguments.is_empty())
                .then_some(handle)
        })
        .collect::<Vec<_>>();
    let has_new_data_cleanups = program
        .roots
        .data_definitions
        .iter()
        .skip(first_roots.data_definitions)
        .any(|data| data.cleanup_selection.is_some());
    let has_new_domain_selections = program
        .roots
        .domain_definitions
        .iter()
        .skip(first_roots.domain_definitions)
        .any(|domain| domain.cleanup_selection.is_some() || domain.access_policy.is_some());
    let first_child_type = if program.conformances.len() > first_roots.conformances {
        0
    } else {
        first_storage.child_type_references
    };
    let references = program
        .tables
        .declarations
        .child_type_references
        .iter_from(first_child_type)
        .filter_map(|(handle, reference)| match reference {
            TypeReference::Named { symbol, name, .. }
                if !symbol.is_valid() && name.as_str().contains("::") =>
            {
                Some((handle, name.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if expressions.is_empty()
        && name_static_applications.is_empty()
        && statements.is_empty()
        && !has_new_data_cleanups
        && !has_new_domain_selections
        && references.is_empty()
    {
        return Ok(());
    }
    let mut active = Vec::new();
    let needs_member_index = !references.is_empty()
        || (!program.conformances.is_empty() && {
            let table = &program.tables.bodies.expressions;
            name_static_applications.iter().any(|(_, static_app)| {
                table.static_member(*static_app).is_some_and(|argument| {
                    active.clear();
                    argument_may_need_member_lookup(argument, table, &mut active)
                })
            }) || expressions.iter().any(|&expression| {
                matches!(table.expression(expression), ExpressionNode::Call(call)
                if call.machine_arguments.iter().any(|argument| {
                    active.clear();
                    argument_may_need_member_lookup(argument, table, &mut active)
                }))
            }) || statements.iter().any(|&statement| {
                matches!(
                    program.tables.declarations.state_statements.get(statement),
                    Statement::Call(call)
                        if call.machine_arguments.iter().any(|argument| {
                            active.clear();
                            argument_may_need_member_lookup(argument, table, &mut active)
                        })
                )
            }) || (has_new_data_cleanups
                && program
                    .roots
                    .data_definitions
                    .iter()
                    .skip(first_roots.data_definitions)
                    .any(|data| {
                        data.cleanup_selection.as_ref().is_some_and(|argument| {
                            active.clear();
                            argument_may_need_member_lookup(argument, table, &mut active)
                        })
                    }))
                || (has_new_domain_selections
                    && program
                        .roots
                        .domain_definitions
                        .iter()
                        .skip(first_roots.domain_definitions)
                        .any(|domain| {
                            domain
                                .cleanup_selection
                                .iter()
                                .chain(domain.access_policy.iter())
                                .any(|argument| {
                                    active.clear();
                                    argument_may_need_member_lookup(argument, table, &mut active)
                                })
                        }))
        });
    let members = if needs_member_index {
        Members::collect(program)
    } else {
        Members { rows: Vec::new() }
    };
    let mut resolved = Vec::new();
    let mut occurrences = Vec::new();
    let mut requirement_path_scratch = Vec::new();
    for (expression, static_application) in name_static_applications {
        let Some(mut argument) = program
            .tables
            .bodies
            .expressions
            .static_member_mut(static_application)
            .map(std::mem::take)
        else {
            continue;
        };
        resolved.clear();
        active.clear();
        let result = bind_argument(
            &mut argument,
            None,
            &members,
            &program.symbols,
            &mut program.tables.bodies.expressions,
            &mut resolved,
            &mut active,
        );
        if let Some(slot) = program
            .tables
            .bodies
            .expressions
            .static_member_mut(static_application)
        {
            *slot = argument;
        }
        result?;
        if !resolved.is_empty() {
            let table = &program.tables.bodies.expressions;
            occurrences.clear();
            occurrences.extend(table.authored_selection_occurrences(expression));
            let exposure = table.authored_expression_exposure(expression);
            let partition = table.compiler_selection_partition(expression);
            super::authored_selections::finalize_normalized_static_operands(
                program,
                &occurrences,
                exposure,
                partition,
                &resolved,
            )?;
        }
    }
    for expression in expressions {
        let ExpressionNode::Call(call) =
            program.tables.bodies.expressions.expression_mut(expression)
        else {
            continue;
        };
        let mut arguments = std::mem::take(&mut call.machine_arguments);
        resolved.clear();
        let result = bind_arguments(
            &mut arguments,
            &members,
            &program.symbols,
            &mut program.tables.bodies.expressions,
            &mut resolved,
            &mut active,
        );
        if result.is_ok() {
            prepare_requirement_selections(program, &mut arguments, &mut requirement_path_scratch)?;
        }
        if let ExpressionNode::Call(call) =
            program.tables.bodies.expressions.expression_mut(expression)
        {
            call.machine_arguments = arguments;
        }
        result?;
        if !resolved.is_empty() {
            let table = &program.tables.bodies.expressions;
            occurrences.clear();
            occurrences.extend(table.authored_selection_occurrences(expression));
            let exposure = table.authored_expression_exposure(expression);
            let partition = table.compiler_selection_partition(expression);
            super::authored_selections::finalize_normalized_static_operands(
                program,
                &occurrences,
                exposure,
                partition,
                &resolved,
            )?;
        }
    }
    for statement in statements {
        let Statement::Call(call) = program
            .tables
            .declarations
            .state_statements
            .get_mut(statement)
        else {
            continue;
        };
        let mut arguments = std::mem::take(&mut call.machine_arguments);
        resolved.clear();
        let result = bind_arguments(
            &mut arguments,
            &members,
            &program.symbols,
            &mut program.tables.bodies.expressions,
            &mut resolved,
            &mut active,
        );
        if result.is_ok() {
            prepare_requirement_selections(program, &mut arguments, &mut requirement_path_scratch)?;
        }
        occurrences.clear();
        if let Statement::Call(call) = program
            .tables
            .declarations
            .state_statements
            .get_mut(statement)
        {
            call.machine_arguments = arguments;
            if result.is_ok() && !resolved.is_empty() {
                occurrences.extend_from_slice(&call.authored_static_argument_selections);
            }
        }
        result?;
        if !resolved.is_empty() {
            super::authored_selections::finalize_normalized_static_operands(
                program,
                &occurrences,
                None,
                None,
                &resolved,
            )?;
        }
    }
    if has_new_data_cleanups {
        let mut result = Ok(());
        let symbols = &program.symbols;
        let table = &mut program.tables.bodies.expressions;
        let mut index = 0;
        program.roots.data_definitions.for_each_mut(|data| {
            let current = index;
            index += 1;
            if current < first_roots.data_definitions {
                return;
            }
            if result.is_ok()
                && let Some(argument) = &mut data.cleanup_selection
            {
                resolved.clear();
                active.clear();
                result = bind_argument(
                    argument,
                    None,
                    &members,
                    symbols,
                    table,
                    &mut resolved,
                    &mut active,
                );
            }
        });
        result?;
    }
    if has_new_domain_selections {
        let mut result = Ok(());
        let symbols = &program.symbols;
        let table = &mut program.tables.bodies.expressions;
        let mut index = 0;
        program.roots.domain_definitions.for_each_mut(|domain| {
            let current = index;
            index += 1;
            if current < first_roots.domain_definitions {
                return;
            }
            for argument in domain
                .cleanup_selection
                .iter_mut()
                .chain(domain.access_policy.iter_mut())
            {
                if result.is_err() {
                    break;
                }
                resolved.clear();
                active.clear();
                result = bind_argument(
                    argument,
                    None,
                    &members,
                    symbols,
                    table,
                    &mut resolved,
                    &mut active,
                );
            }
        });
        result?;
    }
    for (handle, name) in references {
        let Some((owner, member)) = name.as_str().rsplit_once("::") else {
            continue;
        };
        let Some(selected) = members.path(&program.symbols, owner, member, name.source_span())?
        else {
            continue;
        };
        if !program
            .symbols
            .source_reference_can_see_symbol(name.source_span(), selected.machine)
        {
            return Err(error(
                name.source_span(),
                "named implementation realization is not visible from this source",
            ));
        }
        if let TypeReference::Named { symbol, .. } = program
            .tables
            .declarations
            .child_type_references
            .get_mut(handle)
        {
            *symbol = selected.entry;
        }
    }
    Ok(())
}

fn bind_arguments(
    arguments: &mut [StaticMachineArgument],
    members: &Members,
    symbols: &SymbolTable,
    table: &mut ExpressionTable,
    resolved: &mut Vec<ResolvedStaticOperand>,
    active: &mut Vec<arena::Handle<StaticMachineArgument>>,
) -> Result<(), Diagnostic> {
    active.clear();
    for argument in arguments {
        bind_argument(argument, None, members, symbols, table, resolved, active)?;
    }
    Ok(())
}

fn bind_argument(
    argument: &mut StaticMachineArgument,
    owner: Option<SymbolHandle>,
    members: &Members,
    symbols: &SymbolTable,
    table: &mut ExpressionTable,
    resolved: &mut Vec<ResolvedStaticOperand>,
    active: &mut Vec<arena::Handle<StaticMachineArgument>>,
) -> Result<(), Diagnostic> {
    if argument.type_reference.is_valid()
        || argument.const_literal.is_some()
        || argument.evidence_projection.is_some()
    {
        return Ok(());
    }
    let source = argument
        .path
        .first()
        .zip(argument.path.last())
        .map(|(first, last)| {
            SourceSpan::new(
                first.source_span().source_id,
                source_text::Span::new(first.source_span().span.start, last.source_span().span.end),
            )
        });
    let selected = if !argument.symbol.is_valid()
        && let Some(source) = source
    {
        match (owner, argument.path.split_last()) {
            (Some(owner), Some((name, []))) => {
                Some(members.in_owner(owner, name.as_str(), source)?)
            }
            (_, Some((name, prefix))) if !prefix.is_empty() => {
                members.path(symbols, &prefix.joined_path(), name.as_str(), source)?
            }
            _ => None,
        }
    } else {
        None
    };
    if let Some(member) = selected {
        let at = source.unwrap_or_default();
        if !symbols.source_reference_can_see_symbol(at, member.machine) {
            return Err(error(
                at,
                "named implementation realization is not visible from this source",
            ));
        }
        argument.symbol = member.entry;
        argument.projected_requirement = member.projection.map(Box::new);
        if argument.path.iter().any(|name| name.is_source_backed()) {
            resolved.push(ResolvedStaticOperand {
                source: at,
                entry: member.entry,
            });
        }
    }
    let selected_owner = (argument.symbol.is_valid()
        && symbols.get(argument.symbol).kind == SymbolKind::Conformance)
        .then_some(argument.symbol);
    if let Some(application) = &mut argument.application {
        for nested in &mut application.arguments {
            bind_argument(nested, None, members, symbols, table, resolved, active)?;
        }
        if application.member.is_valid() {
            if active.contains(&application.member) {
                return Err(Diagnostic::error("cyclic static member operand graph")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            }
            let mut member =
                std::mem::take(table.static_member_mut(application.member).ok_or_else(|| {
                    Diagnostic::error("static member lost its receiving expression table")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                })?);
            active.push(application.member);
            let result = bind_argument(
                &mut member,
                selected_owner,
                members,
                symbols,
                table,
                resolved,
                active,
            );
            active.pop();
            *table.static_member_mut(application.member).ok_or_else(|| {
                Diagnostic::error("static member lost its receiving expression table")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })? = member;
            result?;
        }
    }
    Ok(())
}

// Static operands may denote types or values instead of requirements. Keep
// the lookup outcome without rejecting those categories; the receiving
// contract decides whether a signature-free requirement is needed.
fn prepare_requirement_selections(
    program: &SymbolResolvedTrees,
    arguments: &mut [StaticMachineArgument],
    path_scratch: &mut Vec<crate::source_resolved::name::DiagnosticName>,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::expression::{
        ResolvedSignatureFreeRequirement, SignatureFreeRequirementResolutionError,
    };
    for argument in arguments {
        if argument.signature_free_requirement.is_some() {
            continue;
        }
        let eligible = argument.const_literal.is_none()
            && argument.evidence_projection.is_none()
            && !argument.type_reference.is_valid()
            && (!argument.symbol.is_valid() || {
                let symbol = program.symbols.get(argument.symbol);
                symbol.kind == SymbolKind::Trait
                    || (symbol.kind == SymbolKind::State
                        && symbol.parent.is_valid()
                        && program.symbols.get(symbol.parent).kind == SymbolKind::Trait)
            });
        if !eligible {
            argument.signature_free_requirement = None;
            continue;
        }
        let has_chained_member = argument
            .application
            .as_ref()
            .is_some_and(|application| application.member.is_valid());
        let resolved_requirement = if !has_chained_member {
            if argument.path.len() < 2 {
                Err(SignatureFreeRequirementResolutionError::InvalidPath)
            } else {
                super::signature_free_requirements::resolve_signature_free_requirement(
                    program,
                    &argument.path,
                )
            }
        } else {
            path_scratch.clear();
            path_scratch.extend_from_slice(&argument.path);
            let mut current = &*argument;
            while let Some(application) = &current.application
                && application.member.is_valid()
            {
                current = program
                    .tables
                    .bodies
                    .expressions
                    .static_member(application.member)
                    .ok_or_else(|| {
                        Diagnostic::error("static member lost its receiving expression table")
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                            )
                    })?;
                path_scratch.extend_from_slice(&current.path);
            }
            super::signature_free_requirements::resolve_signature_free_requirement(
                program,
                path_scratch,
            )
        };
        argument.signature_free_requirement =
            Some(Box::new(resolved_requirement.map(|selected| {
                ResolvedSignatureFreeRequirement {
                    trait_definition: selected.trait_definition.symbol,
                    declaring_trait: selected.declaring_trait.symbol,
                    requirement: selected.requirement.symbol,
                }
            })));
        if let Some(application) = &mut argument.application {
            prepare_requirement_selections(program, &mut application.arguments, path_scratch)?;
        }
    }
    Ok(())
}

fn error(at: SourceSpan, message: &str) -> Diagnostic {
    Diagnostic::error(message)
        .with_source_span(at)
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
}

#[cfg(test)]
mod requirement_handoff_tests {
    use super::*;

    fn resolve(text: &str) -> SymbolResolvedTrees {
        crate::resolver::resolve_complete(crate::tests::source_request(text)).unwrap()
    }

    #[test]
    fn requirement_handoff_retains_the_exact_selected_call_operand() {
        let program = resolve(
            r#"
                trait Source { machine get() -> u64; }
                data CallbackFn = machine() -> u64;
                machine apply<const Callback: CallbackFn>() -> u64
                { Callback() }
                machine main() -> u64 { apply::<Source::get>() }
            "#,
        );
        let argument = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(_, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                call.machine_arguments
                    .first()
                    .filter(|argument| argument.path.len() == 2)
            })
            .expect("authored static requirement operand");
        let selected = argument
            .signature_free_requirement
            .as_deref()
            .copied()
            .unwrap()
            .unwrap();
        let definition = program
            .traits
            .iter()
            .find(|definition| definition.symbol == selected.trait_definition)
            .unwrap();
        assert_eq!(selected.declaring_trait, definition.symbol);
        assert_eq!(
            selected.requirement,
            program.trait_machine_signatures(definition.machines)[0].symbol
        );
    }

    #[test]
    fn requirement_handoff_retains_ambiguity_instead_of_selecting_an_overload() {
        let program =
            resolve("trait Source { machine get() -> u64; machine get(value: u64) -> u64; }");
        let mut arguments = [StaticMachineArgument {
            path: ["Source", "get"]
                .into_iter()
                .map(crate::source_resolved::name::DiagnosticName::generated)
                .collect(),
            ..Default::default()
        }];
        let mut path_scratch = Vec::new();
        prepare_requirement_selections(&program, &mut arguments, &mut path_scratch).unwrap();
        assert_eq!(
            arguments[0].signature_free_requirement.as_deref().copied(),
            Some(Err(
                crate::source_resolved::expression::SignatureFreeRequirementResolutionError::RequirementNotUnique
            ))
        );
    }
}
