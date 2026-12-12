//! Group authored expression selection candidates across compiler-rewritten
//! copies and attach resolved or late-bound occurrences to each expression.

use super::candidates::{
    SortedExpressionHandles, contract_clause_expression_handles, expression_candidates,
    record_diagnostic,
};
use super::statements::existing_occurrence;
use super::{
    CandidateGroup, CandidateTarget, OperatorQuestion, StaticArgumentStep, original_call_target,
    reconcile_copy_targets,
};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionExposure as Exposure, AuthoredDeclarationSelectionKind as Kind,
    ResolvedAuthoredCallBinding,
};
use crate::names::type_predicates::type_operand_nodes;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode};
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::tables::body_expressions;
use diagnostics::Diagnostic;
use std::hash::{Hash, Hasher};

struct FnvHasher(u64);

impl FnvHasher {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;

    #[inline]
    fn hash_of<K: Hash>(key: &K) -> u64 {
        let mut hasher = Self(Self::OFFSET);
        key.hash(&mut hasher);
        hasher.0
    }
}

impl Hasher for FnvHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

struct GroupIndex<K> {
    entries: Vec<(u64, K, usize)>,
    slots: Vec<u32>,
}

impl<K: Eq + Hash> GroupIndex<K> {
    const EMPTY: u32 = u32::MAX;

    fn with_capacity(capacity: usize) -> Self {
        let slot_count = (capacity * 2).next_power_of_two().max(8);
        Self {
            entries: Vec::with_capacity(capacity),
            slots: vec![Self::EMPTY; slot_count],
        }
    }

    fn grow(&mut self) {
        let new_len = (self.slots.len() * 2).max(8);
        let mask = new_len - 1;
        let mut new_slots = vec![Self::EMPTY; new_len];
        for (index, &(hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot = (hash as usize) & mask;
            while new_slots[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = index as u32;
        }
        self.slots = new_slots;
    }

    fn get(&self, key: &K) -> Option<usize> {
        let hash = FnvHasher::hash_of(key);
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == Self::EMPTY {
                return None;
            }
            let (stored_hash, stored_key, value) = &self.entries[entry as usize];
            if *stored_hash == hash && stored_key == key {
                return Some(*value);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: K, value: usize) {
        if (self.entries.len() + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let hash = FnvHasher::hash_of(&key);
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == Self::EMPTY {
                let index = self.entries.len() as u32;
                self.entries.push((hash, key, value));
                self.slots[slot] = index;
                return;
            }
            let (stored_hash, stored_key, stored_value) = &mut self.entries[entry as usize];
            if *stored_hash == hash && *stored_key == key {
                *stored_value = value;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }
}

/*
    Mint the initializer's own constructor/field occurrences before substitution.
    A live use later carries these declaration-side occurrences alongside its
    separate constant selection, without inventing consumer-side constructor use.
*/
pub(crate) fn finalize_constant_expression_selections(
    program: &mut SymbolResolvedTrees,
    initializers: impl IntoIterator<Item = ExpressionHandle>,
) -> Result<(), Diagnostic> {
    let expressions = initializers
        .into_iter()
        .filter_map(|expression| {
            body_expressions(program)
                .authored_expression_exposure(expression)
                .map(|exposure| (expression, exposure))
        })
        .collect();
    finalize_expression_groups(program, expressions, ExpressionOrigin::Authored, 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExpressionOrigin {
    Authored,
    AliasExpansion,
}

/// Expressions projected from an alias reuse its original selections. The
/// copied call or operator has no public or private exposure of its own.
pub(super) fn attach_projected_alias_expressions(
    program: &mut SymbolResolvedTrees,
    projected: &[ExpressionHandle],
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    let table = body_expressions(program);
    let mut expressions = Vec::new();
    let mut operators = Vec::new();
    for &expression in projected {
        if matches!(
            table.expression(expression),
            ExpressionNode::Binary(_) | ExpressionNode::Unary(_) | ExpressionNode::Indexed(_)
        ) {
            // A copied operator, such as the `+` of `[u8; Count + Bias]` at
            // each use of `Padded<3>`, carries the alias token's one operator
            // selection. Typing then gives every copy the meaning the
            // author's token selected, or refuses copies that disagree.
            let span = table.source_span(expression);
            let partition = table.compiler_selection_partition(expression);
            let lookup_operator = |selected_partition| {
                let mut selections = program
                    .authored_declaration_selections()
                    .at_source_span(span)
                    .filter(|selection| {
                        selection.kind() == Kind::Operator
                            && selection.compiler_partition() == selected_partition
                    });
                match (selections.next(), selections.next()) {
                    (None, _) => None,
                    (Some(selection), None) => Some(Some(selection.occurrence_id())),
                    (Some(_), Some(_)) => Some(None),
                }
            };
            // An alias expanded inside a compiler-partitioned body (such as a
            // synthesized default trait member) carries that body's partition,
            // while an operator authored on the alias's own RHS lives in the
            // unpartitioned (`None`) alias declaration.
            let found = lookup_operator(partition)
                .or_else(|| partition.and_then(|_| lookup_operator(None)));
            if let Some(Some(occurrence)) = found {
                operators.push((expression, occurrence));
            }
            continue;
        }
        let ExpressionNode::Call(call) = table.expression(expression) else {
            continue;
        };
        if call.target_symbol.is_valid() {
            let partition = table.compiler_selection_partition(expression);
            let source = match existing_occurrence(
                program,
                call.target.source_span(),
                Kind::Call,
                None,
                partition,
                CandidateTarget::Resolved(call.target_symbol),
            )? {
                Some(source) => Some(source),
                None if partition.is_some() => existing_occurrence(
                    program,
                    call.target.source_span(),
                    Kind::Call,
                    None,
                    None,
                    CandidateTarget::Resolved(call.target_symbol),
                )?,
                None => None,
            };
            if let Some(source) = source
                && source.target().as_resolved().is_some()
            {
                expressions.push((expression, source.exposure()));
            }
        }
    }
    for (expression, occurrence) in operators {
        program
            .tables
            .bodies
            .expressions
            .attach_authored_selection_occurrences(expression, [occurrence]);
    }
    if expressions.is_empty() {
        return Ok(());
    }
    finalize_expression_groups(
        program,
        expressions,
        ExpressionOrigin::AliasExpansion,
        first_signature_contract,
    )
}

pub(super) fn finalize_expression_groups(
    program: &mut SymbolResolvedTrees,
    authored_expressions: Vec<(ExpressionHandle, Exposure)>,
    origin: ExpressionOrigin,
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    if authored_expressions.is_empty() {
        return Ok(());
    }
    resolve_trait_struct_literal_fields(program, &authored_expressions)?;
    let contract_clause_expressions =
        contract_clause_expression_handles(program, first_signature_contract);
    let mut operand_nodes = arena::HandleSet::new();
    let mut type_predicate_nodes = arena::HandleSet::new();
    let mut type_parameters = None;
    for &(expression, _) in &authored_expressions {
        let ExpressionNode::Binary(binary) =
            program.tables.bodies.expressions.expression(expression)
        else {
            continue;
        };
        if crate::names::type_predicates::is_type_predicate_cached(
            program,
            expression,
            &mut type_parameters,
        ) {
            if expression.is_valid() {
                type_predicate_nodes.insert(expression);
            }
            type_operand_nodes(
                program,
                binary.left,
                &mut type_parameters,
                &mut operand_nodes,
            );
            type_operand_nodes(
                program,
                binary.right,
                &mut type_parameters,
                &mut operand_nodes,
            );
        }
    }
    let type_predicates = SortedExpressionHandles::from_set(type_predicate_nodes);
    let type_operands = SortedExpressionHandles::from_set(operand_nodes);
    let mut groups: Vec<CandidateGroup> = Vec::with_capacity(authored_expressions.len());
    let mut group_index = GroupIndex::with_capacity(authored_expressions.len());
    let mut candidate_scratch = Vec::new();
    let mut path_scratch = Vec::new();
    for (expression, exposure) in authored_expressions {
        let compiler_partition = body_expressions(program).compiler_selection_partition(expression);
        candidate_scratch.clear();
        expression_candidates(
            program,
            expression,
            &type_predicates,
            &type_operands,
            &contract_clause_expressions,
            &mut path_scratch,
            &mut candidate_scratch,
        )?;
        for candidate in candidate_scratch.drain(..) {
            if origin == ExpressionOrigin::AliasExpansion {
                let source = body_expressions(program).source_span(expression);
                if !matches!(candidate.target, CandidateTarget::Resolved(_))
                    || source.source_id != candidate.source_span.source_id
                    || source.span.start > candidate.source_span.span.start
                    || source.span.end < candidate.source_span.span.end
                {
                    continue;
                }
            }
            let top_level_static_argument_position = match candidate.argument_path.as_deref() {
                Some([StaticArgumentStep::Argument(position)])
                    if matches!(
                        program.tables.bodies.expressions.expression(expression),
                        ExpressionNode::Call(_)
                    ) =>
                {
                    Some(*position)
                }
                _ => None,
            };
            let key = (
                candidate.source_span,
                exposure,
                candidate.kind,
                compiler_partition,
                (candidate.kind == Kind::Operator)
                    .then(|| {
                        OperatorQuestion::of(
                            body_expressions(program).expression(candidate.expression),
                        )
                    })
                    .flatten(),
            );
            if let Some(group) = group_index.get(&key).map(|index| &mut groups[index]) {
                if group.top_level_static_argument_position != top_level_static_argument_position {
                    return Err(Diagnostic::error("internal compiler error: duplicated static operands disagree on their call position")
                        .with_source_span(candidate.source_span)
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ));
                }
                group.target = reconcile_copy_targets(
                    program,
                    candidate.source_span,
                    candidate.kind,
                    group.target,
                    candidate.target,
                )?;
                if !group.expressions.contains(&candidate.expression) {
                    group.expressions.push(candidate.expression);
                }
                if let Some(path) = candidate.argument_path
                    && !group
                        .arguments
                        .iter()
                        .any(|(existing_expr, existing_path)| {
                            *existing_expr == candidate.expression && existing_path == &path
                        })
                {
                    group.arguments.push((candidate.expression, path));
                }
            } else {
                group_index.insert(key, groups.len());
                groups.push(CandidateGroup {
                    source_span: candidate.source_span,
                    exposure,
                    kind: candidate.kind,
                    compiler_partition,
                    target: candidate.target,
                    expressions: vec![candidate.expression],
                    arguments: candidate
                        .argument_path
                        .map(|path| vec![(candidate.expression, path)])
                        .unwrap_or_default(),
                    top_level_static_argument_position,
                });
            }
        }
    }

    for group in groups {
        let retained = if origin == ExpressionOrigin::AliasExpansion || group.kind == Kind::Call {
            match existing_occurrence(
                program,
                group.source_span,
                group.kind,
                Some(group.exposure),
                group.compiler_partition,
                group.target,
            )? {
                Some(row) => Some(row),
                None if origin == ExpressionOrigin::AliasExpansion
                    && group.compiler_partition.is_some() =>
                {
                    existing_occurrence(
                        program,
                        group.source_span,
                        group.kind,
                        Some(group.exposure),
                        None,
                        group.target,
                    )?
                }
                None => None,
            }
        } else {
            None
        };
        let occurrence = if let Some(row) = retained {
            if origin == ExpressionOrigin::AliasExpansion {
                if row.target().as_resolved().is_none() {
                    continue;
                }
                if row.top_level_static_argument_position()
                    != group.top_level_static_argument_position
                {
                    return Err(Diagnostic::error(
                        "internal compiler error: alias expansion changed a static operand's position",
                    )
                    .with_source_span(group.source_span)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
                }
            }
            row.occurrence_id()
        } else if origin == ExpressionOrigin::AliasExpansion {
            continue;
        } else {
            match group.target {
                CandidateTarget::Resolved(symbol) => program
                    .record_resolved_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        symbol,
                    ),
                CandidateTarget::LateBound(binding) => program
                    .record_late_bound_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        binding,
                    ),
            }
            .map_err(record_diagnostic)?
        };
        if let Some(position) = group.top_level_static_argument_position {
            program
                .retain_top_level_static_argument_position(occurrence, position)
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "internal compiler error: failed to record static operand position: {error:?}"
                    ))
                    .with_source_span(group.source_span)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
                })?;
        }
        let group_call_target = if group.kind == Kind::Call {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error("reconciled call group lost its occurrence")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                })?
                .target()
                .as_resolved()
                .map(|selected| selected.selected_symbol())
        } else {
            None
        };
        for (expression, path) in group.arguments {
            attach_expression_static_argument(program, expression, &path, occurrence)?;
        }
        for expression in group.expressions {
            program
                .tables
                .bodies
                .expressions
                .attach_authored_selection_occurrences(expression, [occurrence]);
            if group.kind == Kind::Call {
                if let (Some(selected), ExpressionNode::Call(call)) = (
                    group_call_target,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) && !call.target_symbol.is_valid()
                {
                    call.target_symbol = selected;
                }
                let original = original_call_target(program, expression)?;
                if let (Some(original), ExpressionNode::Call(call)) = (
                    original,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) {
                    call.authored_call_binding = Some(ResolvedAuthoredCallBinding {
                        selected: call.target_symbol,
                        original,
                    });
                }
            }
        }
    }

    Ok(())
}

fn attach_static_argument_in_place(
    mut argument: &mut crate::source_resolved::expression::StaticMachineArgument,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    for step in path {
        let application = argument.application.as_mut().ok_or_else(|| {
            Diagnostic::error("static input address lost its application")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
        match step {
            StaticArgumentStep::Argument(position) => {
                argument = application.arguments.get_mut(*position).ok_or_else(|| {
                    Diagnostic::error("static input address lost its argument").with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )
                })?;
            }
            StaticArgumentStep::Member => {
                unreachable!("in-place static argument attachment only handles Argument steps");
            }
        }
    }
    argument.authored_selection = Some(occurrence);
    argument.authored_selection_target = argument.symbol.is_valid().then_some(argument.symbol);
    Ok(())
}

pub(super) fn attach_static_argument(
    table: &mut crate::source_resolved::expression::ExpressionTable,
    mut argument: &mut crate::source_resolved::expression::StaticMachineArgument,
    mut path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    while let Some((step, tail)) = path.split_first() {
        let application = argument.application.as_mut().ok_or_else(|| {
            Diagnostic::error("static input address lost its application")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
        match step {
            StaticArgumentStep::Argument(position) => {
                argument = application.arguments.get_mut(*position).ok_or_else(|| {
                    Diagnostic::error("static input address lost its argument").with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )
                })?;
                path = tail;
            }
            StaticArgumentStep::Member => {
                let member = application.member;
                if !tail
                    .iter()
                    .any(|step| matches!(step, StaticArgumentStep::Member))
                {
                    let child = table.static_member_mut(member).ok_or_else(|| {
                        Diagnostic::error("static input address lost its member").with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                    })?;
                    return attach_static_argument_in_place(child, tail, occurrence);
                }
                let mut child = table
                    .static_member(member)
                    .ok_or_else(|| {
                        Diagnostic::error("static input address lost its member").with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                    })?
                    .clone();
                attach_static_argument(table, &mut child, tail, occurrence)?;
                *table.static_member_mut(member).ok_or_else(|| {
                    Diagnostic::error("static input member changed during attachment")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                })? = child;
                return Ok(());
            }
        }
    }
    argument.authored_selection = Some(occurrence);
    argument.authored_selection_target = argument.symbol.is_valid().then_some(argument.symbol);
    Ok(())
}

fn attach_expression_static_argument(
    program: &mut SymbolResolvedTrees,
    expression: ExpressionHandle,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    let Some((StaticArgumentStep::Argument(position), tail)) = path.split_first() else {
        return Err(
            Diagnostic::error("static input has no original argument address")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        );
    };
    let position = *position;
    let table = &mut program.tables.bodies.expressions;
    let has_member_step = tail
        .iter()
        .any(|step| matches!(step, StaticArgumentStep::Member));
    if !has_member_step {
        let name_application = match table.expression_mut(expression) {
            ExpressionNode::Call(call) => {
                let argument = call.machine_arguments.get_mut(position).ok_or_else(|| {
                    Diagnostic::error("static call lost its addressed argument").with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )
                })?;
                return attach_static_argument_in_place(argument, tail, occurrence);
            }
            ExpressionNode::Name(name) if position == 0 => name.static_application,
            _ => {
                return Err(Diagnostic::error(
                    "static input address has no call or applied name owner",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
            }
        };
        let argument = table.static_member_mut(name_application).ok_or_else(|| {
            Diagnostic::error("static name lost its exact application")
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
        })?;
        return attach_static_argument_in_place(argument, tail, occurrence);
    }
    enum MemberHopOwner<H> {
        Call(crate::source_resolved::expression::StaticMachineArgument),
        Name(H),
    }
    let owner = match table.expression(expression) {
        ExpressionNode::Call(call) => {
            let argument = call
                .machine_arguments
                .get(position)
                .ok_or_else(|| {
                    Diagnostic::error("static call lost its addressed argument").with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )
                })?
                .clone();
            MemberHopOwner::Call(argument)
        }
        ExpressionNode::Name(name) if position == 0 => {
            MemberHopOwner::Name(name.static_application)
        }
        _ => {
            return Err(Diagnostic::error(
                "static input address has no call or applied name owner",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
        }
    };
    match owner {
        MemberHopOwner::Call(mut argument) => {
            attach_static_argument(table, &mut argument, tail, occurrence)?;
            if let ExpressionNode::Call(call) = table.expression_mut(expression) {
                call.machine_arguments[position] = argument;
            }
        }
        MemberHopOwner::Name(static_application) => {
            let mut argument = table
                .static_member(static_application)
                .ok_or_else(|| {
                    Diagnostic::error("static name lost its exact application").with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                    )
                })?
                .clone();
            attach_static_argument(table, &mut argument, tail, occurrence)?;
            *table.static_member_mut(static_application).ok_or_else(|| {
                Diagnostic::error("static name application changed during attachment")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })? = argument;
        }
    }
    Ok(())
}

/// Resolve field labels in trait operation-record struct literals against the
/// trait's complete inherited requirement closure (`conformances.md`,
/// "Construction and inherited fields"): diamond inheritance contributes one
/// field per originating declaration, distinct origins with the same short name
/// require qualification (`DeclaringTrait::member`), and an unqualified short
/// label is accepted only when unambiguous.
fn resolve_trait_struct_literal_fields(
    program: &mut SymbolResolvedTrees,
    authored_expressions: &[(ExpressionHandle, Exposure)],
) -> Result<(), Diagnostic> {
    let mut updates = Vec::new();
    let mut closure = Vec::new();
    let mut visited_traits = arena::HandleSet::new();
    let mut seen_members = arena::HandleSet::new();
    for &(expression, _) in authored_expressions {
        let ExpressionNode::StructLiteral(literal) =
            program.tables.bodies.expressions.expression(expression)
        else {
            continue;
        };
        if !literal.type_symbol.is_valid()
            || !program
                .symbols
                .symbols()
                .nodes()
                .is_valid(literal.type_symbol)
            || program.symbols.get(literal.type_symbol).kind != symbols::SymbolKind::Trait
        {
            continue;
        }
        let fields = program
            .tables
            .bodies
            .expressions
            .struct_fields(literal.fields);
        if fields.iter().all(|field| field.field_symbol.is_valid()) {
            continue;
        }
        closure.clear();
        visited_traits.clear();
        seen_members.clear();
        collect_trait_operation_requirements(
            program,
            literal.type_symbol,
            &mut visited_traits,
            &mut seen_members,
            &mut closure,
        );
        for (offset, field) in fields.iter().enumerate() {
            if field.field_symbol.is_valid() {
                continue;
            }
            let resolved = if let Some(qualifier) = &field.qualifier {
                if !field.qualifier_symbol.is_valid() {
                    return Err(Diagnostic::error(format!(
                        "operation record `{}` field qualifier `{qualifier}` does not name a trait",
                        literal.type_name
                    ))
                    .with_source_span(qualifier.source_span())
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                    ));
                }
                let mut matches = closure.iter().filter(|(declaring_trait, _, op_name)| {
                    *declaring_trait == field.qualifier_symbol && *op_name == field.name.as_str()
                });
                match (matches.next(), matches.next()) {
                    (Some((_, op_symbol, _)), None) => *op_symbol,
                    (None, _) => {
                        return Err(Diagnostic::error(format!(
                            "operation record `{}` has no inherited requirement `{qualifier}::{}`",
                            literal.type_name, field.name
                        ))
                        .with_source_span(field.name.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                        ));
                    }
                    (Some(_), Some(_)) => {
                        return Err(Diagnostic::error(format!(
                            "operation record `{}` requirement `{qualifier}::{}` is ambiguous",
                            literal.type_name, field.name
                        ))
                        .with_source_span(field.name.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                        ));
                    }
                }
            } else {
                let mut matches = closure
                    .iter()
                    .filter(|(_, _, op_name)| *op_name == field.name.as_str());
                match (matches.next(), matches.next()) {
                    (Some((_, op_symbol, _)), None) => *op_symbol,
                    (Some(_), Some(_)) => {
                        return Err(Diagnostic::error(format!(
                            "operation record `{}` field `{}` is ambiguous across inherited traits; qualify it with `DeclaringTrait::{}`",
                            literal.type_name, field.name, field.name
                        ))
                        .with_source_span(field.name.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConformanceMember,
                        ));
                    }
                    (None, _) => program
                        .symbols
                        .child_handles(literal.type_symbol)
                        .into_iter()
                        .flatten()
                        .find(|child| {
                            program.symbols.get(*child).kind == symbols::SymbolKind::Field
                                && program.symbols.name(*child) == field.name.as_str()
                        })
                        .unwrap_or_else(symbols::SymbolHandle::invalid),
                }
            };
            if resolved.is_valid() {
                updates.push((literal.fields, offset, resolved));
            }
        }
    }
    for (fields_span, offset, field_symbol) in updates {
        let field = program.tables.bodies.expressions.struct_fields(fields_span)[offset].clone();
        program
            .tables
            .bodies
            .expressions
            .set_struct_field_at_offset(
                fields_span,
                offset
                    .try_into()
                    .expect("struct literal field count overflow"),
                crate::source_resolved::expression::TableStructLiteralField {
                    field_symbol,
                    ..field
                },
            );
    }
    Ok(())
}

fn collect_trait_operation_requirements<'program>(
    program: &'program SymbolResolvedTrees,
    trait_symbol: symbols::SymbolHandle,
    visited: &mut arena::HandleSet<symbols::Symbol>,
    seen_members: &mut arena::HandleSet<symbols::Symbol>,
    out: &mut Vec<(symbols::SymbolHandle, symbols::SymbolHandle, &'program str)>,
) {
    if !trait_symbol.is_valid() || !visited.insert(trait_symbol) {
        return;
    }
    let Some(owner) = program.roots.trait_definition(trait_symbol) else {
        return;
    };
    for operation in program.trait_machine_signatures(owner.machines) {
        if operation.symbol.is_valid() && seen_members.insert(operation.symbol) {
            out.push((trait_symbol, operation.symbol, operation.name.as_str()));
        }
    }
    for field in program.trait_fields(owner.fields) {
        if field.symbol.is_valid() && seen_members.insert(field.symbol) {
            out.push((trait_symbol, field.symbol, field.name.as_str()));
        }
    }
    if let Some(base) = &owner.refines {
        collect_trait_operation_requirements(program, base.symbol, visited, seen_members, out);
    }
    for parent in program
        .tables
        .declarations
        .trait_requirements
        .span_or_empty(owner.requires)
    {
        collect_trait_operation_requirements(program, parent.symbol, visited, seen_members, out);
    }
}
