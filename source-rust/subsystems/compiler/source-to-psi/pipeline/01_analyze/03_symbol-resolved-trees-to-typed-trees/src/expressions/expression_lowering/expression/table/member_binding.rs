use super::lowerer::{ExpressionTableLowerer, resolved_data_definition_for_type};
use crate::expressions::call_results::{declared_call_return, declared_type_method_target, peel};
use crate::lowerer::{exact_field_symbol, exact_top_level_data_symbol};
use crate::source_resolved as resolved;
use symbols::{SymbolHandle, SymbolKind};

use resolved::data::{DataField, DataMember};
use resolved::expression::{ExpressionHandle, ExpressionNode, TableMemberExpression};
use resolved::types::TypeReference;

/// Member typing has selected an exact field, ordinary or under
/// a case. Finish that member's attached source question with the
/// same identity; access, case knowledge and permission remain
/// obligations of the reader and its receiving judgments.
pub(crate) fn finalize_authored_member_selection(
    program: &mut crate::source_state::TypedTrees,
    expression: crate::source_state::expression::ExpressionHandle,
) -> Result<(), diagnostics::Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    if !program.expression_table.expression_is_valid(expression) {
        return Err(diagnostics::Diagnostic::error(format!(
            "internal compiler error: member selection references missing or stale expression {expression:?}"
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid));
    }
    let crate::source_state::expression::ExpressionNode::Member(member) =
        program.expression_table.expression(expression)
    else {
        return Ok(());
    };
    let selection = member.selection;
    let selected = selection.field_symbol();
    let fail = |reason: &str| {
        diagnostics::Diagnostic::error(format!(
            "internal compiler error: member selection on expression {expression:?}: {reason}"
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
        .with_source_span(program.expression_table.source_span(expression))
    };
    let mut occurrence = None;
    for attached in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        let row = program
            .authored_declaration_selections()
            .get(attached)
            .ok_or_else(|| fail("lost its retained occurrence"))?;
        if row.kind() != Kind::MemberAccess {
            continue;
        }
        if occurrence.replace(attached).is_some() {
            return Err(fail("retains multiple MemberAccess occurrences"));
        }
    }
    // Generated projections with no authored member carry no new
    // authored selection. They retain their declared field identity.
    let Some(occurrence) = occurrence else {
        return Ok(());
    };
    let row = *program
        .authored_declaration_selections()
        .get(occurrence)
        .ok_or_else(|| fail("lost its selected occurrence"))?;
    let target = row.target();
    if let crate::source_state::expression::MemberSelection::CollectionMeasure(measure) = selection
    {
        let expected = measure.intrinsic();
        return match target {
            Target::Intrinsic(actual) if actual == expected => Ok(()),
            Target::LateBound(Binding::CheckedMember) => program
                .finalize_authored_intrinsic_selection(occurrence, Binding::CheckedMember, expected)
                .map_err(|error| {
                    diagnostics::Diagnostic::error(format!(
                        "internal compiler error: collection selection {occurrence:?} on expression {expression:?} failed: {error:?}"
                    ))
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                    )
                }),
            _ => Err(fail("changes its selected collection observation")),
        };
    }
    match target {
        Target::LateBound(Binding::CheckedMember) | Target::Resolved(_) => {}
        Target::Intrinsic(_) if !selected.is_valid() => return Ok(()),
        _ => return Err(fail("retains a conflicting binding family")),
    }
    if !selected.is_valid() {
        // An unselected member stays late-bound. Its demanded
        // declaration still refuses; there is no inferred target.
        return match target {
            Target::LateBound(Binding::CheckedMember) => Ok(()),
            _ => Err(fail("lost its already-selected field")),
        };
    }
    if !program.is_record_field_declaration(selected) {
        return Err(fail("has a missing, stale or non-field declaration"));
    }
    if let Target::Resolved(previous) = target {
        return if previous.selected_symbol() == selected {
            Ok(())
        } else {
            Err(fail("changes its already-selected field"))
        };
    }
    program
        .finalize_authored_declaration_selection(occurrence, Binding::CheckedMember, selected)
        .map_err(|error| {
            diagnostics::Diagnostic::error(format!(
                "internal compiler error: member selection {occurrence:?} on expression {expression:?} failed: {error:?}"
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
        })
}

pub(crate) fn declared_receiver_method_target(
    program: &resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    receiver: ExpressionHandle,
    target: &resolved::name::DiagnosticName,
) -> SymbolHandle {
    declared_type(program, expressions, receiver, 0)
        .map(|reference| declared_type_method_target(program, reference, target))
        .unwrap_or_default()
}

pub(crate) fn callee_is_value(
    program: &resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    callee: ExpressionHandle,
) -> bool {
    if !callee.is_valid() {
        return false;
    }
    if resolved::callable_values::callee_uses_value_binding(&program.symbols, expressions, callee) {
        return true;
    }
    match expressions.expression(callee) {
        ExpressionNode::Member(member) => {
            declared_receiver_field(program, expressions, member, 0).is_some()
                || operation_field(program, expressions, member).is_some()
        }
        _ => false,
    }
}

impl ExpressionTableLowerer<'_, '_> {
    /// The declared field a positional pattern's read selects:
    /// its symbol and its name. After this the read is the same
    /// member a named pattern or `subject.field` produces.
    pub(crate) fn positional_member(
        &mut self,
        member: &TableMemberExpression,
        expression: ExpressionHandle,
    ) -> Result<(SymbolHandle, crate::source_state::name::Identifier), diagnostics::Diagnostic>
    {
        let at = self.source.source_span(expression);
        let (Some(program), Some(position)) = (self.program, member.position) else {
            return Err(diagnostics::Diagnostic::error(
                "a positional pattern's read requires its resolved declaration context",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            .with_source_span(at));
        };
        let record = self
            .types_at(program, member.receiver)
            .record(member.receiver)?;
        let field = crate::patterns::data_patterns::positional_field(
            self.source,
            member.receiver,
            position,
            at,
            record,
        )?;
        Ok((field.symbol, crate::lowerer::name::lower_name(&field.name)))
    }
}

pub(crate) fn selected_member(
    program: Option<&resolved::SymbolResolvedTrees>,
    expressions: &resolved::expression::ExpressionTable,
    member: &TableMemberExpression,
) -> Result<
    (
        crate::source_state::expression::MemberSelection,
        Option<resolved::name::DiagnosticName>,
    ),
    diagnostics::Diagnostic,
> {
    use crate::declaration_selection::CollectionMeasure;
    use crate::source_state::expression::MemberSelection;
    let (field, case) = declared_member(program, expressions, member);
    if field.is_valid() {
        return Ok((MemberSelection::Field(field), case));
    }
    // A same-spelled nominal field keeps its exact selection.
    // Only an actual builtin collection type gives this
    // observation its meaning; unknown receivers stay unresolved.
    let collection = program.is_some_and(|program| {
        declared_type(program, expressions, member.receiver, 0).is_some_and(|reference| {
            matches!(
                peel(program, reference),
                TypeReference::Slice(_) | TypeReference::FixedArray(_)
            )
        })
    });
    if collection && case.is_none() {
        match CollectionMeasure::from_authored_spelling(member.member.as_str()) {
            Some(CollectionMeasure::Length) => {
                return Ok((
                    MemberSelection::CollectionMeasure(CollectionMeasure::Length),
                    None,
                ));
            }
            None if member.member.is_source_backed() => {
                return Err(diagnostics::Diagnostic::error(format!(
                    "collection has no member `{}`",
                    member.member.as_str()
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::CollectionMemberNotFound)
                .with_source_span(member.member.source_span()));
            }
            _ => {}
        }
    }
    Ok((MemberSelection::Unresolved, case))
}

fn declared_member(
    program: Option<&resolved::SymbolResolvedTrees>,
    expressions: &resolved::expression::ExpressionTable,
    member: &TableMemberExpression,
) -> (SymbolHandle, Option<resolved::name::DiagnosticName>) {
    if member.member_symbol.is_valid() {
        return (
            member.member_symbol,
            member.case_variant.as_deref().cloned(),
        );
    }
    if member.qualifier.is_some() {
        return program
            .and_then(|p| operation_field(p, expressions, member))
            .map(|symbol| (symbol, None))
            .unwrap_or_else(|| (member.member_symbol, None));
    }
    program
        .and_then(|program| declared_receiver_field(program, expressions, member, 0))
        .map(|field| {
            let payload = program.is_some_and(|program| {
                let owner = program.symbols.get(field.symbol).parent;
                program.symbols.get(owner).kind == SymbolKind::Variant
            });
            (
                field.symbol,
                if payload {
                    member.case_variant.as_deref().cloned()
                } else {
                    None
                },
            )
        })
        .or_else(|| {
            program
                .and_then(|p| operation_field(p, expressions, member))
                .map(|symbol| (symbol, None))
        })
        .unwrap_or_else(|| {
            (
                member.member_symbol,
                member.case_variant.as_deref().cloned(),
            )
        })
}

fn operation_field(
    program: &resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    member: &TableMemberExpression,
) -> Option<SymbolHandle> {
    if member.position.is_some() || member.case_variant.is_some() {
        return None;
    }
    let receiver = declared_type(program, expressions, member.receiver, 0)?;
    let symbol = match peel(program, receiver) {
        TypeReference::Named { symbol, .. } => symbol,
        TypeReference::Generic(generic) => &generic.base_symbol,
        _ => return None,
    };
    if !symbol.is_valid()
        || !program.symbols.symbols().nodes().is_valid(*symbol)
        || program.symbols.get(*symbol).kind != SymbolKind::Trait
    {
        return None;
    }
    let mut visited = Vec::new();
    let mut closure = Vec::new();
    collect_trait_operation_closure(program, *symbol, &mut visited, &mut closure);
    if member.qualifier.is_some() {
        if !member.qualifier_symbol.is_valid() {
            return None;
        }
        let mut matches = closure.iter().filter(|(declaring_trait, _, name)| {
            *declaring_trait == member.qualifier_symbol && *name == member.member.as_str()
        });
        let field = matches.next()?.1;
        return matches.next().is_none().then_some(field);
    }
    let mut matches = closure
        .iter()
        .filter(|(_, _, name)| *name == member.member.as_str());
    let field = matches.next()?.1;
    matches.next().is_none().then_some(field)
}

fn collect_trait_operation_closure<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    trait_symbol: SymbolHandle,
    visited: &mut Vec<SymbolHandle>,
    out: &mut Vec<(SymbolHandle, SymbolHandle, &'program str)>,
) {
    if !trait_symbol.is_valid() || visited.contains(&trait_symbol) {
        return;
    }
    visited.push(trait_symbol);
    let Some(owner) = program.roots.trait_definition(trait_symbol) else {
        return;
    };
    for op in program.trait_machine_signatures(owner.machines) {
        if op.symbol.is_valid()
            && program.symbols.get(op.symbol).parent == trait_symbol
            && !out.iter().any(|(_, existing, _)| *existing == op.symbol)
        {
            out.push((trait_symbol, op.symbol, op.name.as_str()));
        }
    }
    for field in program.trait_fields(owner.fields) {
        if field.symbol.is_valid()
            && program.symbols.get(field.symbol).parent == trait_symbol
            && matches!(
                peel(program, &field.type_reference),
                TypeReference::Callable { .. }
            )
            && !out.iter().any(|(_, existing, _)| *existing == field.symbol)
        {
            out.push((trait_symbol, field.symbol, field.name.as_str()));
        }
    }
    if let Some(base) = &owner.refines {
        collect_trait_operation_closure(program, base.symbol, visited, out);
    }
    for req in program
        .tables
        .declarations
        .trait_requirements
        .span_or_empty(owner.requires)
    {
        collect_trait_operation_closure(program, req.symbol, visited, out);
    }
}

fn declared_receiver_field<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    member: &TableMemberExpression,
    depth: usize,
) -> Option<&'program DataField> {
    if depth >= 128 || !expressions.expression_is_valid(member.receiver) {
        return None;
    }
    if let Some(position) = member.position {
        // A positional pattern's read names no field: its place
        // in the receiver's record selects one.
        return crate::patterns::data_patterns::subject_record_within(
            program,
            expressions,
            member.receiver,
            depth + 1,
        )
        .ok()?
        .fields
        .get(position as usize)
        .copied();
    }
    if let ExpressionNode::StructLiteral(literal) = expressions.expression(member.receiver) {
        return declared_data_field(program, literal.type_symbol, member);
    }
    match declared_type(program, expressions, member.receiver, depth + 1) {
        Some(receiver) => declared_field(program, receiver, member),
        None => selected_field(program, member.member_symbol),
    }
}

/*
    A member that already carries its field symbol names that
    declaration whatever its receiver is. A case arm's payload
    binding has no declared receiver type here, so a field read
    through it (`inner.x`) reaches `Inner` by this route.
*/
fn selected_field(
    program: &resolved::SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> Option<&DataField> {
    if !symbol.is_valid() || program.symbols.get(symbol).kind != SymbolKind::Field {
        return None;
    }
    let owner = program.symbols.get(symbol).parent;
    let data = match program.symbols.get(owner).kind {
        SymbolKind::Data => owner,
        SymbolKind::Variant => program.symbols.get(owner).parent,
        _ => return None,
    };
    let definition = program.data_definitions.unique_by_symbol(data)?;
    if !exact_top_level_data_symbol(program, definition) {
        return None;
    }
    let mut fields = program
        .data_members(definition.members)
        .iter()
        .flat_map(|node| match node {
            DataMember::Field(field) if owner == data => std::slice::from_ref(field),
            DataMember::Variant(variant) if variant.symbol == owner => {
                program.data_payload_fields(variant.payload)
            }
            _ => &[],
        })
        .filter(|field| field.symbol == symbol && exact_field_symbol(program, owner, field));
    let field = fields.next()?;
    fields.next().is_none().then_some(field)
}

pub(super) fn constant_use_type<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    expression: ExpressionHandle,
) -> Option<&'program TypeReference> {
    match expressions.expression(expression) {
        ExpressionNode::Name(path) => {
            return program
                .const_declaration(path.symbol)
                .and_then(|constant| constant.declared_type.as_ref());
        }
        ExpressionNode::ArrayLiteral(_) | ExpressionNode::StructLiteral(_) => {}
        _ => return None,
    }
    let mut declared = None;
    for occurrence in expressions.authored_selection_occurrences(expression) {
        let selection = program.authored_declaration_selections().get(occurrence)?;
        if selection.source_span() != expressions.source_span(expression) {
            continue;
        }
        let crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(selected) =
            selection.target()
        else {
            continue;
        };
        let Some(constant_type) = program
            .const_declaration(selected.selected_symbol())
            .and_then(|constant| constant.declared_type.as_ref())
        else {
            continue;
        };
        if declared.is_some_and(|previous| previous != constant_type) {
            return None;
        }
        declared = Some(constant_type);
    }
    declared
}

pub(crate) fn declared_type<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    expression: ExpressionHandle,
    depth: usize,
) -> Option<&'program TypeReference> {
    if !expression.is_valid() || depth >= 128 {
        return None;
    }
    match expressions.expression(expression) {
        ExpressionNode::Name(path) => {
            if path.reserved_result_of.is_valid() {
                // A result guarantee describes its exact owning
                // callable's return type, not a captured local. This
                // also keeps ordinary result fields ahead of builtin
                // collection measurements in member selection.
                declared_call_return(program, path.reserved_result_of).or_else(|| {
                    refined_member_return(program, path.reserved_result_of)
                        .map(|(returned, _)| returned)
                })
            } else {
                constant_use_type(program, expressions, expression)
                    .or_else(|| inferred_capture_type(program, expressions, path.symbol, depth))
            }
        }
        ExpressionNode::Call(call) => {
            if callee_is_value(program, expressions, call.callee) {
                let callee = declared_type(program, expressions, call.callee, depth + 1)?;
                if let TypeReference::Callable { contract, .. } = peel(program, callee) {
                    return program
                        .tables
                        .declarations
                        .runtime_callable_contracts
                        .get(*contract)
                        .signature
                        .return_type
                        .as_ref();
                }
                return None;
            }
            declared_call_return(program, call.target_symbol)
        }
        ExpressionNode::ArrayLiteral(_) | ExpressionNode::StructLiteral(_) => {
            constant_use_type(program, expressions, expression)
        }
        ExpressionNode::ZeroValue(type_reference) => type_reference
            .is_valid()
            .then(|| program.child_type_reference(*type_reference)),
        ExpressionNode::Borrow(borrow) => {
            declared_type(program, expressions, borrow.target, depth + 1)
        }
        ExpressionNode::Unary(unary)
            if unary.operator == resolved::expression::UnaryOperator::Dereference =>
        {
            let operand = declared_type(program, expressions, unary.operand, depth + 1)?;
            match operand {
                TypeReference::Reference(reference) if reference.referee.is_valid() => {
                    Some(program.child_type_reference(reference.referee))
                }
                _ => Some(operand),
            }
        }
        ExpressionNode::Indexed(indexed) => {
            if !indexed.index.is_valid()
                || matches!(
                    expressions.expression(indexed.index),
                    ExpressionNode::Range(_)
                )
            {
                return None;
            }
            let collection = declared_type(program, expressions, indexed.collection, depth + 1)?;
            let element = match peel(program, collection) {
                TypeReference::FixedArray(array) => array.element_type,
                TypeReference::Slice(slice) => slice.element_type,
                _ => return None,
            };
            element
                .is_valid()
                .then(|| program.child_type_reference(element))
        }
        ExpressionNode::Member(member) => {
            let field = declared_receiver_field(program, expressions, member, depth + 1)?;
            Some(applied_field_type(
                program,
                expressions,
                member.receiver,
                &field.type_reference,
                depth + 1,
            ))
        }
        // An arm that binds its whole subject, or decomposes it by
        // position, reads the subject the dispatch saved. A headed
        // pattern's members carry their field from that head.
        ExpressionNode::SavedSubject(saved)
            if !saved.pattern_head.is_valid()
                && saved.component == language_core::PatternComponent::Fields =>
        {
            declared_type(
                program,
                expressions,
                expressions.match_subject(saved.capture).subject,
                depth + 1,
            )
        }
        _ => None,
    }
}

/// The return type of a transparent refinement's member, which it
/// inherits from the requirement it refines (conformances.md, "Transparent
/// refinements"), and the refining trait. A clause that does not carry the
/// type has the requirement's, written in the refined trait's parameters.
fn refined_member_return(
    program: &resolved::SymbolResolvedTrees,
    target: SymbolHandle,
) -> Option<(&TypeReference, &resolved::trait_definition::TraitDefinition)> {
    let parent = target
        .is_valid()
        .then(|| program.symbols.get(target).parent)
        .filter(|parent| parent.is_valid());
    let (definition, clause) = parent
        .and_then(|parent| program.trait_definition(parent))
        .and_then(|definition| {
            definition
                .refinement_clauses
                .iter()
                .find(|clause| clause.signature.symbol == target)
                .map(|clause| (definition, clause))
        })
        .or_else(|| {
            program.traits.iter().find_map(|definition| {
                definition
                    .refinement_clauses
                    .iter()
                    .find(|clause| clause.signature.symbol == target)
                    .map(|clause| (definition, clause))
            })
        })?;
    if let Some(returned) = &clause.signature.return_type {
        return Some((returned, definition));
    }
    let refined = program.trait_definition(definition.refines.as_ref()?.symbol)?;
    let name = clause
        .requirement
        .as_ref()
        .map_or(clause.signature.name.as_str(), |name| name.as_str());
    let mut requirements = program
        .trait_machine_signatures(refined.machines)
        .iter()
        .filter(|signature| signature.name.as_str() == name);
    let requirement = requirements.next()?;
    if requirements.next().is_some() {
        return None;
    }
    Some((requirement.return_type.as_ref()?, definition))
}

/// A field whose declared type is a parameter of its data has, at a
/// receiver of an applied type, that application's argument: the field of
/// `Result<Destination, Error>`'s `Ok` case is a `Destination`. A parameter
/// of the trait a refinement refines, reached from that refinement's
/// result, is the refinement's argument for it. Any other type is kept.
fn applied_field_type<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    receiver: ExpressionHandle,
    declared: &'program TypeReference,
    depth: usize,
) -> &'program TypeReference {
    let parameter = |reference: &TypeReference| match peel(program, reference) {
        TypeReference::Named { symbol, .. }
            if symbol.is_valid()
                && program.symbols.get(*symbol).kind == SymbolKind::TypeParameter =>
        {
            Some(*symbol)
        }
        _ => None,
    };
    let Some(symbol) = parameter(declared) else {
        return declared;
    };
    let owner = program.symbols.get(symbol).parent;
    let applied = declared_type(program, expressions, receiver, depth)
        .and_then(|receiver| match peel(program, receiver) {
            TypeReference::Generic(generic) if generic.base_symbol == owner => Some(generic),
            _ => None,
        })
        .and_then(|generic| {
            let definition = program.data_definition_by_symbol(owner)?;
            let position = program
                .data_type_parameters(definition.type_parameters)
                .iter()
                .position(|parameter| parameter.symbol == symbol)?;
            program
                .child_type_references(generic.arguments)
                .get(position)
        });
    let Some(applied) = applied else {
        return declared;
    };
    let Some(symbol) = parameter(applied) else {
        return applied;
    };
    // The refinement whose result the receiver chain starts from.
    let mut root = receiver;
    let target = loop {
        match expressions.expression(root) {
            ExpressionNode::Member(member) => root = member.receiver,
            ExpressionNode::Borrow(borrow) => root = borrow.target,
            ExpressionNode::Name(path) if path.reserved_result_of.is_valid() => {
                break path.reserved_result_of;
            }
            _ => return applied,
        }
    };
    refined_member_return(program, target)
        .and_then(|(_, definition)| {
            let refines = definition.refines.as_ref()?;
            let refined = program.trait_definition(refines.symbol)?;
            let position = program
                .data_type_parameters(refined.type_parameters)
                .iter()
                .position(|parameter| parameter.symbol == symbol)?;
            program
                .child_type_references(refines.arguments)
                .get(position)
        })
        .unwrap_or(applied)
}

fn declared_field<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    receiver: &TypeReference,
    member: &TableMemberExpression,
) -> Option<&'program DataField> {
    let definition = resolved_data_definition_for_type(program, peel(program, receiver))?;
    declared_data_field(program, definition.symbol, member)
}

fn declared_data_field<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    symbol: SymbolHandle,
    member: &TableMemberExpression,
) -> Option<&'program DataField> {
    let definition = program.data_definitions.unique_by_symbol(symbol)?;
    if !exact_top_level_data_symbol(program, definition) {
        return None;
    }
    if let Some(selected) = &member.case_variant {
        let mut variants = program
            .data_members(definition.members)
            .iter()
            .filter_map(|node| {
                let DataMember::Variant(variant) = node else {
                    return None;
                };
                (variant.name.as_str() == selected.as_str()).then_some(variant)
            });
        let variant = variants.next()?;
        if variants.next().is_some()
            || !variant.symbol.is_valid()
            || program.symbols.get(variant.symbol).parent != definition.symbol
        {
            return None;
        }
        let mut payload = program
            .data_payload_fields(variant.payload)
            .iter()
            .filter(|field| {
                field.name.as_str() == member.member.as_str()
                    && exact_field_symbol(program, variant.symbol, field)
            });
        if let Some(field) = payload.next() {
            if payload.next().is_some()
                || (member.member_symbol.is_valid() && member.member_symbol != field.symbol)
            {
                return None;
            }
            return Some(field);
        }
    }
    let mut fields = program
        .data_members(definition.members)
        .iter()
        .filter_map(|node| {
            let DataMember::Field(field) = node else {
                return None;
            };
            (field.name.as_str() == member.member.as_str()
                && exact_field_symbol(program, definition.symbol, field))
            .then_some(field)
        });
    let Some(field) = fields.next() else {
        return member
            .case_variant
            .is_none()
            .then(|| sole_payload_field(program, definition, member))
            .flatten();
    };
    if fields.next().is_some()
        || (member.member_symbol.is_valid() && member.member_symbol != field.symbol)
    {
        return None;
    }
    Some(field)
}

/*
    `shape.at` written without its case names a payload field only
    when no common field and exactly one case declares that
    spelling. The member then carries that field's symbol, whose
    parent is the case, exactly as a record member carries its
    field. A spelling two cases share stays unresolved here, and
    whoever rejects or selects it today still does.
*/
fn sole_payload_field<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    definition: &resolved::data::DataDefinition,
    member: &TableMemberExpression,
) -> Option<&'program DataField> {
    let mut selected = None;
    for node in program.data_members(definition.members) {
        let DataMember::Variant(variant) = node else {
            continue;
        };
        for field in program.data_payload_fields(variant.payload) {
            if field.name.as_str() != member.member.as_str() {
                continue;
            }
            if selected.is_some() {
                return None;
            }
            selected = Some((variant, field));
        }
    }
    let (variant, field) = selected?;
    (variant.symbol.is_valid()
        && program.symbols.get(variant.symbol).parent == definition.symbol
        && exact_field_symbol(program, variant.symbol, field)
        && (!member.member_symbol.is_valid() || member.member_symbol == field.symbol))
        .then_some(field)
}

fn find_machine_state(
    program: &resolved::SymbolResolvedTrees,
    state_symbol: SymbolHandle,
) -> Option<&resolved::state::State> {
    if state_symbol.is_valid() {
        let parent = program.symbols.get(state_symbol).parent;
        if parent.is_valid()
            && program.symbols.get(parent).kind == SymbolKind::Machine
            && let Some(machine) = program.machines.by_symbol(parent)
        {
            for &handle in program.machine_state_handles(machine.states) {
                let state = program.machine_state(handle);
                if state.symbol == state_symbol {
                    return Some(state);
                }
            }
        }
    }
    program
        .tables
        .declarations
        .machine_states
        .iter()
        .find_map(|(_, state)| (state.symbol == state_symbol).then_some(state))
}

fn type_parameter_declared_type(
    parameter: &resolved::data::TypeParameter,
) -> Option<&TypeReference> {
    match &parameter.kind {
        resolved::data::TypeParameterKind::Const { type_reference }
        | resolved::data::TypeParameterKind::Value { type_reference } => Some(type_reference),
        _ => None,
    }
}

fn inferred_capture_type<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    expressions: &resolved::expression::ExpressionTable,
    symbol: SymbolHandle,
    depth: usize,
) -> Option<&'program TypeReference> {
    if !symbol.is_valid() {
        return None;
    }
    let declaration = program.symbols.get(symbol);
    if declaration.kind != SymbolKind::Local {
        return declared_symbol_type(program, symbol);
    }
    let state = find_machine_state(program, declaration.parent)?;
    let (local, declared_type_ref) = program.state_local(state, symbol)?;
    // A dispatch saves its subject in a local of its own, which
    // has the subject's type exactly as an inferred `let` has
    // its initializer's.
    if !local.type_is_inferred
        || !matches!(
            local.role,
            language_core::LocalBindingRole::Value
                | language_core::LocalBindingRole::DispatchSubject
        )
        || !local.initial_value.is_valid()
    {
        return Some(declared_type_ref);
    }
    declared_type(program, expressions, local.initial_value, depth + 1).or(Some(declared_type_ref))
}

pub(crate) fn declared_symbol_type(
    program: &resolved::SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> Option<&TypeReference> {
    if !symbol.is_valid() {
        return None;
    }
    let declaration = program.symbols.get(symbol);
    match declaration.kind {
        SymbolKind::TypeParameter => {
            if declaration.parent.is_valid() {
                match program.symbols.get(declaration.parent).kind {
                    SymbolKind::Data => {
                        if let Some(definition) =
                            program.data_definition_by_symbol(declaration.parent)
                            && let Some(parameter) = program
                                .data_type_parameters(definition.type_parameters)
                                .iter()
                                .find(|parameter| parameter.symbol == symbol)
                        {
                            return type_parameter_declared_type(parameter);
                        }
                    }
                    SymbolKind::Machine => {
                        if let Some(machine) = program.machines.by_symbol(declaration.parent)
                            && let Some(parameter) = program
                                .machine_type_parameters(machine)
                                .iter()
                                .find(|parameter| parameter.symbol == symbol)
                        {
                            return type_parameter_declared_type(parameter);
                        }
                    }
                    SymbolKind::Trait => {
                        if let Some(trait_def) = program.trait_definition(declaration.parent)
                            && let Some(parameter) = program
                                .data_type_parameters(trait_def.type_parameters)
                                .iter()
                                .find(|parameter| parameter.symbol == symbol)
                        {
                            return type_parameter_declared_type(parameter);
                        }
                    }
                    _ => {}
                }
            }
            program
                .tables
                .declarations
                .data_type_parameters
                .iter()
                .find_map(|(_, parameter)| {
                    (parameter.symbol == symbol)
                        .then(|| type_parameter_declared_type(parameter))
                        .flatten()
                })
        }
        SymbolKind::Parameter
            if program.symbols.get(declaration.parent).kind == SymbolKind::Domain =>
        {
            program.domain_definitions.iter().find_map(|domain| {
                (domain.symbol == declaration.parent && domain.subject_symbol == symbol)
                    .then_some(&domain.target_type)
            })
        }
        SymbolKind::Parameter
            if program.symbols.get(declaration.parent).kind == SymbolKind::Data =>
        {
            let definition = program.data_definition_by_symbol(declaration.parent)?;
            (definition.predicate_subject_symbol == symbol)
                .then_some(&definition.predicate_subject_type)
        }
        SymbolKind::Parameter
            if program.symbols.get(declaration.parent).kind == SymbolKind::Measure =>
        {
            let measure = program
                .measures
                .iter()
                .find(|measure| measure.symbol == declaration.parent)?;
            let parameter = measure.parameter.as_ref()?;
            (parameter.symbol == symbol).then_some(&parameter.type_reference)
        }
        SymbolKind::Parameter => {
            let parent_kind = declaration
                .parent
                .is_valid()
                .then(|| program.symbols.get(declaration.parent).kind);
            if parent_kind == Some(SymbolKind::State)
                && let Some(state) = find_machine_state(program, declaration.parent)
                && let Some(parameter) = program
                    .state_parameters(state.parameters)
                    .iter()
                    .find(|parameter| parameter.symbol == symbol)
            {
                return Some(&parameter.type_reference);
            }
            if parent_kind == Some(SymbolKind::Machine)
                && let Some(machine) = program.machines.by_symbol(declaration.parent)
            {
                for &handle in program.machine_state_handles(machine.states) {
                    let state = program.machine_state(handle);
                    if let Some(parameter) = program
                        .state_parameters(state.parameters)
                        .iter()
                        .find(|parameter| parameter.symbol == symbol)
                    {
                        return Some(&parameter.type_reference);
                    }
                }
            }
            let mathematical_parameter = || {
                program
                    .tables
                    .declarations
                    .mathematical_parameters
                    .iter()
                    .find_map(|(_, parameter)| {
                        if parameter.symbol != symbol {
                            return None;
                        }
                        match program
                            .tables
                            .declarations
                            .mathematical_types
                            .get(parameter.ty)
                        {
                            resolved::mathematical::MathematicalType::Ordinary(reference) => {
                                Some(reference)
                            }
                            _ => None,
                        }
                    })
            };
            if parent_kind == Some(SymbolKind::MathematicalDefinition) {
                return mathematical_parameter().or_else(|| {
                    program
                        .tables
                        .declarations
                        .state_parameters
                        .iter()
                        .find_map(|(_, parameter)| {
                            (parameter.symbol == symbol).then_some(&parameter.type_reference)
                        })
                });
            }
            program
                .tables
                .declarations
                .state_parameters
                .iter()
                .find_map(|(_, parameter)| {
                    (parameter.symbol == symbol).then_some(&parameter.type_reference)
                })
                .or_else(mathematical_parameter)
        }
        SymbolKind::Local => {
            let state = find_machine_state(program, declaration.parent)?;
            program
                .state_local(state, symbol)
                .map(|(_, declared_type)| declared_type)
        }
        SymbolKind::Field => {
            if let Some(definition) = program.data_definition_by_symbol(declaration.parent)
                && let Some(reference) = program.data_members(definition.members).iter().find_map(
                    |member| match member {
                        DataMember::Field(field)
                            if field.symbol == symbol
                                && exact_field_symbol(program, definition.symbol, field) =>
                        {
                            Some(&field.type_reference)
                        }
                        _ => None,
                    },
                )
            {
                return Some(reference);
            }
            for definition in &program.data_definitions {
                if let Some(reference) = program.data_members(definition.members).iter().find_map(
                    |member| match member {
                        DataMember::Field(field)
                            if field.symbol == symbol
                                && exact_field_symbol(program, definition.symbol, field) =>
                        {
                            Some(&field.type_reference)
                        }
                        _ => None,
                    },
                ) {
                    return Some(reference);
                }
            }
            None
        }
        _ => None,
    }
}

#[cfg(test)]
mod member_selection_tests {
    use super::finalize_authored_member_selection;
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId as Occurrence;
    use crate::source_state::{
        TypedTrees,
        data::{DataDefinition, DataField, DataMember, DataVariant},
        expression::{ExpressionHandle, ExpressionNode, TableMemberExpression},
        types::TypeReferenceNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

    fn members() -> (
        TypedTrees,
        [ExpressionHandle; 2],
        [Occurrence; 2],
        [SymbolHandle; 3],
    ) {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let owners = symbols.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Record")),
                (SymbolKind::Data, SymbolNameRef::Static("Sum")),
                (SymbolKind::Data, SymbolNameRef::Static("Other")),
            ],
        );
        let ordinary = symbols
            .insert_children(
                owners.handle_at(0),
                [(SymbolKind::Field, SymbolNameRef::Static("value"))],
            )
            .handle_at(0);
        let case = symbols
            .insert_children(
                owners.handle_at(1),
                [(SymbolKind::Variant, SymbolNameRef::Static("Item"))],
            )
            .handle_at(0);
        let payload = symbols
            .insert_children(case, [(SymbolKind::Field, SymbolNameRef::Static("value"))])
            .handle_at(0);
        let foreign = symbols
            .insert_children(
                owners.handle_at(2),
                [(SymbolKind::Field, SymbolNameRef::Static("value"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let fields = [ordinary, payload, foreign];
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let field = |symbol| DataField {
            symbol,
            name: "value".into(),
            type_reference: unit,
            ..Default::default()
        };
        for (owner, name, symbol) in [
            (owners.handle_at(0), "Record", ordinary),
            (owners.handle_at(2), "Other", foreign),
        ] {
            let members = program
                .tables
                .data_members
                .insert_many([DataMember::Field(field(symbol))]);
            program.push_data_definition(DataDefinition {
                symbol: owner,
                name: name.into(),
                members,
                ..Default::default()
            });
        }
        let mut variant = DataVariant {
            symbol: case,
            name: "Item".into(),
            ..Default::default()
        };
        program.push_data_payload_field(&mut variant, field(payload));
        let members = program
            .tables
            .data_members
            .insert_many([DataMember::Variant(variant)]);
        program.push_data_definition(DataDefinition {
            symbol: owners.handle_at(1),
            name: "Sum".into(),
            members,
            ..Default::default()
        });
        let expressions = [
            (owners.handle_at(0), "Record", ordinary),
            (owners.handle_at(1), "Sum", payload),
        ]
        .map(|(owner, name, member_symbol)| {
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: owner,
                    name: name.into(),
                });
            let receiver = program
                .expression_table
                .insert(ExpressionNode::ZeroValue(reference));
            program
                .expression_table
                .insert(ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    selection: crate::source_state::expression::MemberSelection::Field(
                        member_symbol,
                    ),
                    member: "value".into(),
                    case_variant: None,
                }))
        });
        let occurrences = expressions.map(|expression| {
            let occurrence = program
                .record_late_bound_authored_declaration_selection(
                    source_text::SourceSpan::default(),
                    Exposure::PrivateImplementation,
                    Kind::MemberAccess,
                    Binding::CheckedMember,
                )
                .unwrap();
            program
                .expression_table
                .attach_authored_selection_occurrences(expression, [occurrence]);
            occurrence
        });
        (program, expressions, occurrences, fields)
    }

    #[test]
    fn selected_fields_complete_their_own_occurrences_and_copies() {
        let (mut program, expressions, occurrences, fields) = members();
        let unresolved_source = program.authored_declaration_selections().clone();
        for ((expression, occurrence), selected) in
            expressions.into_iter().zip(occurrences).zip(fields)
        {
            let before = *program
                .authored_declaration_selections()
                .get(occurrence)
                .unwrap();
            finalize_authored_member_selection(&mut program, expression).unwrap();
            let after = *program
                .authored_declaration_selections()
                .get(occurrence)
                .unwrap();
            assert_eq!(after.occurrence_id(), before.occurrence_id());
            assert_eq!(after.source_span(), before.source_span());
            assert_eq!(after.exposure(), before.exposure());
            assert_eq!(after.compiler_partition(), before.compiler_partition());
            assert_eq!(after.kind(), before.kind());
            assert_eq!(
                after.target().as_resolved().unwrap().selected_symbol(),
                selected
            );
            let copy = program.expression_table.copy_graph(None, expression).root;
            assert_eq!(
                program
                    .expression_table
                    .authored_selection_occurrences(copy)
                    .collect::<Vec<_>>(),
                [occurrence]
            );
            finalize_authored_member_selection(&mut program, copy).unwrap();
            assert_eq!(
                *program
                    .authored_declaration_selections()
                    .get(occurrence)
                    .unwrap(),
                after
            );
        }
        let (continued, _) = unresolved_source
            .replace_prefix_and_rebase_suffix(
                occurrences.len(),
                program.authored_declaration_selections(),
            )
            .unwrap();
        assert_eq!(
            continued.rows(),
            program.authored_declaration_selections().rows()
        );
    }

    #[test]
    fn changed_stale_and_unresolved_fields_cannot_complete_an_occurrence() {
        let (mut program, expressions, occurrences, fields) = members();
        let stale_expression = ExpressionHandle::from_parts(
            expressions[0].arena_index(),
            expressions[0].generation() + 1,
        );
        assert!(
            finalize_authored_member_selection(&mut program, stale_expression)
                .unwrap_err()
                .message
                .contains("stale expression")
        );
        finalize_authored_member_selection(&mut program, expressions[0]).unwrap();
        let ExpressionNode::Member(member) =
            program.expression_table.expression_mut(expressions[0])
        else {
            panic!("member")
        };
        member.selection = crate::source_state::expression::MemberSelection::Field(fields[2]);
        assert!(
            finalize_authored_member_selection(&mut program, expressions[0])
                .unwrap_err()
                .message
                .contains("changes its already-selected field")
        );
        let ExpressionNode::Member(member) =
            program.expression_table.expression_mut(expressions[0])
        else {
            panic!("member")
        };
        member.selection = crate::source_state::expression::MemberSelection::CollectionMeasure(
            crate::declaration_selection::CollectionMeasure::Length,
        );
        assert!(
            finalize_authored_member_selection(&mut program, expressions[0])
                .unwrap_err()
                .message
                .contains("changes its selected collection observation")
        );
        let ExpressionNode::Member(member) =
            program.expression_table.expression_mut(expressions[0])
        else {
            panic!("member")
        };
        member.selection = crate::source_state::expression::MemberSelection::Field(
            SymbolHandle::from_parts(fields[0].arena_index(), fields[0].generation() + 1),
        );
        assert!(
            finalize_authored_member_selection(&mut program, expressions[0])
                .unwrap_err()
                .message
                .contains("stale")
        );
        let ExpressionNode::Member(member) =
            program.expression_table.expression_mut(expressions[1])
        else {
            panic!("member")
        };
        member.selection = crate::source_state::expression::MemberSelection::Unresolved;
        finalize_authored_member_selection(&mut program, expressions[1]).unwrap();
        assert_eq!(
            program
                .authored_declaration_selections()
                .get(occurrences[1])
                .unwrap()
                .target(),
            Target::LateBound(Binding::CheckedMember)
        );
    }
}
