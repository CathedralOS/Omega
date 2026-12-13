//! Coverage-subject identity, declared type lookup, and type-reference comparison.

use std::borrow::Cow;

use arena::HandleSpan;
use symbols::SymbolHandle;

use super::DispatchScope;
use super::storage_stability::{
    builtin_binary_subject, builtin_conversion_type, builtin_operand, nominal_member_field,
    selected_member_type, symbol_key,
};
use crate::expressions::call_results::declared_call_return;
use crate::source_resolved as resolved;
use resolved::SymbolResolvedTrees;
use resolved::data::{DataDefinition, DataMember};
use resolved::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, TableNamePath};
use resolved::name::DiagnosticName;
use resolved::types::TypeReference;

pub(super) fn flatten_binary(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    operator: BinaryOperator,
    leaves: &mut Vec<ExpressionHandle>,
) {
    if let ExpressionNode::Binary(binary) = program.tables.bodies.expressions.expression(expression)
        && binary.operator == operator
    {
        let (left, right) = (binary.left, binary.right);
        flatten_binary(program, left, operator, leaves);
        flatten_binary(program, right, operator, leaves);
        return;
    }
    leaves.push(expression);
}

pub(super) fn same_coverage_subject(
    scope: &DispatchScope<'_>,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> bool {
    let program = scope.program;
    // An expression handle names syntax, not one runtime evaluation. In
    // particular, even the same call node can run again in another guard.
    if !program.tables.bodies.expressions.expression_is_valid(left)
        || !program.tables.bodies.expressions.expression_is_valid(right)
    {
        return false;
    }

    let expressions = &program.tables.bodies.expressions;
    match (expressions.expression(left), expressions.expression(right)) {
        (ExpressionNode::Boolean(left), ExpressionNode::Boolean(right)) => left == right,
        (ExpressionNode::Integer(left), ExpressionNode::Integer(right)) => left == right,
        (ExpressionNode::Float(left), ExpressionNode::Float(right)) => left == right,
        (ExpressionNode::String(left), ExpressionNode::String(right)) => left == right,
        (ExpressionNode::Name(left), ExpressionNode::Name(right)) => {
            if !live_symbol(program, left.symbol)
                || left.symbol != right.symbol
                || left.head_symbol != right.head_symbol
                || left.static_application.is_valid()
                || right.static_application.is_valid()
                || left.reserved_result_of != right.reserved_result_of
            {
                return false;
            }
            let left_members = expressions.name_path_member_symbols(left.member_symbols);
            (left.head_symbol == left.symbol
                || left.members.count() == left.member_symbols.count()
                    && right.members.count() == right.member_symbols.count()
                    && left_members
                        .iter()
                        .all(|symbol| live_symbol(program, *symbol)))
                && left_members == expressions.name_path_member_symbols(right.member_symbols)
        }
        (ExpressionNode::Member(left), ExpressionNode::Member(right)) => {
            let left_symbol = coverage_member_symbol(scope, left);
            live_symbol(program, left_symbol)
                && left_symbol == coverage_member_symbol(scope, right)
                && left.case_variant == right.case_variant
                && same_coverage_subject(scope, left.receiver, right.receiver)
        }
        (ExpressionNode::Indexed(left), ExpressionNode::Indexed(right)) => {
            builtin_index_element_type(scope, left).is_some()
                && same_coverage_subject(scope, left.collection, right.collection)
                && same_coverage_subject(scope, left.index, right.index)
        }
        (ExpressionNode::Unary(left), ExpressionNode::Unary(right)) => {
            left.operator == right.operator
                && same_coverage_subject(scope, left.operand, right.operand)
        }
        (ExpressionNode::Binary(left), ExpressionNode::Binary(right)) => {
            builtin_binary_subject(scope, left)
                && left.operator == right.operator
                && left.policy == right.policy
                && same_coverage_subject(scope, left.left, right.left)
                && same_coverage_subject(scope, left.right, right.right)
        }
        (ExpressionNode::Membership(left), ExpressionNode::Membership(right)) => {
            left.domain_symbol == right.domain_symbol
                && left.case_type_symbol == right.case_type_symbol
                && left.case_symbol == right.case_symbol
                && (live_symbol(program, left.domain_symbol)
                    || live_symbol(program, left.case_type_symbol)
                        && live_symbol(program, left.case_symbol))
                && same_coverage_subject(scope, left.value, right.value)
        }
        (ExpressionNode::SavedSubject(left), ExpressionNode::SavedSubject(right)) => {
            left.capture.is_valid()
                && left.capture == right.capture
                && left.component == right.component
                && left.pattern_head == right.pattern_head
        }
        (ExpressionNode::Cast(left), ExpressionNode::Cast(right)) => {
            builtin_conversion_type(program, left)
                .is_some_and(|left_type| Some(left_type) == builtin_conversion_type(program, right))
                && left.domain == right.domain
                && same_coverage_subject(scope, left.value, right.value)
        }
        // A call's declaration and complete application identify what runs,
        // never the value of two separate invocations. Bind its result or
        // use a dispatch capture before asking coverage to share it.
        (ExpressionNode::Call(_), ExpressionNode::Call(_)) => false,
        _ => false,
    }
}

pub(super) fn live_symbol(program: &SymbolResolvedTrees, symbol: SymbolHandle) -> bool {
    program.symbols.symbols().nodes().is_valid(symbol)
}

pub(super) fn subject_data_index(
    scope: &DispatchScope<'_>,
    subject: ExpressionHandle,
) -> Option<usize> {
    let type_reference = subject_declared_type(scope, subject);
    type_reference
        .as_deref()
        .and_then(|t| data_index_for_type(scope, t))
}

pub(super) fn subject_declared_type<'program>(
    scope: &DispatchScope<'program>,
    subject: ExpressionHandle,
) -> Option<Cow<'program, TypeReference>> {
    let expressions = &scope.program.tables.bodies.expressions;

    match expressions.expression(subject) {
        ExpressionNode::Member(member) => selected_member_type(scope, member).map(Cow::Borrowed),
        ExpressionNode::Boolean(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Unary(resolved::expression::TableUnaryExpression {
            operator: resolved::expression::UnaryOperator::LogicalNot,
            ..
        })
        | ExpressionNode::Binary(resolved::expression::TableBinaryExpression {
            operator:
                BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::And
                | BinaryOperator::Or,
            ..
        }) => Some(Cow::Owned(TypeReference::Named {
            symbol: scope
                .program
                .symbols
                .builtin_atom_symbol(symbols::BuiltinTypeAtom::Bool)?,
            name: DiagnosticName::generated("bool"),
            supplied_operand_owner: Default::default(),
        })),
        ExpressionNode::Unary(unary)
            if unary.operator == resolved::expression::UnaryOperator::Dereference =>
        {
            let operand = subject_declared_type(scope, unary.operand)?;
            let TypeReference::Reference(reference) = operand.as_ref() else {
                return None;
            };
            Some(Cow::Borrowed(
                scope.program.child_type_reference(reference.referee),
            ))
        }
        ExpressionNode::Indexed(indexed) => {
            builtin_index_element_type(scope, indexed).map(Cow::Borrowed)
        }
        ExpressionNode::Name(path) => name_declared_type(scope, path),
        ExpressionNode::Call(call) if call.target_symbol.is_valid() => {
            declared_call_return(scope.program, call.target_symbol).map(Cow::Borrowed)
        }
        ExpressionNode::SavedSubject(saved) => {
            subject_declared_type(scope, expressions.match_subject(saved.capture).subject)
        }
        _ => None,
    }
}

pub(super) fn builtin_index_element_type<'program>(
    scope: &DispatchScope<'program>,
    indexed: &resolved::expression::TableIndexedExpression,
) -> Option<&'program TypeReference> {
    let collection = subject_declared_type(scope, indexed.collection)?;
    let mut reference = collection.as_ref();
    loop {
        match reference {
            TypeReference::Reference(borrow) => {
                reference = scope.program.child_type_reference(borrow.referee)
            }
            TypeReference::AliasUse { expansion, .. } => reference = expansion,
            TypeReference::FixedArray(array) => {
                let element = scope.program.child_type_reference(array.element_type);
                return (element.primitive_type(&scope.program.symbols).is_some()
                    && builtin_operand(scope, indexed.index))
                .then_some(element);
            }
            TypeReference::Slice(slice) => {
                let element = scope.program.child_type_reference(slice.element_type);
                return (element.primitive_type(&scope.program.symbols).is_some()
                    && builtin_operand(scope, indexed.index))
                .then_some(element);
            }
            _ => return None,
        }
    }
}

pub(super) fn coverage_member_symbol(
    scope: &DispatchScope<'_>,
    member: &resolved::expression::TableMemberExpression,
) -> SymbolHandle {
    if live_symbol(scope.program, member.member_symbol) {
        member.member_symbol
    } else {
        declared_member_field(scope, member)
            .or_else(|| nominal_member_field(scope, member))
            .map_or_else(SymbolHandle::invalid, |field| field.symbol)
    }
}

/// Typing supplies a receiver's selected carrier when resolution could not
/// name its member yet. Coverage and type discovery use that same unique
/// field declaration, never the member's leaf spelling as an identity.
pub(super) fn declared_member_field<'program>(
    scope: &DispatchScope<'program>,
    member: &resolved::expression::TableMemberExpression,
) -> Option<&'program resolved::data::DataField> {
    let program = scope.program;
    let receiver = subject_declared_type(scope, member.receiver)?;
    let definition = &program.data_definitions[data_index_for_type(scope, &receiver)?];
    declared_field_in(program, definition, member)
}

pub(super) fn declared_field_in<'program>(
    program: &'program SymbolResolvedTrees,
    definition: &DataDefinition,
    member: &resolved::expression::TableMemberExpression,
) -> Option<&'program resolved::data::DataField> {
    let mut fields = program
        .data_members(definition.members)
        .iter()
        .filter_map(|member_| match member_ {
            DataMember::Field(field) if field.name == member.member => Some(field),
            _ => None,
        });
    match (fields.next(), fields.next()) {
        (Some(field), None)
            if !member.member_symbol.is_valid() || member.member_symbol == field.symbol =>
        {
            Some(field)
        }
        _ => None,
    }
}

pub(super) fn name_declared_type<'program>(
    scope: &DispatchScope<'program>,
    path: &TableNamePath,
) -> Option<Cow<'program, TypeReference>> {
    let parameters = scope.program.state_parameters(scope.state.parameters);
    for (slot, symbol) in [path.symbol, path.head_symbol].into_iter().enumerate() {
        if !symbol.is_valid() || (slot == 1 && symbol == path.symbol) {
            continue;
        }
        if let Some(position) =
            crate::source_resolved::lookup_indexes::parameter_position(parameters, symbol)
            && let Some(parameter) = parameters.get(position as usize)
            && parameter.symbol == symbol
        {
            return Some(Cow::Borrowed(&parameter.type_reference));
        }
        if let Some((local, declared_type)) = scope.program.state_local(scope.state, symbol) {
            if local.is_operand_capture || local.type_is_inferred {
                return subject_declared_type(scope, local.initial_value)
                    .or(Some(Cow::Borrowed(declared_type)));
            }
            return Some(Cow::Borrowed(declared_type));
        }
        if let Some(declaration) = scope.program.const_declaration(symbol) {
            return declaration.declared_type.as_ref().map(Cow::Borrowed);
        }
        if let Some(type_reference) = field_declared_type(scope, symbol) {
            return Some(Cow::Borrowed(type_reference));
        }
    }
    None
}

pub(super) fn field_declared_type<'program>(
    scope: &DispatchScope<'program>,
    symbol: SymbolHandle,
) -> Option<&'program TypeReference> {
    if !symbol.is_valid() {
        return None;
    }
    for owned in scope.program.machine_owned_data(scope.machine.owned_data) {
        if owned.symbol == symbol {
            return Some(&owned.type_reference);
        }
    }
    if !live_symbol(scope.program, symbol) {
        return None;
    }
    let parent = scope.program.symbols.get(symbol).parent;
    if !live_symbol(scope.program, parent) {
        return None;
    }
    let owner = if scope.program.symbols.get(parent).kind == symbols::SymbolKind::Variant {
        scope.program.symbols.get(parent).parent
    } else {
        parent
    };
    let definition = scope.program.data_definitions.by_symbol(owner)?;
    if definition.symbol != owner {
        return None;
    }
    for member in scope.program.data_members(definition.members) {
        match member {
            DataMember::Field(field) if field.symbol == symbol && parent == owner => {
                return Some(&field.type_reference);
            }
            DataMember::Variant(variant) if variant.symbol == parent => {
                return scope
                    .program
                    .data_payload_fields(variant.payload)
                    .iter()
                    .find(|field| field.symbol == symbol)
                    .map(|field| &field.type_reference);
            }
            _ => {}
        }
    }
    None
}

/// Sorted index of generic data instantiations keyed by `(base_symbol_key, definition_index)`.
/// Built lazily once per exhaustiveness pass so `data_index_for_type` probes only instances of
/// the requested base declaration in O(log G + k) instead of scanning all `data_definitions`.
pub(super) struct GenericDataInstanceIndex {
    entries: Vec<((u32, u32), usize)>,
}

impl GenericDataInstanceIndex {
    pub(super) fn from_program(program: &SymbolResolvedTrees) -> Self {
        let mut entries = Vec::new();
        for (definition_index, definition) in program.data_definitions.iter().enumerate() {
            if let Some(base_symbol) = generic_base_symbol(definition) {
                entries.push((symbol_key(base_symbol), definition_index));
            }
        }
        entries.sort_unstable();
        Self { entries }
    }

    pub(super) fn find_instance(
        &self,
        program: &SymbolResolvedTrees,
        base_symbol: SymbolHandle,
        arguments: HandleSpan<TypeReference>,
    ) -> Option<usize> {
        let target_key = symbol_key(base_symbol);
        let start = self
            .entries
            .partition_point(|&(base_key, _)| base_key < target_key);
        for &(base_key, definition_index) in &self.entries[start..] {
            if base_key != target_key {
                break;
            }
            if let Some(TypeReference::Generic(instance)) =
                &program.data_definitions[definition_index].generic_instance
                && instance.base_symbol == base_symbol
                && type_arguments_equal(program, instance.arguments, arguments)
            {
                return Some(definition_index);
            }
        }
        None
    }
}

pub(super) fn data_index_for_type(
    scope: &DispatchScope<'_>,
    type_reference: &TypeReference,
) -> Option<usize> {
    let program = scope.program;
    match type_reference {
        TypeReference::Named { symbol, .. } => program
            .data_definitions
            .position_by_symbol(*symbol)
            .map(|position| position as usize),
        TypeReference::Generic(generic) => {
            let generic_index = scope
                .generic_instances
                .get_or_init(|| GenericDataInstanceIndex::from_program(program));
            generic_index.find_instance(program, generic.base_symbol, generic.arguments)
        }
        TypeReference::Reference(reference) => {
            data_index_for_type(scope, program.child_type_reference(reference.referee))
        }
        TypeReference::Constrained(constrained) => {
            data_index_for_type(scope, program.child_type_reference(constrained.base_type))
        }
        _ => None,
    }
}

pub(super) fn generic_base_symbol(definition: &DataDefinition) -> Option<SymbolHandle> {
    match &definition.generic_instance {
        Some(TypeReference::Generic(application)) => Some(application.base_symbol),
        _ => None,
    }
}

pub(super) fn type_arguments_equal(
    program: &SymbolResolvedTrees,
    left: HandleSpan<TypeReference>,
    right: HandleSpan<TypeReference>,
) -> bool {
    let left = program.child_type_references(left);
    let right = program.child_type_references(right);
    left.len() == right.len()
        && left
            .iter()
            .zip(right.iter())
            .all(|(left, right)| type_references_equal(program, left, right))
}

pub(super) fn type_references_equal(
    program: &SymbolResolvedTrees,
    left: &TypeReference,
    right: &TypeReference,
) -> bool {
    match (left, right) {
        (TypeReference::Named { symbol: left, .. }, TypeReference::Named { symbol: right, .. }) => {
            left == right
        }
        (TypeReference::Generic(left), TypeReference::Generic(right)) => {
            left.base_symbol == right.base_symbol
                && type_arguments_equal(program, left.arguments, right.arguments)
        }
        (TypeReference::Reference(left), TypeReference::Reference(right)) => type_references_equal(
            program,
            program.child_type_reference(left.referee),
            program.child_type_reference(right.referee),
        ),
        (TypeReference::Constrained(left), TypeReference::Constrained(right)) => {
            type_references_equal(
                program,
                program.child_type_reference(left.base_type),
                program.child_type_reference(right.base_type),
            )
        }
        _ => left == right,
    }
}
