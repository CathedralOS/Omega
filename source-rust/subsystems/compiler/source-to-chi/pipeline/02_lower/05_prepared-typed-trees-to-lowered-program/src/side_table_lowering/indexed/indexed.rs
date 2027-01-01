// Value-indexed recursive sums (`data Family<ValueParams..., TypeParams...>`)
// are mathematical families whose runtime representation carries only the
// scalar indices, never the inductive tree itself.
//
// `declare` validates a family declaration, extracts its integer index
// parameters and recursive child projections (`FamilyChild`), temporarily
// pushes a synthetic `RecordType` onto `context.records` so
// `contracts::indexed_clauses` can resolve case/field identities (then pops it
// immediately so it never enters the executable record graph), and registers a
// `FamilyRecord` in `context.indexed.records`. Its submodules complete the
// lowering side: `evidence::EvidenceScope` tracks erased evidence applications
// across formals, locals, constructors, and identity transfers; `induction`
// validates structural induction theorems and records `FamilyTheorem` case and
// unsigned-rank obligations.

// Scope boundary: this module only declares families and records construction
// and induction obligations. Stage 06 proves the resulting kernel laws, case
// obligations, and rank inequalities using the same kernel signature builder as
// the tree reader.

mod evidence;
mod induction;

pub(super) use evidence::EvidenceScope;
pub(super) use induction::{is_theorem, prepare};

use super::context::{LoweredRecordMetadata, SideTableContext};
use super::contracts;
use crate::Unserved;
use crate::body::{CaseType, RecordField, RecordType, StorageShape, ValueType};
use crate::read::families::{
    FamilyCase, FamilyChild, FamilyDomain, FamilyRecord, FamilyTerm, FamilyValue,
};
use language_core::BindingRelevance;
use semantic_vocabulary::{
    MachineId, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use symbols::SymbolHandle;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
};
use syntax_trees::item::{DataDefinition, DataMember, Machine, State, TypeParameterKind};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use terminal_check_tables::{Checked, Refusal};

fn unsupported(id: MachineId, detail: &'static str) -> Refusal {
    Unserved::Type(detail).at_machine(id)
}

pub(super) fn machine_symbol(id: MachineId) -> SymbolHandle {
    SymbolHandle::from_parts(id.get() as u32, 1)
}

fn name(syntax: &SyntaxTrees, expression: ExpressionHandle) -> Option<&str> {
    if !expression.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expression) else {
        return None;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(ident.as_str(syntax))
}

fn argument_name(syntax: &SyntaxTrees, reference: TypeReferenceHandle) -> Option<&str> {
    if !reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
        TypeReferenceNode::ConstExpression(expression) => name(syntax, *expression),
        _ => None,
    }
}

fn arguments(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
) -> Option<&[TypeReferenceHandle]> {
    if !reference.is_valid() {
        return None;
    }
    let TypeReferenceNode::Generic { arguments, .. } =
        syntax.type_references.type_reference(reference)
    else {
        return None;
    };
    Some(syntax.type_references.type_reference_handles(*arguments))
}

fn owner(context: &SideTableContext<'_>, reference: TypeReferenceHandle) -> Option<u32> {
    let row = context
        .typed
        .type_pool
        .row(context.type_reference_type(reference)?)?;
    (row.kind == typed_trees::side_table::TypeKind::GenericInstance).then_some(row.data_first)
}

pub(super) fn family(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
) -> Option<usize> {
    if context.indexed.records.is_empty() || !reference.is_valid() {
        return None;
    }
    let symbol = SymbolHandle::from_parts(owner(context, reference)?, 1);
    context
        .indexed
        .records
        .iter()
        .position(|record| record.declaration == symbol)
}

fn value(
    context: &SideTableContext<'_>,
    id: MachineId,
    name: &str,
    reference: TypeReferenceHandle,
    field: Option<StructuralFieldId>,
) -> Checked<FamilyValue> {
    let integer = context
        .type_reference_type(reference)
        .and_then(|ty| context.integer_type(ty))
        .ok_or_else(|| unsupported(id, "non-integer family index or payload"))?;
    Ok(FamilyValue {
        name: std::sync::Arc::from(name),
        domain: FamilyDomain::Integer(integer),
        field,
    })
}

fn parameters(
    context: &SideTableContext<'_>,
    id: MachineId,
    parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
) -> Checked<Vec<FamilyValue>> {
    let mut values = Vec::new();
    for parameter in context.syntax.items.type_parameters(parameters) {
        match parameter.kind {
            TypeParameterKind::Value { type_reference } => values.push(value(
                context,
                id,
                parameter.name.as_str(context.syntax),
                type_reference,
                None,
            )?),
            TypeParameterKind::Type => {}
            _ => return Err(unsupported(id, "unsupported parameter of indexed family")),
        }
    }
    Ok(values)
}

pub(super) fn declare(
    context: &mut SideTableContext<'_>,
    id: MachineId,
    symbol: u32,
    data: &DataDefinition,
) -> Checked<()> {
    let syntax = context.syntax;
    let params = syntax.items.type_parameters(data.type_parameters);
    let members = syntax.items.data_members(data.members);
    let has_integer_value_params = params
        .iter()
        .any(|param| matches!(param.kind, TypeParameterKind::Value { .. }))
        && params.iter().all(|param| match param.kind {
            TypeParameterKind::Value { type_reference } => context
                .type_reference_type(type_reference)
                .and_then(|ty| context.integer_type(ty))
                .is_some(),
            TypeParameterKind::Type => true,
            TypeParameterKind::Const { .. }
            | TypeParameterKind::Implementation
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => false,
        });
    if !has_integer_value_params
        || !members.iter().any(|member| matches!(member, DataMember::Variant(variant)
            if syntax.items.data_payload_fields(variant.payload).iter().any(|field| owner(context,field.type_reference)==Some(symbol)))) {
        return Ok(());
    }
    let invalid = || unsupported(id, "unsupported indexed family declaration");
    if data.supply_mode != language_core::DataSupplyMode::CheckedShape
        || data.quotient.is_some()
        || data.access_policy.is_some()
        || !data.lifetime_parameters.is_empty()
    {
        return Err(invalid());
    }
    let indices = parameters(context, id, data.type_parameters)?;
    let mut types = Vec::new();
    for (position, param) in params.iter().enumerate() {
        if matches!(param.kind, TypeParameterKind::Type) {
            types.push((position as u32, SymbolHandle::invalid()));
        }
    }
    let mut cases = Vec::new();
    let mut shape = Vec::new();
    let mut metadata = LoweredRecordMetadata {
        owner: symbol_resolved_trees::SymbolId::new(symbol),
        ..Default::default()
    };
    let mut next_field = 1;
    for member in members {
        let DataMember::Variant(variant) = member else {
            return Err(invalid());
        };
        if !variant.requires_facts.is_empty()
            || metadata
                .case_names
                .iter()
                .any(|name| name.as_ref() == variant.name.as_str(syntax))
        {
            return Err(invalid());
        }
        let case = StructuralCaseId::new(cases.len() as u64 + 1).ok_or_else(invalid)?;
        let case_name = variant.name.as_str(syntax).to_owned();
        let mut payload: Vec<FamilyValue> = Vec::new();
        let mut children = Vec::new();
        let mut fields = Vec::new();
        let mut names = Vec::new();
        for field in syntax.items.data_payload_fields(variant.payload) {
            if field.mathematical_type.is_some() {
                return Err(invalid());
            }
            let reference = field.type_reference;
            if owner(context, reference) == Some(symbol) {
                if field.relevance != BindingRelevance::Erased {
                    return Err(invalid());
                }
                let args = arguments(syntax, reference).ok_or_else(invalid)?;
                if args.len() != params.len() {
                    return Err(invalid());
                }
                let mut at = Vec::new();
                for (param, &arg) in params.iter().zip(args) {
                    let arg_name = argument_name(syntax, arg).ok_or_else(invalid)?;
                    if matches!(param.kind, TypeParameterKind::Type) {
                        if arg_name != param.name.as_str(syntax) {
                            return Err(invalid());
                        }
                    } else {
                        let position = payload
                            .iter()
                            .position(|field| field.name.as_ref() == arg_name)
                            .ok_or_else(invalid)?;
                        if payload[position].integer() != indices[at.len()].integer() {
                            return Err(invalid());
                        }
                        at.push(FamilyTerm::Payload(position as u32));
                    }
                }
                children.push(FamilyChild { at });
            } else if types.iter().any(|&(position, _)| {
                argument_name(syntax, reference)
                    == Some(params[position as usize].name.as_str(syntax))
            }) {
                // Type-parameter payload fields are omitted from the mathematical family.
            } else {
                let field_id = StructuralFieldId::new(next_field).ok_or_else(invalid)?;
                next_field += 1;
                let field_name = field.name.as_str(syntax);
                let scalar = value(context, id, field_name, reference, Some(field_id))?;
                names.push(field_name.to_owned());
                fields.push(RecordField {
                    id: field_id,
                    identity: std::sync::Arc::from(field_name),
                    value_type: ValueType::plain(ScalarType::Integer(
                        scalar.integer().ok_or_else(invalid)?,
                    )),
                    byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
                });
                payload.push(scalar);
            }
        }
        let case_name_arc: std::sync::Arc<str> = std::sync::Arc::from(case_name.as_str());
        metadata
            .case_names
            .push(std::sync::Arc::clone(&case_name_arc));
        metadata.case_field_names.push_case(names);
        shape.push(CaseType {
            id: case,
            identity: std::sync::Arc::clone(&case_name_arc),
            fields: std::sync::Arc::from(fields),
        });
        cases.push(FamilyCase {
            name: case_name_arc,
            case,
            payload,
            children,
        });
    }
    // The clause reader needs a subject with case/field identities. Its
    // projections are proof variables, never members of the executable graph.
    let identity: std::sync::Arc<str> = std::sync::Arc::from(data.name.as_str(syntax));
    let subject = context.records.push(RecordType::structural(
        std::sync::Arc::clone(&identity),
        crate::body::source_multiplicity(data.properties.multiplicity),
        StorageShape::Sum(std::sync::Arc::from(shape)),
    ));
    context.record_metadata.push(metadata);
    let clauses =
        contracts::indexed_clauses(context, id, &indices, None, Some((subject, data)), None);
    context.records.pop();
    context.record_metadata.pop();
    let record =
        StructuralTypeId::new(context.indexed.records.len() as u64 + 1).ok_or_else(invalid)?;
    context.indexed.names.push(identity);
    context.indexed.records.push(FamilyRecord {
        record,
        declaration: SymbolHandle::from_parts(symbol, 1),
        indices,
        types,
        cases,
        requires: clauses?,
    });
    Ok(())
}

fn static_arguments<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a TableCallExpression,
) -> &'a [StaticMachineArgument] {
    if call.machine_arguments.is_empty()
        && call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        &application.arguments
    } else {
        &call.machine_arguments
    }
}

fn static_name<'a>(
    syntax: &'a SyntaxTrees,
    argument: &'a StaticMachineArgument,
) -> Option<&'a str> {
    if let [ident] = argument.path.as_ref() {
        Some(ident.as_str(syntax))
    } else {
        argument_name(syntax, argument.type_reference)
    }
}

fn single_state<'a>(syntax: &'a SyntaxTrees, machine: &Machine) -> Option<&'a State> {
    let [state] = syntax.items.state_handles(machine.states) else {
        return None;
    };
    Some(syntax.items.state(*state))
}

fn case_position(
    context: &SideTableContext<'_>,
    family: usize,
    expression: ExpressionHandle,
) -> Option<usize> {
    let record = context.indexed.records.get(family)?;
    let symbol = context
        .resolved
        .expression_symbol(context.dense_index, expression)?;
    let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
    (owner.raw() == record.declaration.arena_index() && (ordinal as usize) < record.cases.len())
        .then_some(ordinal as usize)
}

fn variant<'a>(
    context: &'a SideTableContext<'_>,
    index: usize,
    case: usize,
) -> Option<&'a syntax_trees::item::DataVariant> {
    let data = declaration(context, index)?;
    match context.syntax.items.data_members(data.members).get(case)? {
        DataMember::Variant(variant) => Some(variant),
        _ => None,
    }
}

fn declaration<'a>(context: &'a SideTableContext<'_>, index: usize) -> Option<&'a DataDefinition> {
    let record = context.indexed.records.get(index)?;
    let handle = context.item_for_symbol(record.declaration.arena_index())?;
    context.syntax.items.item(handle).as_data()
}
