use crate::source_state::TypedTrees;
use crate::source_state::domain::DomainDefinition;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::types::TypeReferenceNode;
use symbols::{BuiltinTypeAtom, SymbolHandle};

pub use semantic_vocabulary::byte_predicates::ByteSequencePredicate;

pub fn byte_predicate_call(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> Option<(ByteSequencePredicate, ExpressionHandle)> {
    if !program.expression_table.expression_is_valid(expression) {
        return None;
    }
    let call = program.expression_table.call_node(expression)?;
    // Optional handles have one exact absent sentinel. A partial or
    // stale handle is present malformed custody, not an omitted input.
    if !program
        .symbols
        .symbols()
        .nodes()
        .is_valid(call.target_symbol)
        || (call.receiver != ExpressionHandle::invalid()
            && !program.expression_table.expression_is_valid(call.receiver))
    {
        return None;
    }
    if !program.call_has_no_runtime_receiver_for_target(call)
        || call.runtime_call.is_some()
        || !call.machine_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || call.requirement_application != Default::default()
        || call.exact_coercion_target != Default::default()
        || call.build_selection != Default::default()
        || call.static_machine_parameter != Default::default()
        || call.static_requirement_dispatch.is_some()
        || call.quotient_operation.is_some()
        || call.private_layout_operation.is_some()
        || call.installed_interrupt_operation.is_some()
        || call.layout_query.is_some()
        || call.native_code_layout.is_some()
        || call.operational_acknowledgement != Default::default()
    {
        return None;
    }
    let (declaration, predicate) = byte_observation_declaration(program, call.target_symbol)?;
    let entry = program
        .machine_states(program.machine_by_symbol(declaration)?)
        .first()?
        .symbol;
    let names_target =
        |symbol| symbol == call.target_symbol || symbol == declaration || symbol == entry;
    if let Some(binding) = call.authored_call_binding
        && (binding.selected != call.target_symbol || binding.original != binding.selected)
    {
        return None;
    }
    if let Some(occurrence) = call.authored_call_selection {
        let selected = program.authored_declaration_selections().get(occurrence)?;
        if !matches!(selected.target(), crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(resolved)
            if names_target(resolved.selected_symbol()))
        {
            return None;
        }
    }
    if call.authored_machine_application != Default::default() {
        if !program
            .expression_table
            .static_machine_application_is_valid(call.authored_machine_application)
        {
            return None;
        }
        let application = program
            .expression_table
            .static_machine_application(call.authored_machine_application);
        if !application.arguments.is_empty()
            || !application.selected_machine_arguments.is_empty()
            || !application.input_selections.is_empty()
            || !application.bindings.is_empty()
            || !application.lifetime_bindings.is_empty()
            || application.conformance_selection.is_some()
            || application.callable_contract_source != Default::default()
            || (application.registration_operation != SymbolHandle::invalid()
                && !names_target(application.registration_operation))
        {
            return None;
        }
    }
    let arguments = program.expression_table.expression_handles(call.arguments);
    let [argument] = arguments else {
        return None;
    };
    if !program.expression_table.expression_is_valid(*argument) {
        return None;
    }
    Some((predicate, *argument))
}

/// Catalog custody and the complete canonical header nominate the
/// observation. Callers still owe argument and storage formation.
pub fn byte_observation_declaration(
    program: &TypedTrees,
    target: SymbolHandle,
) -> Option<(SymbolHandle, ByteSequencePredicate)> {
    let declaration = program
        .machine_by_symbol(target)
        .or_else(|| program.machine_holding_state(target))?;
    let (language_core::sealed_intrinsics::CompilerPrimitive::ByteObservation(predicate), _) =
        program
            .compiler_primitive_schema(declaration.symbol)
            .ok()??
    else {
        return None;
    };
    Some((declaration.symbol, predicate))
}

pub fn domain_byte_predicate(
    program: &TypedTrees,
    domain_symbol: SymbolHandle,
) -> Option<ByteSequencePredicate> {
    let domain = program.domain_definition(domain_symbol)?;
    domain_byte_predicate_fact(program, domain).map(|(_, predicate)| predicate)
}

/// The exact fact read by the byte-slice checker. Keep the authored
/// subject and call occurrence when an applied theory supplies the carrier.
pub fn byte_slice_domain_predicate(
    program: &TypedTrees,
    theory: &DomainDefinition,
) -> Option<(ExpressionHandle, ByteSequencePredicate)> {
    byte_carrier_domain_predicate(program, theory, ByteCarrier::Slice)
}

/// The one primitive byte predicate of a domain declared on `[u8]` or
/// on a fixed `[u8; N]`, with the call that states it. A fixed array's
/// predicate is a clause over its bytes; a slice's is judged from the
/// bytes each store supplies.
pub fn byte_domain_predicate(
    program: &TypedTrees,
    theory: &DomainDefinition,
) -> Option<(ExpressionHandle, ByteSequencePredicate)> {
    byte_carrier_domain_predicate(program, theory, ByteCarrier::SliceOrFixedArray)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ByteCarrier {
    Slice,
    SliceOrFixedArray,
}

fn byte_carrier_domain_predicate(
    program: &TypedTrees,
    theory: &DomainDefinition,
    carrier: ByteCarrier,
) -> Option<(ExpressionHandle, ByteSequencePredicate)> {
    let types = &program.type_reference_table;
    if !types.contains_type_reference(theory.target_type) {
        return None;
    }
    let element_type = match types.type_reference(theory.target_type) {
        TypeReferenceNode::Slice { element_type } => element_type,
        TypeReferenceNode::FixedArray { element_type, .. }
            if carrier == ByteCarrier::SliceOrFixedArray =>
        {
            element_type
        }
        _ => return None,
    };
    if !types.contains_type_reference(*element_type) {
        return None;
    }
    let TypeReferenceNode::Named { symbol, .. } = types.type_reference(*element_type) else {
        return None;
    };
    if program.symbols.builtin_type_atom(*symbol) != Some(BuiltinTypeAtom::U8) {
        return None;
    }
    let declaration = program.domain_definition(theory.symbol)?;
    domain_byte_predicate_fact(program, declaration)
}

fn domain_byte_predicate_fact(
    program: &TypedTrees,
    domain: &DomainDefinition,
) -> Option<(ExpressionHandle, ByteSequencePredicate)> {
    if !program
        .symbols
        .symbols()
        .nodes()
        .is_valid(domain.subject_symbol)
        || domain.alias.is_some()
        || !domain.index_arguments.is_empty()
        || domain.issuance() != crate::source_state::domain::DomainIssuance::Unrestricted
        || !crate::source_state::domain::index_parameters(program, domain).is_empty()
    {
        return None;
    }
    let Some([crate::source_state::domain::ProofFact::Expression(expression)]) =
        program.proof_facts.span_or_empty(domain.facts).as_array()
    else {
        return None;
    };
    let (predicate, argument) = byte_predicate_call(program, *expression)?;
    // The domain subject is a logical value, not an implicit loan.
    // Its declaration must explicitly form the shared whole view the
    // selected observer's ordinary formal receives.
    if !matches!(program.expression_table.expression(argument),
        crate::source_state::expression::ExpressionNode::Borrow(borrow)
            if borrow.access == language_core::ReferenceAccess::Shared)
    {
        return None;
    }
    let subject = whole_byte_observation_subject(program, argument)?;
    crate::source_state::domain::domain_subject_reference(program, domain, subject)
        .then_some((*expression, predicate))
}

/// A shared loan of an entire range observes the same bytes as its
/// backing. Partial ranges remain distinct subjects, including UTF-8
/// windows whose endpoints need not be character boundaries.
pub fn whole_byte_observation_subject(
    program: &TypedTrees,
    argument: ExpressionHandle,
) -> Option<ExpressionHandle> {
    use crate::source_state::expression::ExpressionNode;
    let table = &program.expression_table;
    let ExpressionNode::Borrow(borrow) = table.expression(argument) else {
        return Some(argument);
    };
    if borrow.access != language_core::ReferenceAccess::Shared {
        return None;
    }
    let ExpressionNode::Indexed(indexed) = table.expression(borrow.target) else {
        return Some(borrow.target);
    };
    let ExpressionNode::Range(range) = table.expression(indexed.index) else {
        return Some(borrow.target);
    };
    (!range.start.is_valid() && !range.end.is_valid() && !range.end_inclusive)
        .then_some(indexed.collection)
}

/// The exact primitive predicate of a declared byte-slice domain.
/// Its subject is the domain's immutable carrier, not a callable
/// formal reconstructed from the predicate's spelling.
pub fn primitive_byte_slice_domain(
    program: &TypedTrees,
    domain_symbol: SymbolHandle,
) -> Option<ByteSequencePredicate> {
    let domain = program.domain_definition(domain_symbol)?;
    let table = &program.type_reference_table;
    if !table.contains_type_reference(domain.target_type) {
        return None;
    }
    let TypeReferenceNode::Slice { element_type } = table.type_reference(domain.target_type) else {
        return None;
    };
    if !table.contains_type_reference(*element_type) {
        return None;
    }
    let TypeReferenceNode::Named { symbol, .. } = table.type_reference(*element_type) else {
        return None;
    };
    if !program.symbols.symbols().nodes().is_valid(*symbol)
        || program.symbols.builtin_type_atom(*symbol) != Some(symbols::BuiltinTypeAtom::U8)
    {
        return None;
    }
    domain_byte_predicate(program, domain_symbol)
}

pub fn literal_bytes(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> Option<std::borrow::Cow<'_, [u8]>> {
    match program.expression_table.expression(expression) {
        crate::source_state::expression::ExpressionNode::String(bytes) => {
            Some(std::borrow::Cow::Borrowed(bytes))
        }
        crate::source_state::expression::ExpressionNode::ArrayLiteral(elements) => {
            let bytes = program
                .expression_table
                .expression_handles(*elements)
                .iter()
                .map(|element| {
                    let crate::source_state::expression::ExpressionNode::Integer(integer) =
                        program.expression_table.expression(*element)
                    else {
                        return None;
                    };
                    u8::try_from(integer.value_u64()?).ok()
                })
                .collect::<Option<Vec<_>>>()?;
            Some(std::borrow::Cow::Owned(bytes))
        }
        _ => None,
    }
}
