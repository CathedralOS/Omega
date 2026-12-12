/*
    A type name that selects no declaration is an error in the program.

    `wiki/spec/language/modules.md`, "Names and imports", selects every name
    from the declarations visible where it is written. Resolution leaves a
    type name that selects nothing without a symbol, and lowering used to
    refuse `machine select(a: Nope) -> Nope { a }` as unsupported ("spelling
    type without a symbol"), as if the compiler could not judge a program
    that is simply wrong.

    Typing sees the program with every bundled library, so, as for an
    unknown call or value name (`DeferredRequest::UndeclaredCallName`,
    `UndeclaredValueName`), the missing type is recorded on the declaration
    that writes it, and the reader that demands that declaration rejects the
    program at the name. The rows cover the types a declaration writes:
    parameter and result types, local declarations, data fields and case
    payloads, through references, arrays, slices and constraints to the type
    each one holds.

    Only a name that certainly selects nothing is recorded: a written plain
    path (`Nope`, `Outer::Nope`) for which the same scoped lookup that
    resolves every top-level name finds no declaration of any kind. A name
    typing binds later, such as a domain written as a type, a generic
    argument that may be a value, or a package-qualified name a staged Build
    waits for, is left to its own stage.
*/

use crate::contracts::invocations::DECLARATION_KINDS;
use crate::source_resolved as resolved;
use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use resolved::data::DataMember;
use resolved::name::DiagnosticName;
use resolved::statement::Statement;
use resolved::types::TypeReference;
use symbols::{SymbolHandle, SymbolKind};

pub(crate) fn defer_undeclared_type_names_in_cohort(
    source: &resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
) {
    let declarations = &source.tables.declarations;
    // Each row is the symbol the type belongs to and the type it writes.
    let parameters = declarations
        .state_parameters
        .iter_from(cohort.resolved_state_parameters)
        .map(|(_, parameter)| (parameter.symbol, &parameter.type_reference));
    let results = declarations
        .machine_states
        .iter_from(cohort.resolved_machine_states)
        .filter_map(|(_, state)| {
            state
                .return_type
                .as_ref()
                .map(|result| (state.symbol, result))
        });
    let requirement_results = source
        .traits
        .iter()
        .skip(cohort.traits)
        .flat_map(|declaration| source.trait_machine_signatures(declaration.machines))
        .filter_map(|signature| {
            signature
                .return_type
                .as_ref()
                .map(|result| (signature.symbol, result))
        });
    let locals = declarations
        .state_statements
        .iter_from(cohort.resolved_state_statements)
        .filter_map(|(_, statement)| match statement {
            Statement::LocalData(local) if !local.type_is_inferred => {
                Some((local.symbol, &local.type_reference))
            }
            _ => None,
        });
    let fields = declarations
        .data_members
        .iter_from(cohort.resolved_data_members)
        .filter_map(|(_, member)| match member {
            DataMember::Field(field) => Some((field.symbol, &field.type_reference)),
            _ => None,
        });
    let payloads = declarations
        .data_payload_fields
        .iter_from(cohort.resolved_data_payload_fields)
        .map(|(_, field)| (field.symbol, &field.type_reference));
    for (symbol, reference) in parameters
        .chain(results)
        .chain(requirement_results)
        .chain(locals)
        .chain(fields)
        .chain(payloads)
    {
        let Some(name) = unresolved_name(source, reference) else {
            continue;
        };
        let owner = declaration_of(source, symbol);
        if owner.is_valid() && names_nothing(source, name) {
            program.record_deferred_refusal_with_detail(
                owner,
                DeferredRequest::UndeclaredTypeName,
                name.source_span(),
                format!("`{}`", name.as_str()),
            );
        }
    }
}

/// The written name of the type `reference` holds, when resolution bound it
/// to nothing. Generic arguments are not entered.
fn unresolved_name<'p>(
    source: &'p resolved::SymbolResolvedTrees,
    mut reference: &'p TypeReference,
) -> Option<&'p DiagnosticName> {
    loop {
        match reference {
            TypeReference::Named { symbol, name, .. } => {
                return (!symbol.is_valid()).then_some(name);
            }
            TypeReference::Generic(application) => {
                return (!application.base_symbol.is_valid()).then_some(&application.base_name);
            }
            TypeReference::Reference(inner) => {
                reference = source.child_type_reference(inner.referee);
            }
            TypeReference::FixedArray(array) => {
                reference = source.child_type_reference(array.element_type);
            }
            TypeReference::Slice(slice) => {
                reference = source.child_type_reference(slice.element_type);
            }
            TypeReference::Constrained(constrained) => {
                reference = source.child_type_reference(constrained.base_type);
            }
            TypeReference::AliasUse { .. }
            | TypeReference::ConstExpression(_)
            | TypeReference::Callable { .. }
            | TypeReference::Unit => return None,
        }
    }
}

/// The declaration a reader demands for a parameter, local, state, field or
/// payload field: the nearest enclosing state, machine or data declaration.
fn declaration_of(
    source: &resolved::SymbolResolvedTrees,
    mut symbol: SymbolHandle,
) -> SymbolHandle {
    while symbol.is_valid() && source.symbols.symbols().nodes().is_valid(symbol) {
        let row = source.symbols.get(symbol);
        if matches!(
            row.kind,
            SymbolKind::State | SymbolKind::Machine | SymbolKind::Data
        ) {
            return symbol;
        }
        symbol = row.parent;
    }
    SymbolHandle::invalid()
}

fn is_plain_type_path(spelled: &str) -> bool {
    !spelled.is_empty()
        && spelled.split("::").all(|segment| {
            !segment.is_empty()
                && segment
                    .chars()
                    .all(|character| character == '_' || character.is_alphanumeric())
        })
}

/// Whether a written plain path selects no top-level declaration of any
/// kind where it is written.
fn names_nothing(source: &resolved::SymbolResolvedTrees, name: &DiagnosticName) -> bool {
    let span = name.source_span();
    if span.span.start == span.span.end {
        return false;
    }
    let spelled = name.as_str();
    is_plain_type_path(spelled)
        && source
            .symbols
            .lookup_top_level_by_name_and_kinds_from_source_matching(
                spelled,
                &DECLARATION_KINDS,
                span,
                |_| true,
            )
            == crate::source_symbols::SymbolLookup::NotFound
}

#[cfg(test)]
mod tests {
    use super::is_plain_type_path;

    #[test]
    fn plain_type_path_accepts_qualified_identifiers_and_rejects_malformed_spellings() {
        assert!(is_plain_type_path("Nope"));
        assert!(is_plain_type_path("Outer::Inner_2"));
        assert!(!is_plain_type_path(""));
        assert!(!is_plain_type_path("::Leading"));
        assert!(!is_plain_type_path("Trailing::"));
        assert!(!is_plain_type_path("Outer::::Inner"));
        assert!(!is_plain_type_path("|pkg|::Name"));
        assert!(!is_plain_type_path("Outer:Inner"));
    }
}
