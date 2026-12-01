//! Check the owner of a qualified call while its lexical binding and spelling
//! are both available. Expressions, statements and terminal calls share the
//! same owner rules in full and deferred resolution.
use crate::resolver::symbol_key;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::{TypeParameter, TypeParameterKind};
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::statement::{Statement, TransitionTarget};
use crate::source_resolved::types::TypeReference;
use crate::source_symbols::{SymbolLookup, SymbolTable};
use diagnostics::Diagnostic;
use symbols::{SymbolHandle, SymbolKind};

pub(in crate::names) fn validate_from(
    program: &SymbolResolvedTrees,
    first_expression: usize,
    first_statement: usize,
) -> Result<(), Vec<Diagnostic>> {
    let symbols = &program.symbols;
    let expressions = &program.tables.bodies.expressions;
    let declarations = &program.tables.declarations;
    let mut record_parameters: Option<Vec<(u32, u32)>> = None;

    let mut diagnostics = Vec::new();
    let mut check = |receiver: SymbolHandle,
                     prefix: Option<&DiagnosticName>,
                     target: &DiagnosticName,
                     check_nested: bool| {
        let local_record = receiver.is_valid()
            && (symbols.get(receiver).kind == SymbolKind::ConformanceParameter || {
                let parameters = record_parameters.get_or_insert_with(|| {
                    let mut parameters = declarations
                        .data_type_parameters
                        .iter()
                        .filter(|(_, parameter)| {
                            supplies_record(
                                symbols,
                                Some(&declarations.child_type_references),
                                parameter,
                            )
                        })
                        .map(|(_, parameter)| symbol_key(parameter.symbol))
                        .collect::<Vec<_>>();
                    parameters.sort_unstable();
                    parameters
                });
                parameters.binary_search(&symbol_key(receiver)).is_ok()
            });
        if let Some(prefix) = prefix
            && let Some(error) = competing_call_owners(symbols, prefix, local_record)
        {
            diagnostics.push(error);
        } else if receiver.is_valid()
            && check_nested
            && symbols.get(receiver).kind == SymbolKind::Machine
            && symbols
                .find_child_by_name_and_kind(receiver, target.as_str(), SymbolKind::Machine)
                .is_some()
        {
            let owner = symbols.name(receiver);
            diagnostics.push(
                Diagnostic::error(format!(
                    "call `{owner}::{}` names a nested machine private to `{owner}`; a nested machine is \
                     called by its bare name inside its enclosing machine and is unavailable outside it",
                    target.as_str(),
                ))
                .with_source_span(target.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidNestedMachine),
            );
        }
    };
    for (_, node) in expressions.iter_expressions_from(first_expression) {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        if !call.receiver.is_valid() {
            continue;
        }
        let ExpressionNode::Name(path) = expressions.expression(call.receiver) else {
            continue;
        };
        let receiver = if path.symbol.is_valid() {
            path.symbol
        } else {
            path.head_symbol
        };
        let prefix = match expressions.name_path_members(path.members) {
            [name] if call.target_is_static && !path.static_application.is_valid() => Some(name),
            _ => None,
        };
        check(
            receiver,
            prefix,
            &call.target,
            !call.target_symbol.is_valid(),
        );
    }
    for (_, statement) in declarations.state_statements.iter_from(first_statement) {
        match statement {
            Statement::Call(call) => {
                let prefix = match declarations
                    .statement_path_members
                    .span_or_empty(call.receiver)
                {
                    [name] if call.target_is_static => Some(name),
                    _ => None,
                };
                check(
                    call.receiver_symbol,
                    prefix,
                    &call.target,
                    !call.target_symbol.is_valid(),
                );
            }
            Statement::Transition(transition) => {
                for target in
                    std::iter::once(&transition.target).chain(transition.continuation.as_ref())
                {
                    let TransitionTarget::Named(named) = target else {
                        continue;
                    };
                    let path = declarations
                        .statement_path_members
                        .span_or_empty(named.path);
                    if let [owner, rest @ .., leaf] = path {
                        check(
                            named.receiver_symbol,
                            rest.is_empty().then_some(owner),
                            leaf,
                            true,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

fn supplies_record(
    symbols: &SymbolTable,
    child_types: Option<&crate::source_resolved::types::TypeReferenceArena>,
    parameter: &TypeParameter,
) -> bool {
    let TypeParameterKind::Const { type_reference } = &parameter.kind else {
        return false;
    };
    let mut reference = type_reference;
    loop {
        match reference {
            TypeReference::AliasUse { expansion, .. } => reference = expansion,
            TypeReference::Constrained(constrained) if let Some(child_types) = child_types => {
                reference = child_types.get(constrained.base_type);
            }
            _ => break,
        }
    }
    let schema = match reference {
        TypeReference::Named { symbol, .. } => *symbol,
        TypeReference::Generic(application) => application.base_symbol,
        _ => return false,
    };
    schema.is_valid() && symbols.get(schema).kind == SymbolKind::Trait
}

fn declared_owners(symbols: &SymbolTable, prefix: &DiagnosticName) -> SymbolLookup {
    use crate::names::lookup::{DomainMembership, membership_domain_lookup};
    let records = symbols.lookup_signature_free_top_level_from_source_matching(
        prefix.as_str(),
        &[SymbolKind::Trait, SymbolKind::Conformance],
        prefix.source_span(),
        |_| true,
    );
    if matches!(records, SymbolLookup::Ambiguous { .. }) {
        return records;
    }
    match membership_domain_lookup(symbols, prefix.as_str(), prefix.source_span()) {
        DomainMembership::NotFound => records,
        DomainMembership::Unique(domain) => match records.unique() {
            Some(record) => SymbolLookup::Ambiguous {
                first: record,
                second: domain,
            },
            None => SymbolLookup::Unique(domain),
        },
        DomainMembership::Multiple { first, second } => SymbolLookup::Ambiguous { first, second },
    }
}

pub(in crate::names) enum StaticCallPrefix {
    Owner(SymbolHandle),
    Namespace,
    KeepReceiver,
}

/// A bare qualifier can share its spelling with a value. Select an eligible
/// owner first. A named implementation or supplied record retains its receiver;
/// a domain operator uses its full source-qualified machine name. Ambiguity
/// keeps the authored prefix available for the diagnostic before member lookup.
pub(in crate::names) fn static_call_prefix(
    symbols: &SymbolTable,
    binders: &[TypeParameter],
    path: &[DiagnosticName],
    ordinary_head: SymbolHandle,
) -> StaticCallPrefix {
    let kind = symbols.get(ordinary_head).kind;
    if kind == SymbolKind::Module {
        return StaticCallPrefix::Namespace;
    }
    let [prefix] = path else {
        return if ordinary_head.is_valid() {
            StaticCallPrefix::KeepReceiver
        } else {
            StaticCallPrefix::Namespace
        };
    };
    match kind {
        SymbolKind::Unknown | SymbolKind::Const | SymbolKind::Parameter | SymbolKind::Local => {}
        SymbolKind::TypeParameter
            if binders.iter().any(|parameter| {
                parameter.symbol == ordinary_head
                    && matches!(
                        parameter.kind,
                        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                    )
                    && !supplies_record(symbols, None, parameter)
            }) => {}
        _ => return StaticCallPrefix::KeepReceiver,
    }
    match declared_owners(symbols, prefix) {
        SymbolLookup::Unique(owner) if symbols.get(owner).kind == SymbolKind::Domain => {
            StaticCallPrefix::Namespace
        }
        SymbolLookup::Unique(owner) => StaticCallPrefix::Owner(owner),
        SymbolLookup::NotFound if !ordinary_head.is_valid() => StaticCallPrefix::Namespace,
        _ => StaticCallPrefix::KeepReceiver,
    }
}

fn competing_call_owners(
    symbols: &SymbolTable,
    prefix: &DiagnosticName,
    local_record: bool,
) -> Option<Diagnostic> {
    // File aliases have their own syntax. A data or builtin scalar type cannot
    // supply a named machine. Eligible declarations compete before member lookup.
    let kind = |owner| match symbols.get(owner).kind {
        SymbolKind::Trait => "a trait",
        SymbolKind::Conformance => "a named implementation",
        SymbolKind::Domain => "a domain",
        _ => unreachable!("lookup is restricted to static call owners"),
    };
    let (first, second) = match declared_owners(symbols, prefix) {
        SymbolLookup::Unique(owner) if local_record => {
            ("the supplied operation record", kind(owner))
        }
        SymbolLookup::Ambiguous { first, second } => (kind(first), kind(second)),
        _ => return None,
    };
    Some(
        Diagnostic::error(format!(
            "ambiguous static call owner `{}`: {first} and {second} share this name",
            prefix.as_str()
        ))
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::AmbiguousStaticCallOwner)
        .with_source_span(prefix.source_span()),
    )
}
