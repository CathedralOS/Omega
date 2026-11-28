//! Check the owner of a qualified call while its lexical binding and spelling
//! are both available. Expressions, statements and terminal calls share the
//! same owner rules in full and deferred resolution.
use crate::resolution::symbol_key;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::expression::ExpressionNode;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::statement::{Statement, TransitionTarget};
use crate::source_resolved::types::TypeReference;
use crate::source_symbols::{SymbolLookup, SymbolTable};
use diagnostics::Diagnostic;
use symbols::{SymbolHandle, SymbolKind};

pub(super) fn validate(program: &SymbolResolvedTrees) -> Result<(), Vec<Diagnostic>> {
    let symbols = &program.symbols;
    let expressions = &program.tables.bodies.expressions;
    let declarations = &program.tables.declarations;
    let mut record_parameters = declarations
        .data_type_parameters
        .iter()
        .filter_map(|(_, param)| {
            let TypeParameterKind::Const { type_reference } = &param.kind else {
                return None;
            };
            let mut reference = type_reference;
            while let TypeReference::AliasUse { expansion, .. } = reference {
                reference = expansion;
            }
            let schema = match reference {
                TypeReference::Named { symbol, .. } => *symbol,
                TypeReference::Generic(application) => application.base_symbol,
                _ => return None,
            };
            (schema.is_valid() && symbols.get(schema).kind == SymbolKind::Trait)
                .then(|| symbol_key(param.symbol))
        })
        .collect::<Vec<_>>();
    record_parameters.sort_unstable();

    let mut diagnostics = Vec::new();
    let mut check = |receiver: SymbolHandle,
                     prefix: Option<&DiagnosticName>,
                     target: &DiagnosticName,
                     check_nested: bool| {
        let local_record = receiver.is_valid()
            && (record_parameters
                .binary_search(&symbol_key(receiver))
                .is_ok()
                || symbols.get(receiver).kind == SymbolKind::ConformanceParameter);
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
            diagnostics.push(Diagnostic::error(format!(
                "call `{owner}::{}` names a nested machine private to `{owner}`; a nested machine is \
                 called by its bare name inside its enclosing machine and is unavailable outside it",
                target.as_str(),
            )).with_source_span(target.source_span()));
        }
    };
    for (_, node) in expressions.iter_expressions() {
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
    for (_, statement) in declarations.state_statements.iter() {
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
    let (first, second) = match symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
        prefix.as_str(),
        &[
            SymbolKind::Trait,
            SymbolKind::Conformance,
            SymbolKind::Domain,
        ],
        prefix.source_span(),
        |_| true,
    ) {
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
        .with_source_span(prefix.source_span()),
    )
}
