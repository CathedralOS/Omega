use crate::source_resolved as resolved;
use crate::source_state as typed;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolKind;

pub(crate) fn lower_authored_invocations(
    program: &resolved::SymbolResolvedTrees,
    declarations: &[resolved::signature::InvocationReference],
    parameters: &[resolved::signature::StateParameter],
    owner: &str,
) -> Result<Vec<typed::signature::AuthoredInvocation>, Diagnostic> {
    let mut lowered = Vec::with_capacity(declarations.len());
    for written in declarations {
        let declaration = written.name();
        use typed::signature::AuthoredInvocationTarget as Target;
        let target = match written {
            resolved::signature::InvocationReference::Service { service, .. } => {
                let row = program
                    .service_reaches
                    .definition(*service)
                    .ok_or_else(|| {
                        Diagnostic::error("an invocation has no resolved service")
                            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
                    })?;
                match &row.application {
                    Some(_) => Target::AppliedService(*service),
                    None => Target::Service(row.symbol),
                }
            }
            resolved::signature::InvocationReference::Name(_) => {
                match parameters.iter().enumerate().find(|(_, parameter)| {
                    parameter.name.as_str() == declaration.as_str()
                }) {
                    Some((ordinal, parameter)) => Target::Parameter {
                        ordinal: u32::try_from(ordinal).map_err(|_| {
                            Diagnostic::error(format!(
                                "callable `{owner}` has too many invocation parameters for portable identity"
                            ))
                            .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
                        })?,
                        symbol: parameter.symbol,
                    },
                    None => invocation_target(program, declaration),
                }
            }
        };
        lowered.push(typed::signature::AuthoredInvocation {
            name: crate::lowerer::name::lower_name(declaration),
            source_span: declaration.source_span(),
            target,
        });
    }
    Ok(lowered)
}

/// The requirement an `invokes` row that names no parameter selects,
/// by the same scoped lookup that resolves every top-level name from
/// the row's own source (modules.md, "Resolution"). When that lookup
/// finds no requirement, it says why: nothing visible there has the
/// spelling (`Undeclared`, wrong in every program), or something
/// does (another kind, two requirements) and the row stays a request.
/// A field path through a parameter is a valid row typing does not
/// follow yet, so it is never classified as naming nothing.
fn invocation_target(
    program: &resolved::SymbolResolvedTrees,
    declaration: &resolved::name::DiagnosticName,
) -> typed::signature::AuthoredInvocationTarget {
    use typed::signature::AuthoredInvocationTarget as Target;
    let name = declaration.as_str();
    let span = declaration.source_span();
    if let Some(service) = program
        .symbols
        .find_top_level_by_name_and_kinds_from_source(name, &[SymbolKind::Trait], span)
    {
        return Target::Service(service);
    }
    if !declaration.is_source_backed() {
        return Target::Unresolved;
    }
    let plain_path = !name.is_empty()
        && name.split("::").all(|segment| {
            !segment.is_empty()
                && segment
                    .chars()
                    .all(|character| character == '_' || character.is_alphanumeric())
        });
    if !plain_path {
        return Target::Unresolved;
    }
    let visible = program
        .symbols
        .lookup_top_level_by_name_and_kinds_from_source_matching(
            name,
            &DECLARATION_KINDS,
            span,
            |_| true,
        );
    if visible == crate::source_symbols::SymbolLookup::NotFound {
        Target::Undeclared
    } else {
        Target::Unresolved
    }
}

/// Every kind a top-level name can select: a written row naming any
/// of these names something, even when it is not a requirement.
pub(crate) const DECLARATION_KINDS: [SymbolKind; 16] = [
    SymbolKind::Module,
    SymbolKind::BuiltinType,
    SymbolKind::BuiltinFunction,
    SymbolKind::Data,
    SymbolKind::Domain,
    SymbolKind::Machine,
    SymbolKind::Operator,
    SymbolKind::Measure,
    SymbolKind::Proposition,
    SymbolKind::MathematicalDefinition,
    SymbolKind::State,
    SymbolKind::Trait,
    SymbolKind::Conformance,
    SymbolKind::Const,
    SymbolKind::WireSchema,
    SymbolKind::TypeAlias,
];
