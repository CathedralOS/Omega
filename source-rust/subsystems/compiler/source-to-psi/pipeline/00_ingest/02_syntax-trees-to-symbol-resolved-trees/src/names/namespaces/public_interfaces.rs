/*
    Public signatures name only public types.

    `wiki/spec/language/modules.md`, "Visibility": "Public interfaces cannot
    select private declarations as consumer-nameable API." A consumer could
    call `public machine reveal(s: Secret)` but could never name `Secret` to
    build its argument, so the signature is rejected where it names `Secret`.

    The check walks the consumer-nameable API of every selected public
    machine (entry parameters and return type), public constant (declared
    type), public domain (carrier, index arguments, and alias constituents),
    and public conformance header (trait and type operands), through
    references, arrays, slices, constraints, generic arguments and alias
    applications, and rejects any data, trait, or domain declaration of the
    same package that is not `public`. A private declaration of another
    package cannot be selected at all. The spec's exceptions (an authorized
    public conformance's retained implementation identities, a public domain's
    issuer catalog and access descriptors) are not checked here. A domain
    written as a constraint (`x: u32 in Small`) is named by spelling at this
    stage and is not judged here yet.
*/

use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::types::TypeReference;

/// Visit every declaration symbol a type names, outermost first.
fn visit_named_symbols(
    program: &SymbolResolvedTrees,
    reference: &TypeReference,
    visit: &mut impl FnMut(SymbolHandle),
) {
    match reference {
        TypeReference::Named { symbol, .. } => visit(*symbol),
        TypeReference::Generic(application) => {
            visit(application.base_symbol);
            for argument in program.child_type_references(application.arguments) {
                visit_named_symbols(program, argument, visit);
            }
        }
        TypeReference::Reference(reference) => {
            visit_named_symbols(
                program,
                program.child_type_reference(reference.referee),
                visit,
            );
        }
        TypeReference::FixedArray(array) => {
            visit_named_symbols(
                program,
                program.child_type_reference(array.element_type),
                visit,
            );
        }
        TypeReference::Slice(slice) => {
            visit_named_symbols(
                program,
                program.child_type_reference(slice.element_type),
                visit,
            );
        }
        TypeReference::Constrained(constrained) => {
            visit_named_symbols(
                program,
                program.child_type_reference(constrained.base_type),
                visit,
            );
        }
        TypeReference::AliasUse { application, .. } => {
            visit_named_symbols(program, application, visit);
        }
        TypeReference::ConstExpression(_)
        | TypeReference::Callable { .. }
        | TypeReference::Unit => {}
    }
}

pub(crate) fn reject_private_types_in_public_signatures(
    program: &SymbolResolvedTrees,
) -> Result<(), Vec<Diagnostic>> {
    let mut private = arena::HandleSet::<symbols::Symbol>::new();
    for definition in program
        .data_definitions
        .iter()
        .filter(|definition| !definition.is_public)
    {
        if definition.symbol.is_valid() {
            private.insert(definition.symbol);
        }
    }
    for definition in program
        .traits
        .iter()
        .filter(|definition| !definition.is_public)
    {
        if definition.symbol.is_valid() {
            private.insert(definition.symbol);
        }
    }
    for definition in program
        .domain_definitions
        .iter()
        .filter(|definition| !definition.is_public)
    {
        if definition.symbol.is_valid() {
            private.insert(definition.symbol);
        }
    }
    if private.is_empty() {
        return Ok(());
    }

    #[derive(Clone, Copy)]
    enum OwnerLabel<'program> {
        Name(&'program str),
        Symbol(SymbolHandle),
    }

    let mut diagnostics = Vec::new();
    let check_symbol = |diagnostics: &mut Vec<Diagnostic>,
                        owner_kind: &str,
                        owner_label: OwnerLabel<'_>,
                        symbol: SymbolHandle,
                        at: source_text::SourceSpan| {
        if !symbol.is_valid() || !private.contains(&symbol) {
            return;
        }
        let declaration = program.symbols.symbol_provenance_source_span(symbol);
        // Another package's private declaration is not selectable,
        // and a declaration with no source is not authored API.
        if !declaration
            .is_some_and(|declaration| program.symbols.same_source_package(declaration, at))
        {
            return;
        }
        let owner_name = match owner_label {
            OwnerLabel::Name(name) => std::borrow::Cow::Borrowed(name),
            OwnerLabel::Symbol(owner_symbol) => {
                std::borrow::Cow::Owned(program.symbols.display_path(owner_symbol, "::"))
            }
        };
        let name = program.symbols.display_path(symbol, "::");
        diagnostics.push(
            Diagnostic::error(format!(
                "public {owner_kind} `{owner_name}` exposes private declaration `{name}` in its interface; mark `{name}` `public` or make the {owner_kind} private",
            ))
            .with_refusal_kind(
                diagnostics::ResolutionRefusalKind::PrivateDeclarationInPublicInterface,
            )
            .with_source_span(at),
        );
    };
    let check_type_reference = |diagnostics: &mut Vec<Diagnostic>,
                                owner_kind: &str,
                                owner_label: OwnerLabel<'_>,
                                reference: &TypeReference,
                                at: source_text::SourceSpan| {
        visit_named_symbols(program, reference, &mut |symbol| {
            check_symbol(diagnostics, owner_kind, owner_label, symbol, at);
        });
    };

    for machine in program.machines.iter().filter(|machine| {
        machine.is_public && program.symbols.symbol_source_is_selected(machine.symbol)
    }) {
        let owner_label = OwnerLabel::Name(machine.name.as_str());
        // The entry state carries the machine's signature; later states are
        // its private implementation.
        for state in program.machine_state_handles(machine.states).iter().take(1) {
            let state = program.machine_state(*state);
            let types = program
                .state_parameters(state.parameters)
                .iter()
                .map(|parameter| (&parameter.type_reference, parameter.name.source_span()))
                .chain(
                    state
                        .return_type
                        .iter()
                        .map(|result| (result, machine.name.source_span())),
                );
            for (reference, at) in types {
                check_type_reference(&mut diagnostics, "machine", owner_label, reference, at);
            }
        }
    }

    for constant in program.const_declarations.iter().filter(|constant| {
        constant.is_public && program.symbols.symbol_source_is_selected(constant.symbol)
    }) {
        let Some(declared_type) = constant.declared_type.as_ref() else {
            continue;
        };
        let at = program
            .symbols
            .symbol_provenance_source_span(constant.symbol)
            .unwrap_or(constant.initializer_source_span);
        check_type_reference(
            &mut diagnostics,
            "const",
            OwnerLabel::Symbol(constant.symbol),
            declared_type,
            at,
        );
    }

    for domain in program.domain_definitions.iter().filter(|domain| {
        domain.is_public && program.symbols.symbol_source_is_selected(domain.symbol)
    }) {
        let at = domain.name.source_span();
        let owner_label = OwnerLabel::Name(domain.name.as_str());
        check_type_reference(
            &mut diagnostics,
            "domain",
            owner_label,
            &domain.target_type,
            at,
        );
        for argument in program.child_type_references(domain.index_arguments) {
            check_type_reference(&mut diagnostics, "domain", owner_label, argument, at);
        }
        if let Some(alias) = domain.alias.as_ref() {
            for constituent in &alias.constituents {
                check_symbol(
                    &mut diagnostics,
                    "domain",
                    owner_label,
                    constituent.domain_symbol,
                    at,
                );
            }
        }
    }

    for conformance in program.conformances.iter().filter(|conformance| {
        conformance.is_public
            && program
                .symbols
                .symbol_source_is_selected(conformance.symbol)
    }) {
        let at = conformance.trait_name.source_span();
        let conformance_name = conformance
            .alias
            .as_ref()
            .map_or(conformance.trait_name.as_str(), |alias| alias.as_str());
        let owner_label = OwnerLabel::Name(conformance_name);
        check_symbol(
            &mut diagnostics,
            "conformance",
            owner_label,
            conformance.trait_symbol,
            at,
        );
        for argument in program.child_type_references(conformance.arguments) {
            check_type_reference(&mut diagnostics, "conformance", owner_label, argument, at);
        }
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
