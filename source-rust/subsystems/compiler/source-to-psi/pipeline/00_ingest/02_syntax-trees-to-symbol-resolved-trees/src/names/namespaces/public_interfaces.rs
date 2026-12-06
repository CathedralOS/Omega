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

/// Every declaration symbol a type names, outermost first.
fn named_symbols(
    program: &SymbolResolvedTrees,
    reference: &TypeReference,
    out: &mut Vec<SymbolHandle>,
) {
    match reference {
        TypeReference::Named { symbol, .. } => out.push(*symbol),
        TypeReference::Generic(application) => {
            out.push(application.base_symbol);
            for argument in program.child_type_references(application.arguments) {
                named_symbols(program, argument, out);
            }
        }
        TypeReference::Reference(reference) => {
            named_symbols(
                program,
                program.child_type_reference(reference.referee),
                out,
            );
        }
        TypeReference::FixedArray(array) => {
            named_symbols(
                program,
                program.child_type_reference(array.element_type),
                out,
            );
        }
        TypeReference::Slice(slice) => {
            named_symbols(
                program,
                program.child_type_reference(slice.element_type),
                out,
            );
        }
        TypeReference::Constrained(constrained) => {
            named_symbols(
                program,
                program.child_type_reference(constrained.base_type),
                out,
            );
        }
        TypeReference::AliasUse { application, .. } => named_symbols(program, application, out),
        TypeReference::ConstExpression(_)
        | TypeReference::Callable { .. }
        | TypeReference::Unit => {}
    }
}

pub(crate) fn reject_private_types_in_public_signatures(
    program: &SymbolResolvedTrees,
) -> Result<(), Vec<Diagnostic>> {
    let mut private = program
        .data_definitions
        .iter()
        .filter(|definition| !definition.is_public)
        .map(|definition| definition.symbol)
        .chain(
            program
                .traits
                .iter()
                .filter(|definition| !definition.is_public)
                .map(|definition| definition.symbol),
        )
        .chain(
            program
                .domain_definitions
                .iter()
                .filter(|definition| !definition.is_public)
                .map(|definition| definition.symbol),
        )
        .collect::<Vec<_>>();
    private.sort_by_key(|symbol| symbol.arena_index());
    private.dedup();
    let is_private = |symbol: SymbolHandle| {
        symbol.is_valid()
            && private
                .binary_search_by_key(&symbol.arena_index(), |candidate| candidate.arena_index())
                .is_ok_and(|position| private[position] == symbol)
    };
    let mut diagnostics = Vec::new();
    let mut named = Vec::new();
    let check_symbol = |diagnostics: &mut Vec<Diagnostic>,
                        owner_kind: &str,
                        owner_name: &str,
                        symbol: SymbolHandle,
                        at: source_text::SourceSpan| {
        if !is_private(symbol) {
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
    let mut check_type_reference =
        |diagnostics: &mut Vec<Diagnostic>,
         owner_kind: &str,
         owner_name: &str,
         reference: &TypeReference,
         at: source_text::SourceSpan| {
            named.clear();
            named_symbols(program, reference, &mut named);
            for symbol in named.iter().copied() {
                check_symbol(diagnostics, owner_kind, owner_name, symbol, at);
            }
        };

    for machine in program.machines.iter().filter(|machine| {
        machine.is_public && program.symbols.symbol_source_is_selected(machine.symbol)
    }) {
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
                check_type_reference(
                    &mut diagnostics,
                    "machine",
                    machine.name.as_str(),
                    reference,
                    at,
                );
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
        let owner_name = program.symbols.display_path(constant.symbol, "::");
        check_type_reference(&mut diagnostics, "const", &owner_name, declared_type, at);
    }

    for domain in program.domain_definitions.iter().filter(|domain| {
        domain.is_public && program.symbols.symbol_source_is_selected(domain.symbol)
    }) {
        let at = domain.name.source_span();
        check_type_reference(
            &mut diagnostics,
            "domain",
            domain.name.as_str(),
            &domain.target_type,
            at,
        );
        for argument in program.child_type_references(domain.index_arguments) {
            check_type_reference(
                &mut diagnostics,
                "domain",
                domain.name.as_str(),
                argument,
                at,
            );
        }
        if let Some(alias) = domain.alias.as_ref() {
            for constituent in &alias.constituents {
                check_symbol(
                    &mut diagnostics,
                    "domain",
                    domain.name.as_str(),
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
        let owner_name = conformance
            .alias
            .as_ref()
            .map_or(conformance.trait_name.as_str(), |alias| alias.as_str());
        check_symbol(
            &mut diagnostics,
            "conformance",
            owner_name,
            conformance.trait_symbol,
            at,
        );
        for argument in program.child_type_references(conformance.arguments) {
            check_type_reference(&mut diagnostics, "conformance", owner_name, argument, at);
        }
    }

    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}
