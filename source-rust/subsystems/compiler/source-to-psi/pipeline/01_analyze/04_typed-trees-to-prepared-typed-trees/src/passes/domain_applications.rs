//! Apply each retained domain's argument telescope to its declaration after specialization.

use crate::source_state::{
    CallableApplication, TypedTrees, domain, expression::StaticMachineArgument, types,
};
use semantic_vocabulary::SemanticDomainId;
use symbols::SymbolHandle;

pub(crate) fn prepare(
    program: &mut TypedTrees,
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
    always_prepare_from: usize,
) -> Vec<prepared_source::DomainSchema> {
    // A family's own predicates are checked even when no caller applies it.
    // Use the same argument substitution as for any other application.
    let mut schemas = Vec::new();
    let mut arguments_scratch = Vec::new();
    for position in 0..program.domain_definitions().len() {
        let domain = program.domain_definitions().at(position);
        if domain.type_parameters.is_empty()
            || (domain.predicate_presence == language_core::DomainPredicatePresence::Absent
                && domain.facts.is_empty()
                && domain.content_projections.is_empty())
            || demanded.is_some_and(|selection| !selection.contains(domain.symbol))
            || !domain::has_direct_index_telescope(program, domain)
        {
            continue;
        }
        let (symbol, carrier) = (domain.symbol, domain.target_type);
        arguments_scratch.clear();
        arguments_scratch.extend_from_slice(&domain.index_arguments);
        let application = program
            .retain_domain_application(symbol, carrier, &arguments_scratch)
            .map_err(|error| error.message);
        schemas.push(prepared_source::DomainSchema {
            declaration: symbol,
            application,
        });
    }
    prepare_pending(program, demanded, always_prepare_from);
    schemas
}

/// Demanded domain declarations closed over domain-alias constituents,
/// refinement parents, and declared constraints on each domain's target type.
fn demanded_domain_declarations(
    program: &TypedTrees,
    selection: &crate::source_state::references::DeclarationSelection,
) -> Vec<SymbolHandle> {
    let mut included = Vec::new();
    let mut worklist = Vec::new();
    let record = |symbol: SymbolHandle,
                  included: &mut Vec<SymbolHandle>,
                  worklist: &mut Vec<SymbolHandle>| {
        if !symbol.is_valid() {
            return;
        }
        let key = (symbol.arena_index(), symbol.generation());
        if let Err(slot) =
            included.binary_search_by_key(&key, |entry| (entry.arena_index(), entry.generation()))
        {
            included.insert(slot, symbol);
            worklist.push(symbol);
        }
    };
    for domain in program.domain_definitions().iter() {
        if selection.contains(domain.symbol) {
            record(domain.symbol, &mut included, &mut worklist);
        }
    }
    while let Some(symbol) = worklist.pop() {
        let Some(definition) = program.domain_definition(symbol) else {
            continue;
        };
        if let Some(alias) = &definition.alias {
            for member in &alias.constituents {
                record(member.domain_symbol, &mut included, &mut worklist);
            }
        }
        if let Some(parent) = domain::refinement_parent(program, definition) {
            record(parent.domain_symbol, &mut included, &mut worklist);
        }
        let mut current = definition.target_type;
        while program.contains_type_reference(current) {
            let types::TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = *program.type_reference_table.type_reference(current)
            else {
                break;
            };
            for constraint in program.type_reference_table.constraints(constraints) {
                if let types::TypeConstraintNode::Domain(domain_constraint) = constraint
                    && domain_constraint.subject == types::DomainConstraintSubject::Declared
                {
                    record(domain_constraint.symbol, &mut included, &mut worklist);
                }
            }
            current = base_type;
        }
    }
    included
}

/// Prepare any retained domain application whose theory has not yet been
/// instantiated (for example, applications created when specialized const
/// arguments settle after the initial pass).
///
/// When `demanded` restricts the compilation closure, pre-existing rows before
/// `always_prepare_from` are instantiated only for demanded domains (closed
/// over domain aliases and refinement parents); rows retained during Stage 04
/// itself (`position >= always_prepare_from`) are always instantiated.
pub(crate) fn prepare_pending(
    program: &mut TypedTrees,
    demanded: Option<&crate::source_state::references::DeclarationSelection>,
    always_prepare_from: usize,
) {
    let demanded_domains = demanded
        .filter(|selection| selection.explicit_symbols().is_some())
        .map(|selection| demanded_domain_declarations(program, selection));
    // Copying a fact may retain more applications. Visit those rows in the same pass.
    let mut position = 0;
    let mut arguments_scratch = Vec::new();
    let mut cleanup_arguments = Vec::new();
    while let Some(row) = program.applied_domain_applications.get(position) {
        if row.theory.is_none() {
            let needed = position >= always_prepare_from
                || demanded_domains.as_ref().is_none_or(|allowed| {
                    let key = (row.declaration.arena_index(), row.declaration.generation());
                    allowed
                        .binary_search_by_key(&key, |entry| {
                            (entry.arena_index(), entry.generation())
                        })
                        .is_ok()
                });
            if !needed {
                position += 1;
                continue;
            }
            let declaration = row.declaration;
            let identity = row.identity;
            arguments_scratch.clear();
            arguments_scratch.extend_from_slice(&row.arguments);
            let theory = apply(
                program,
                declaration,
                identity,
                &arguments_scratch,
                &mut cleanup_arguments,
            );
            program
                .applied_domain_applications
                .set_theory(position, theory.map_err(str::to_owned));
        }
        position += 1;
    }
}

fn apply(
    program: &mut TypedTrees,
    declaration: SymbolHandle,
    identity: SemanticDomainId,
    arguments: &[types::TypeReferenceHandle],
    cleanup_arguments: &mut Vec<StaticMachineArgument>,
) -> Result<domain::DomainDefinition, &'static str> {
    let (mut theory, own_binders) =
        {
            let domain = program
                .domain_definition(declaration)
                .ok_or("applied domain lost its declaration")?;
            if !domain::has_direct_index_telescope(program, domain) {
                return Err("domain index declaration is not its direct parameter telescope");
            }
            let parameters = program.domain_type_parameters(domain);
            if parameters.len() != arguments.len() {
                return Err("applied domain has an incomplete declaration telescope");
            }
            // The declaration application has its original subject and expression
            // occurrences. An identity substitution must preserve their source selections.
            let own_binders = parameters.iter().zip(arguments).all(|(parameter, argument)| {
                matches!(
                    program.type_reference_table.type_reference(*argument),
                    types::TypeReferenceNode::Named { symbol, .. } if *symbol == parameter.symbol
                )
            });
            (domain.clone(), own_binders)
        };
    if !own_binders {
        let source_subject = theory.subject_symbol;
        let subject = if source_subject.is_valid() {
            program.symbols.insert_generated_root_from(
                source_subject,
                program.symbols.get(source_subject).kind,
                theory.subject_name.as_str(),
            )
        } else {
            source_subject
        };
        let parameters = program.domain_type_parameters(&theory);
        let mut application = CallableApplication::for_type_parameters(
            declaration,
            parameters.iter().zip(arguments.iter().copied()),
            source_subject
                .is_valid()
                .then_some((source_subject, subject)),
        );
        theory.target_type = application.type_reference(program, theory.target_type)?;
        theory.subject_symbol = subject;
        if !theory.facts.is_empty() {
            theory.facts = application.facts(program, theory.facts)?;
        }
        if let Some(selection) = theory.cleanup_selection {
            theory.cleanup_selection = Some(apply_cleanup_selection(
                program,
                &mut application,
                selection,
                declaration,
                cleanup_arguments,
            )?);
        }
    }
    theory.type_parameters = Default::default();
    theory.index_arguments.clear();
    theory.semantic_id = identity;
    theory.semantic_roles.arithmetic_policy =
        theory.semantic_roles.arithmetic_policy.map(|_| identity);
    Ok(theory)
}

fn apply_cleanup_selection(
    program: &mut TypedTrees,
    application: &mut CallableApplication,
    selection: domain::CleanupSelection,
    declaration: SymbolHandle,
    cleanup_arguments: &mut Vec<StaticMachineArgument>,
) -> Result<domain::CleanupSelection, &'static str> {
    program
        .expression_table
        .copy_static_machine_arguments_into(selection.application, cleanup_arguments);
    if !cleanup_arguments.is_empty() {
        application.static_arguments(program, cleanup_arguments)?;
    }
    let selected = program
        .expression_table
        .retain_applied_static_machine_application(
            selection.application,
            declaration,
            cleanup_arguments.drain(..),
        );
    Ok(domain::CleanupSelection {
        application: selected,
        authorization: selection.authorization,
        subject: application.type_reference(program, selection.subject)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::{data, name::Identifier, types::TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn applied_cleanup_owns_its_qualified_members_and_lifetime_bindings() {
        use crate::source_state::expression::StaticSymbolApplication;
        use crate::source_state::static_applications::StaticMachineLifetimeBinding;

        let mut symbols = SymbolTableBuilder::new();
        let domain = symbols.insert_root(SymbolKind::Domain, SymbolNameRef::Static("Held"));
        let machine = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("release"));
        let parameter = data::TypeParameter {
            name: Identifier::generated("Element"),
            symbol: symbols
                .insert_children(
                    domain,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("Element"))],
                )
                .start(),
            kind: data::TypeParameterKind::Type,
            ..Default::default()
        };
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let subject = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: parameter.symbol,
                name: parameter.name.clone(),
            });
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let member = program
            .expression_table
            .insert_static_member(StaticMachineArgument {
                type_reference: subject,
                ..Default::default()
            });
        let argument = StaticMachineArgument {
            application: Some(Box::new(StaticSymbolApplication {
                member,
                lifetime_arguments: Box::new([]),
                arguments: Box::new([]),
            })),
            ..Default::default()
        };
        let original = program.expression_table.retain_static_machine_application(
            machine,
            Identifier::generated("release"),
            &[argument],
        );
        program
            .expression_table
            .static_machine_application_mut(original)
            .binding_declaration = machine;
        let binding = |argument| StaticMachineLifetimeBinding {
            parameter: Identifier::generated("storage"),
            argument: Identifier::generated(argument),
        };
        let selection = domain::CleanupSelection {
            application: original,
            subject,
            authorization: None,
        };
        let mut scratch = Vec::new();
        for lifetimes in [&[][..], &[binding("outer")][..]] {
            program
                .expression_table
                .set_static_machine_application_lifetimes(original, machine, lifetimes);
            let mut substitution =
                CallableApplication::for_type_parameters(domain, [(&parameter, unit)], None);
            let applied = apply_cleanup_selection(
                &mut program,
                &mut substitution,
                selection,
                domain,
                &mut scratch,
            )
            .unwrap();
            assert_eq!(applied.subject, unit);
            let table = &mut program.expression_table;
            let row = table.static_machine_application(applied.application);
            assert_eq!(row.lexical_owner, domain);
            assert_eq!(row.binding_declaration, machine);
            assert_eq!(row.lifetime_binding_declaration, machine);
            assert_eq!(
                table.static_machine_application_lifetimes(applied.application),
                lifetimes
            );
            let copied = table.static_machine_application_arguments(applied.application)[0]
                .application
                .as_ref()
                .unwrap()
                .member;
            assert_ne!(copied, member);
            assert_eq!(table.static_member(copied).unwrap().type_reference, unit);
            assert_eq!(table.static_member(member).unwrap().type_reference, subject);
            table.set_static_machine_application_lifetimes(
                applied.application,
                machine,
                &[binding("inner")],
            );
            assert_eq!(
                table.static_machine_application_lifetimes(original),
                lifetimes
            );
        }
    }

    #[test]
    fn a_refused_domain_coordinate_does_not_block_a_later_application_or_change_on_retry() {
        let mut symbols = SymbolTableBuilder::new();
        let declarations = ["MissingIndex", "GenericCarrier"].map(|name| {
            let declaration = symbols.insert_root(SymbolKind::Domain, SymbolNameRef::Static(name));
            let parameter = symbols
                .insert_children(
                    declaration,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("Element"))],
                )
                .start();
            (name, declaration, parameter)
        });
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let argument = program.type_reference_table.insert(TypeReferenceNode::Unit);
        for (name, declaration, parameter) in declarations {
            let index_is_missing = name == "MissingIndex";
            let target_type = if index_is_missing {
                argument
            } else {
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: parameter,
                        name: Identifier::generated("Element"),
                    })
            };
            let type_parameters = program
                .data_type_parameters
                .insert_many([data::TypeParameter {
                    name: Identifier::generated("Element"),
                    symbol: parameter,
                    kind: data::TypeParameterKind::Type,
                    ..Default::default()
                }]);
            let identity = program.semantic_domains.intern(name);
            program.push_domain_definition(domain::DomainDefinition {
                name: Identifier::generated(name),
                symbol: declaration,
                target_type,
                type_parameters,
                semantic_id: identity,
                ..Default::default()
            });
            let indices = if index_is_missing {
                std::slice::from_ref(&argument)
            } else {
                &[]
            };
            program
                .retain_domain_application(declaration, argument, indices)
                .unwrap();
        }
        assert!(prepare(&mut program, None, 0).is_empty());
        let rows = &program.applied_domain_applications;
        assert_eq!(
            rows.get(0)
                .unwrap()
                .theory
                .as_ref()
                .unwrap()
                .as_ref()
                .unwrap_err(),
            "domain index declaration is not its direct parameter telescope"
        );
        let valid = rows.get(1).unwrap();
        let theory = valid.theory.as_ref().unwrap().as_ref().unwrap();
        assert_eq!(theory.semantic_id, valid.identity);
        assert!(theory.type_parameters.is_empty());
        assert_eq!(
            program
                .type_reference_table
                .type_reference(theory.target_type),
            &TypeReferenceNode::Unit
        );
        let prepared = rows.clone();
        assert!(prepare(&mut program, None, 0).is_empty());
        assert_eq!(program.applied_domain_applications, prepared);
    }

    #[test]
    fn demanded_selection_skips_preexisting_undemanded_applied_domain_theories() {
        use crate::source_state::references::DeclarationSelection;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let domains = symbols.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Demanded")),
                (SymbolKind::Domain, SymbolNameRef::Static("Unused")),
                (SymbolKind::Domain, SymbolNameRef::Static("Stage04New")),
            ],
        );
        let demanded_sym = domains.handle_at(0);
        let unused_sym = domains.handle_at(1);
        let stage04_sym = domains.handle_at(2);
        let mut params = Vec::new();
        for sym in [demanded_sym, unused_sym, stage04_sym] {
            let param = symbols
                .insert_children(
                    sym,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
                )
                .handle_at(0);
            params.push(param);
        }
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        for ((sym, name), param) in [
            (demanded_sym, "Demanded"),
            (unused_sym, "Unused"),
            (stage04_sym, "Stage04New"),
        ]
        .into_iter()
        .zip(params)
        {
            let target = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: param,
                    name: Identifier::generated("T"),
                });
            let type_parameters = program
                .data_type_parameters
                .insert_many([data::TypeParameter {
                    name: Identifier::generated("T"),
                    symbol: param,
                    kind: data::TypeParameterKind::Type,
                    ..Default::default()
                }]);
            let semantic_id = program.semantic_domains.intern(name);
            program.push_domain_definition(domain::DomainDefinition {
                name: Identifier::generated(name),
                symbol: sym,
                target_type: target,
                type_parameters,
                semantic_id,
                ..Default::default()
            });
        }
        // Pre-existing rows (index 0 and 1): one demanded, one unused.
        program
            .retain_domain_application(demanded_sym, unit, &[])
            .unwrap();
        program
            .retain_domain_application(unused_sym, unit, &[])
            .unwrap();
        let watermark = program.applied_domain_applications.iter().len();
        // Post-watermark row (index 2): retained during Stage 04 itself.
        program
            .retain_domain_application(stage04_sym, unit, &[])
            .unwrap();

        let selection = DeclarationSelection::from_symbols([demanded_sym]);
        prepare(&mut program, Some(&selection), watermark);
        assert!(
            program
                .applied_domain_applications
                .get(0)
                .unwrap()
                .theory
                .is_some()
        );
        assert!(
            program
                .applied_domain_applications
                .get(1)
                .unwrap()
                .theory
                .is_none()
        );
        assert!(
            program
                .applied_domain_applications
                .get(2)
                .unwrap()
                .theory
                .is_some()
        );
    }
}
