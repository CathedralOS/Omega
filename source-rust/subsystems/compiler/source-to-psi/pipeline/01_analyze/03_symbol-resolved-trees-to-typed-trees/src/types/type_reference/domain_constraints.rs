use super::carrier_qualifications::CarrierQualifications;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state::TypedTrees;
use crate::source_state::domain::{DomainDefinition, domain_by_symbol};
use crate::source_state::name::Identifier;
use crate::source_state::types::{DomainConstraint, DomainConstraintSubject, TypeConstraintNode};
use crate::source_symbols::JoinedPath;
use crate::types::type_reference::domain_aliases::expand_domain_reference;
use diagnostics::Diagnostic;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AliasForm {
    Selected,
    Expanded,
}

pub(crate) fn normalize_domain_constraints(
    source: &SymbolResolvedTrees,
    program: &mut TypedTrees,
    type_reference_frontier: usize,
) -> Result<(), Diagnostic> {
    let sites = program
        .type_reference_table
        .type_reference_rows_from(type_reference_frontier)
        .filter_map(|(site, node)| match node {
            crate::source_state::types::TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => Some((site, *base_type, *constraints)),
            _ => None,
        })
        .collect::<Vec<_>>();

    for (site, carrier, constraints) in sites {
        normalize_constraint_span(
            source,
            program,
            site,
            carrier,
            constraints,
            AliasForm::Expanded,
        )?;
    }
    Ok(())
}

/// Recompute retained `SemanticDomainId`s for parameterized domain constraints
/// after operator-call rewriting mutates const index expressions in place.
pub(crate) fn refresh_indexed_domain_applications(
    program: &mut TypedTrees,
    type_reference_frontier: usize,
) -> Result<(), Diagnostic> {
    let sites = program
        .type_reference_table
        .type_reference_rows_from(type_reference_frontier)
        .filter_map(|(site, node)| match node {
            crate::source_state::types::TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => Some((site, *base_type, *constraints)),
            _ => None,
        })
        .collect::<Vec<_>>();
    for (_site, carrier, constraints_span) in sites {
        let has_parameterized_domain = program
            .type_reference_table
            .constraints(constraints_span)
            .iter()
            .any(|constraint| {
                matches!(
                    constraint,
                    TypeConstraintNode::Domain(domain)
                        if domain.subject == DomainConstraintSubject::Declared
                            && domain.symbol.is_valid()
                            && !domain.arguments.is_empty()
                )
            });
        if !has_parameterized_domain {
            continue;
        }
        let mut constraints = program
            .type_reference_table
            .constraints(constraints_span)
            .to_vec();
        let mut changed = false;
        for constraint in &mut constraints {
            if let TypeConstraintNode::Domain(domain) = constraint
                && domain.subject == DomainConstraintSubject::Declared
                && domain.symbol.is_valid()
                && !domain.arguments.is_empty()
            {
                let indices = super::canonical_domain_indices(
                    program,
                    domain.symbol,
                    carrier,
                    domain.arguments.as_slice().into(),
                )?;
                let semantic_id =
                    program.retain_domain_application(domain.symbol, carrier, &indices)?;
                if semantic_id != domain.semantic_id {
                    domain.semantic_id = semantic_id;
                    changed = true;
                }
            }
        }
        if changed {
            for (target, value) in program
                .type_reference_table
                .constraints_mut(constraints_span)
                .iter_mut()
                .zip(constraints)
            {
                *target = value;
            }
        }
    }
    Ok(())
}

pub(crate) fn normalize_domain_constraints_for_type(
    source: &SymbolResolvedTrees,
    program: &mut TypedTrees,
    type_reference: crate::source_state::types::TypeReferenceHandle,
) -> Result<(), Diagnostic> {
    normalize_written_domains(source, program, type_reference, AliasForm::Expanded)
}

pub(super) fn normalize_written_domains(
    source: &SymbolResolvedTrees,
    program: &mut TypedTrees,
    type_reference: crate::source_state::types::TypeReferenceHandle,
    aliases: AliasForm,
) -> Result<(), Diagnostic> {
    match program.type_reference_table.type_reference(type_reference) {
        crate::source_state::types::TypeReferenceNode::Reference { referee, .. } => {
            let referee = *referee;
            normalize_written_domains(source, program, referee, aliases)?;
        }
        crate::source_state::types::TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let (base_type, constraints) = (*base_type, *constraints);
            // A transparent alias can supply an inner qualification needed
            // to select the written outer domain.
            normalize_written_domains(source, program, base_type, aliases)?;
            normalize_constraint_span(
                source,
                program,
                type_reference,
                base_type,
                constraints,
                aliases,
            )?
        }
        _ => {}
    }
    Ok(())
}

fn normalize_constraint_span(
    source: &SymbolResolvedTrees,
    program: &mut TypedTrees,
    site: crate::source_state::types::TypeReferenceHandle,
    carrier: crate::source_state::types::TypeReferenceHandle,
    constraints: arena::HandleSpan<TypeConstraintNode>,
    aliases: AliasForm,
) -> Result<(), Diagnostic> {
    if !program
        .type_reference_table
        .constraints(constraints)
        .iter()
        .any(|constraint| matches!(constraint, TypeConstraintNode::Domain(_)))
    {
        return Ok(());
    }
    let authored = program
        .type_reference_table
        .constraints(constraints)
        .to_vec();
    let mut normalized = Vec::with_capacity(authored.len());
    let mut expanded_alias = false;

    let mut available = None;
    for constraint in authored {
        let TypeConstraintNode::Domain(domain_constraint) = constraint else {
            normalized.push(constraint);
            continue;
        };
        let authored_name = domain_constraint.name.as_str();
        let reference = domain_constraint
            .source_selection
            .map(|selection| selection.source_span)
            .filter(|span| span.span.start != span.span.end);
        let (matches, names_no_visible_domain) = written_domain_candidates(
            source,
            program,
            site,
            carrier,
            &domain_constraint,
            reference,
            &mut available,
        )?;
        /*
            Distinct visible domains competing for one authored spelling
            reject: neither the referencing module, its package nor import
            order selects a winner (`wiki/spec/language/modules.md#resolution`).
        */
        if let (Some(reference), [first, second, ..]) = (reference, matches.as_slice()) {
            let mut imports = source
                .symbols
                .source_file_aliases(reference.source_id)
                .map(|alias| format!("|{alias}|"))
                .collect::<Vec<_>>();
            if imports.len() > 1 {
                if !imports.is_sorted() {
                    imports.sort_unstable();
                }
                imports.dedup();
            }
            return Err(Diagnostic::error(format!(
                "ambiguous domain `{authored_name}`: competing visible declarations `{}` and `{}`; source imports: {}",
                source.symbols.display_path(first.symbol, "::"),
                source.symbols.display_path(second.symbol, "::"),
                if imports.is_empty() {
                    "(none)".to_owned()
                } else {
                    imports.join(", ")
                },
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAmbiguous)
            .with_source_span(reference));
        }
        let [domain] = matches.as_slice() else {
            normalized.push(TypeConstraintNode::Domain(DomainConstraint {
                names_no_visible_domain,
                ..domain_constraint
            }));
            continue;
        };

        check_domain_arity(
            program,
            domain,
            domain_constraint.arguments.len(),
            reference,
        )?;
        if let Some(authored) = domain_constraint.source_selection
            && let Some(exposure) = authored.authored_exposure
        {
            program
            .record_resolved_authored_declaration_selection_once(
                authored.source_span,
                exposure,
                crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainMembership,
                domain.symbol,
            )
            .map_err(|error| {
                Diagnostic::error(format!(
                    "internal compiler error: failed to record domain-constraint selection: {error:?}"
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid)
                .with_source_span(authored.source_span)
            })?;
        }

        // A parameter publishes its entry contract before the cohort admits
        // constants in their authored occurrences. Both need the same identity.
        let indices = super::canonical_domain_indices(
            program,
            domain.symbol,
            carrier,
            domain_constraint.arguments.as_slice().into(),
        )?;
        let semantic_id = program.retain_domain_application(domain.symbol, carrier, &indices)?;
        if domain.alias.is_none() || aliases == AliasForm::Selected {
            normalized.push(TypeConstraintNode::Domain(DomainConstraint {
                product_input: domain_constraint.product_input,
                ..domain.applied_constraint(
                    domain_constraint.name,
                    domain_constraint.arguments,
                    semantic_id,
                )
            }));
            continue;
        }

        expanded_alias = true;
        let source_domain = source
            .domain_definition_by_symbol(domain.symbol)
            .expect("typed alias declaration must have a resolved source");
        for atom in expand_domain_reference(
            source,
            program,
            domain.symbol,
            vec![source_domain.name.clone()],
        )? {
            let name = if atom.symbol.is_valid() {
                atom.path
                    .last()
                    .map(crate::lowerer::name::lower_name)
                    .unwrap_or_else(|| Identifier::generated(""))
            } else {
                Identifier::generated(atom.path.joined_path())
            };
            let (identity, arguments) = if let Some(applied) = atom.application {
                applied
            } else if domain_by_symbol(program, atom.symbol).is_some_and(|member| {
                crate::source_state::domain::index_parameters(program, member).is_empty()
            }) {
                (
                    program.retain_domain_application(
                        atom.symbol,
                        atom.carrier.unwrap_or(carrier),
                        &[],
                    )?,
                    Vec::new(),
                )
            } else {
                (Default::default(), Vec::new())
            };
            let constraint = if let Some(member) = domain_by_symbol(program, atom.symbol) {
                member.applied_constraint(name, arguments, identity)
            } else {
                DomainConstraint {
                    name,
                    symbol: atom.symbol,
                    ..Default::default()
                }
            };
            normalized.push(TypeConstraintNode::Domain(constraint));
        }
    }

    if expanded_alias {
        let normalized = program.type_reference_table.insert_constraints(normalized);
        program
            .type_reference_table
            .set_constraint_span(site, normalized);
    } else {
        for (target, value) in program
            .type_reference_table
            .constraints_mut(constraints)
            .iter_mut()
            .zip(normalized)
        {
            *target = value;
        }
    }
    Ok(())
}

/// Select a visible declaration on the underlying carrier. When several
/// share a name, the written qualifications must distinguish their targets.
fn written_domain_candidates(
    source: &SymbolResolvedTrees,
    program: &mut TypedTrees,
    site: crate::source_state::types::TypeReferenceHandle,
    carrier: crate::source_state::types::TypeReferenceHandle,
    constraint: &DomainConstraint,
    reference: Option<source_text::SourceSpan>,
    available: &mut Option<CarrierQualifications>,
) -> Result<(Vec<DomainDefinition>, bool), Diagnostic> {
    let name = constraint.name.as_str();
    if constraint.subject != DomainConstraintSubject::Declared
        || (reference.is_none() && !constraint.symbol.is_valid())
    {
        return Ok((
            select_domain_candidates(
                source,
                program,
                carrier,
                name,
                reference,
                constraint.symbol,
                &constraint.arguments,
            ),
            false,
        ));
    }
    let mut visible =
        select_domain_candidates_where(source, program, name, reference, constraint.symbol, |_| {
            true
        });
    if visible.is_empty() {
        return Ok((Vec::new(), reference.is_some()));
    }
    if let [family] = visible.as_slice()
        && crate::source_state::domain::has_direct_index_telescope(program, family)
    {
        check_domain_arity(program, family, constraint.arguments.len(), reference)?;
    }
    let plain = program
        .type_reference_table
        .unconstrained_type_reference(carrier);
    let accepts = |family: &DomainDefinition| {
        crate::source_state::domain::domain_accepts_underlying_carrier(
            program,
            family,
            plain,
            &constraint.arguments,
        )
    };
    if let [family] = visible.as_slice()
        && accepts(family)
    {
        return Ok((visible, false));
    }
    if visible.iter().any(accepts) {
        visible.retain(accepts);
        let mut compatible = visible;
        if compatible.len() > 1 {
            let available = available.get_or_insert_with(|| {
                CarrierQualifications::for_type(source, program, site, plain)
            });
            available.retain_possible(
                source,
                program,
                plain,
                &mut compatible,
                &constraint.arguments,
            );
            if compatible.is_empty()
                && let Some(at) = reference
            {
                return Err(Diagnostic::error(format!(
                    "no visible domain `{name}` accepts the qualifications of type `{}`",
                    program.display_type_reference_with_constraints(carrier),
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
                .with_source_span(at));
            }
        }
        return Ok((compatible, false));
    }
    match reference {
        Some(at)
            if visible.iter().all(|family| {
                closed_domain_carriers(source, program, family, carrier, &constraint.arguments)
            }) =>
        {
            let application = if constraint.arguments.is_empty() {
                name.to_owned()
            } else {
                let arguments = constraint
                    .arguments
                    .iter()
                    .map(|argument| program.display_type_reference_with_constraints(*argument))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{name}<{arguments}>")
            };
            let undeclared_owner = match visible.as_slice() {
                [family] => {
                    source
                        .domain_definition_by_symbol(family.symbol)
                        .and_then(|definition| {
                            crate::types::undeclared_type_names::undeclared_type_name(
                                source,
                                &definition.target_type,
                            )
                        })
                }
                _ => None,
            };
            let message = if let Some(owner) = undeclared_owner {
                format!(
                    "domain `{application}` does not apply to type `{}` (owner type `{}` is not declared)",
                    program.display_type_reference_with_constraints(carrier),
                    owner.as_str(),
                )
            } else {
                format!(
                    "domain `{application}` does not apply to type `{}`",
                    program.display_type_reference_with_constraints(carrier),
                )
            };
            Err(Diagnostic::error(message)
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
                .with_source_span(at))
        }
        _ => Ok((Vec::new(), false)),
    }
}

fn check_domain_arity(
    program: &TypedTrees,
    domain: &DomainDefinition,
    actual: usize,
    source_span: Option<source_text::SourceSpan>,
) -> Result<(), Diagnostic> {
    let expected = crate::source_state::domain::index_parameters(program, domain).len();
    if expected == actual {
        return Ok(());
    }
    Err(Diagnostic {
        source_span,
        ..Diagnostic::error(format!(
            "wrong number of indices for domain family `{}` (expected {expected}, received {actual})",
            domain.name,
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::DomainIndexArityMismatch)
    })
}

/// A closed application can be diagnosed as a carrier mismatch only when
/// its input has a resolved owner and its substituted declaration target
/// either has a resolved owner or names an undeclared plain type.
fn closed_domain_carriers(
    source: &SymbolResolvedTrees,
    program: &TypedTrees,
    family: &DomainDefinition,
    carrier: crate::source_state::types::TypeReferenceHandle,
    arguments: &[crate::source_state::types::TypeReferenceHandle],
) -> bool {
    use crate::source_state::domain::{
        has_direct_index_telescope, index_argument_is_closed,
        index_argument_is_closed_with_substitutions, index_parameters,
    };
    use crate::source_state::type_identity::ExactOwnerTypeIdentityRequest;

    let parameters = index_parameters(program, family);
    if !has_direct_index_telescope(program, family)
        || parameters.len() != arguments.len()
        || !index_argument_is_closed(program, carrier)
        || !arguments
            .iter()
            .all(|argument| index_argument_is_closed(program, *argument))
    {
        return false;
    }
    if matches!(
        crate::source_state::domain::carrier_binding(program, family),
        Some(crate::source_state::domain::DomainCarrierBinding::IntegerWidth(_))
    ) {
        return program
            .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                type_reference: carrier,
                substitutions: &[],
                lifetime_scope: None,
                binders: &[],
                exact_toolchain_sources: &[],
            })
            .is_some();
    }
    let substitutions = parameters
        .iter()
        .zip(arguments)
        .map(|(parameter, argument)| (parameter.symbol, *argument))
        .collect::<Vec<_>>();
    let has_resolved_carrier = program
        .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
            type_reference: carrier,
            substitutions: &[],
            lifetime_scope: None,
            binders: &[],
            exact_toolchain_sources: &[],
        })
        .is_some();
    if !has_resolved_carrier
        || !index_argument_is_closed_with_substitutions(program, family.target_type, &substitutions)
    {
        return false;
    }
    program
        .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
            type_reference: family.target_type,
            substitutions: substitutions.as_slice(),
            lifetime_scope: None,
            binders: &[],
            exact_toolchain_sources: &[],
        })
        .is_some()
        || source
            .domain_definition_by_symbol(family.symbol)
            .is_some_and(|definition| {
                crate::types::undeclared_type_names::undeclared_type_name(
                    source,
                    &definition.target_type,
                )
                .is_some()
            })
}

pub(crate) fn select_domain_candidates(
    source: &SymbolResolvedTrees,
    program: &TypedTrees,
    carrier: crate::source_state::types::TypeReferenceHandle,
    authored_name: &str,
    reference: Option<source_text::SourceSpan>,
    retained: symbols::SymbolHandle,
    arguments: &[crate::source_state::types::TypeReferenceHandle],
) -> Vec<crate::source_state::domain::DomainDefinition> {
    select_domain_candidates_where(
        source,
        program,
        authored_name,
        reference,
        retained,
        |domain| {
            crate::source_state::domain::domain_accepts_carrier(program, domain, carrier, arguments)
        },
    )
}

/*
    The same visible-name selection with the carrier test supplied by the
    caller. A domain cast on an anonymous literal has no operand carrier to
    test against: there the one visible domain of that name supplies it.
*/
pub(crate) fn select_domain_candidates_where(
    source: &SymbolResolvedTrees,
    program: &TypedTrees,
    authored_name: &str,
    reference: Option<source_text::SourceSpan>,
    retained: symbols::SymbolHandle,
    accepts: impl Fn(&DomainDefinition) -> bool,
) -> Vec<crate::source_state::domain::DomainDefinition> {
    let selected = match reference {
        Some(span) => source.symbols.top_level_candidates_from_source(
            authored_name,
            &[symbols::SymbolKind::Domain],
            span,
        ),
        None if retained.is_valid() => vec![retained],
        None => Vec::new(),
    };
    let definitions = program.domain_definitions();
    let visible = |domain: &DomainDefinition| {
        source
            .symbols
            .source_reference_can_see_symbol(reference.unwrap_or_default(), domain.symbol)
    };
    if !selected.is_empty() {
        selected
            .into_iter()
            .filter_map(|symbol| domain_by_symbol(program, symbol))
            .filter(|domain| visible(domain) && accepts(domain))
            .cloned()
            .collect()
    } else {
        let Some(reference) = reference else {
            return Vec::new();
        };
        let mut merged = program.domain_positions_for_relative_spelling(authored_name);
        if authored_name.contains("::") {
            if let Some(symbol) = source.symbols.find_top_level_by_name_and_kinds_from_source(
                authored_name,
                &[symbols::SymbolKind::Domain],
                reference,
            ) {
                merged.extend(program.domain_positions_for_symbol(symbol));
            }
        } else {
            for symbol in source.symbols.root_children_named(authored_name) {
                if source.symbols.get(symbol).kind == symbols::SymbolKind::Domain {
                    merged.extend(program.domain_positions_for_symbol(symbol));
                }
            }
        }
        if merged.len() > 1 {
            if !merged.is_sorted() {
                merged.sort_unstable();
            }
            merged.dedup();
        }
        merged
            .into_iter()
            .filter_map(|position| {
                let domain = &definitions[position];
                (visible(domain)
                    && source
                        .symbols
                        .domain_name_reaches(domain.symbol, authored_name, reference)
                    && accepts(domain))
                .then(|| domain.clone())
            })
            .collect()
    }
}
