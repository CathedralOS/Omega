use bignum::BigInt;
/* Closed-instance discovery, fixed-point synthesis and the ordered rewrite. */
use crate::declarations::generic_data::ClosedArgumentIdentity;
use crate::declarations::generic_data::ConstFactValue;
use crate::declarations::generic_data::ConstScalarValue;
use crate::declarations::generic_data::GenericData;
use crate::declarations::generic_data::Instantiation;
use crate::declarations::generic_data::PendingRewrite;
use crate::declarations::generic_data::canonicalize_closed_domain_indices;
use crate::declarations::generic_data::uses::{
    relabel_closed_data_uses_in_constants, relabel_closed_data_uses_in_exact_assignments,
    relabel_closed_data_uses_in_exact_calls_and_returns,
    relabel_closed_sum_memberships_from_local_types,
};
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;

use super::substitution::substitute_copied_type_names;
use super::work_domain::{GenericDataWorkDomain, SynthesisWork, TypePositionPurpose};
use crate::declarations::generic_data::evaluate_const_fact_expression;
use crate::declarations::generic_data::evaluate_const_membership_fact;
use crate::declarations::generic_data::normalize_domain_head_positions;
use crate::declarations::generic_data::normalize_generic_template_const_expressions;
use crate::declarations::generic_data::prepare_closed_application;

use super::substitution::fold_impossible_case_memberships;
use super::substitution::variant_fact_verdict;
use super::{SortedMap, SortedSet};
use crate::declarations::declaration_selection::ConstantSelection;
use crate::declarations::generic_data::replace_const_expression_names_from;
use crate::declarations::generic_data::substitute_member;
use crate::declarations::type_equations::normalized_boolean_argument;
use arena::Handle;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use numeric_literals::IntegerLiteral;
use numeric_literals::IntegerRadix;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::DataDefinition;
use syntax_trees::item::DataMember;
use syntax_trees::item::Item;
use syntax_trees::item::ProofFact;
use syntax_trees::item::TypeParameterKind;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::types::TypeReferenceNode;

pub(super) fn desugar_generic_data_instances_in(
    syntax: &mut SyntaxTrees,
    warnings: &mut Vec<Diagnostic>,
    selection: Option<&ConstantSelection>,
    domain: GenericDataWorkDomain<'_>,
) -> Result<(), Vec<Diagnostic>> {
    if domain.type_roots.is_empty() && domain.declarations.is_empty() {
        return Ok(());
    }
    let work = SynthesisWork::new(syntax, domain);

    let mut generic_data: crate::tables::HandleMap<syntax_trees::item::Item, GenericData> =
        crate::tables::HandleMap::new();
    for &declaration in syntax.root_item_handles() {
        let Some(definition) = syntax.root_item(declaration).as_data() else {
            continue;
        };
        if definition.type_parameters.is_empty() {
            continue;
        }
        if !definition.conformance_bounds.is_empty() {
            continue;
        }
        if matches!(
            definition.name.as_str(syntax),
            "IntervalSet" | "CountedQuantity"
        ) && selection.and_then(|selection| {
            selection
                .header_symbols()
                .bundled_core_file(definition.name.source_span())
        }) == Some(language_core::bundled_files::BundledFile::CoreContent)
        {
            continue;
        }
        let definition_parameters =
            syntax_items(syntax).type_parameters(definition.type_parameters);
        // A package's field witnesses stay on its declaration, and a machine
        // binder has no concrete data instance here; value binders behave like
        // const indices (`Index<Limit: u32>` applied as `Index<5>`).
        if definition_parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::SomeType | TypeParameterKind::Machine { .. }
            )
        }) {
            continue;
        }
        let parameter_names = definition_parameters
            .iter()
            .map(|parameter| parameter.name.as_str(syntax).to_string())
            .collect::<Vec<_>>();
        let const_parameter_types = definition_parameters
            .iter()
            .map(|parameter| match parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => Some(type_reference),
                _ => None,
            })
            .collect();
        let type_equations = if definition.requires_facts.is_empty() {
            Vec::new()
        } else {
            super::equations::classify_type_equations(
                syntax,
                definition_parameters,
                syntax.tables.items.proof_facts(definition.requires_facts),
            )
        };
        generic_data.insert(
            declaration,
            GenericData {
                declaration,
                name: definition.name.as_str(syntax).to_owned(),
                origin_name: definition.name.clone(),
                is_public: definition.is_public,
                lifetime_parameters: definition.lifetime_parameters.clone(),
                parameter_names,
                const_parameter_types,
                cleanup_selection: definition.cleanup_selection.clone(),
                requires_facts: definition.requires_facts,
                type_equations,
                members: definition.members,
                properties: definition.properties,
                supply_mode: definition.supply_mode,
                quotient: definition.quotient.clone(),
            },
        );
    }
    let domain_head_positions = work.type_positions(syntax, TypePositionPurpose::Identity, true);
    normalize_domain_head_positions(syntax, selection, &domain_head_positions);

    canonicalize_closed_domain_indices(syntax, selection, warnings, &work)
        .map_err(|diagnostic| vec![diagnostic])?;

    if generic_data.is_empty() {
        return Ok(());
    }
    let mut synthesized = Vec::new();
    for &declaration in syntax.root_item_handles() {
        let Some(definition) = syntax.root_item(declaration).as_data() else {
            continue;
        };
        let Some(origin) = definition.generic_instance else {
            continue;
        };
        let Some(ClosedArgumentIdentity::Instance(template, argument_identity)) =
            super::closed_argument_identity(syntax, selection, origin, false)
        else {
            return Err(vec![
                Diagnostic::error(format!(
                    "existing generic instance `{}` lost its exact template and argument identity",
                    definition.name.as_str(syntax),
                ))
                .with_source_span(definition.name.source_span())
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        };
        let TypeReferenceNode::Generic { arguments, .. } =
            syntax.type_references.type_reference(origin)
        else {
            return Err(vec![
                Diagnostic::error(
                    "existing generic instance lost its original application structure",
                )
                .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            ]);
        };
        synthesized.push(Instantiation {
            synthetic_name: definition.name.as_str(syntax).to_owned(),
            declaration,
            template,
            argument_handles: syntax_type_references(syntax)
                .type_reference_handles(*arguments)
                .to_vec(),
            argument_identity,
        });
    }
    let mut round = 0usize;
    let mut rewrites: Vec<PendingRewrite> = Vec::new();
    let mut instantiations: Vec<Instantiation> = Vec::new();
    loop {
        if round > 0 {
            let domain_positions = work.type_positions(syntax, TypePositionPurpose::Identity, true);
            normalize_domain_head_positions(syntax, selection, &domain_positions);
            canonicalize_closed_domain_indices(syntax, selection, warnings, &work)
                .map_err(|diagnostic| vec![diagnostic])?;
        }
        round += 1;
        let identity_positions = work.type_positions(syntax, TypePositionPurpose::Identity, false);
        if identity_positions.is_empty() {
            break;
        }
        let mut storage_positions: Option<
            crate::tables::HandleSet<syntax_trees::types::TypeReferenceNode>,
        > = None;
        rewrites.clear();
        instantiations.clear();
        for position in identity_positions {
            let Some(application) =
                prepare_closed_application(syntax, &generic_data, selection, position, warnings)
                    .map_err(|diagnostic| vec![diagnostic])?
            else {
                continue;
            };
            let prior = synthesized
                .iter()
                .chain(instantiations.iter())
                .find(|instance| {
                    instance.template == application.template
                        && instance.argument_identity == application.argument_identity
                });
            if prior.is_none()
                && !storage_positions
                    .get_or_insert_with(|| {
                        work.type_positions(syntax, TypePositionPurpose::Materialization, false)
                            .into_iter()
                            .collect()
                    })
                    .contains(&position)
            {
                continue;
            }
            let is_new = prior.is_none();
            let synthetic_name = if let Some(prior) = prior {
                prior.synthetic_name.clone()
            } else {
                let display = format!(
                    "{}<{}>",
                    generic_data[&application.template].name,
                    application.argument_names.join(", ")
                );
                if synthesized
                    .iter()
                    .chain(instantiations.iter())
                    .any(|instance| instance.synthetic_name == display)
                {
                    format!("{display}__{}", synthesized.len() + instantiations.len())
                } else {
                    display
                }
            };
            let lookup_prefix = if let Some(selection) = selection {
                let Some(path) = selection.data_lookup_path(syntax, &application.base_name) else {
                    continue;
                };
                path.rsplit_once("::").map(|(prefix, _)| prefix.to_owned())
            } else {
                None
            };
            let (lookup_name, synthetic_for_instance) = if is_new {
                let lookup_name = if let Some(prefix) = lookup_prefix {
                    format!("{prefix}::{synthetic_name}")
                } else {
                    synthetic_name.clone()
                };
                (lookup_name, Some(synthetic_name))
            } else {
                let lookup_name = if let Some(prefix) = lookup_prefix {
                    format!("{prefix}::{synthetic_name}")
                } else {
                    synthetic_name
                };
                (lookup_name, None)
            };
            rewrites.push(PendingRewrite {
                type_reference: position,
                synthetic_name: lookup_name,
                lifetime_arguments: application.lifetime_arguments,
            });
            if let Some(synthetic_name) = synthetic_for_instance {
                instantiations.push(Instantiation {
                    synthetic_name,
                    declaration: Handle::invalid(),
                    template: application.template,
                    argument_handles: application.argument_handles,
                    argument_identity: application.argument_identity,
                });
            }
        }
        if rewrites.is_empty() {
            break;
        }
        if !instantiations.is_empty() {
            syntax.share_pages();
            let snapshot = syntax.clone();
            for instance in instantiations.drain(..) {
                synthesize_instance(
                    syntax,
                    &snapshot,
                    warnings,
                    &mut synthesized,
                    &generic_data,
                    selection,
                    instance,
                )?;
            }
        }

        for rewrite in rewrites.drain(..) {
            let base_span =
                match syntax_type_references(syntax).type_reference(rewrite.type_reference) {
                    TypeReferenceNode::Generic { base_name, .. } => base_name.source_span(),
                    _ => continue,
                };
            let original = syntax_type_references(syntax)
                .type_reference(rewrite.type_reference)
                .clone();
            let instance_name = Identifier::new(rewrite.synthetic_name, base_span);
            let application = syntax.tables.type_references.insert(original);
            syntax
                .tables
                .type_references
                .retain_generic_application_origin(rewrite.type_reference, application);
            let rewritten = if rewrite.lifetime_arguments.is_empty() {
                TypeReferenceNode::Named(instance_name)
            } else {
                TypeReferenceNode::Generic {
                    base_name: instance_name,
                    lifetime_arguments: rewrite.lifetime_arguments,
                    arguments: HandleSpan::empty(),
                }
            };
            syntax
                .tables
                .type_references
                .replace_type_reference(rewrite.type_reference, rewritten);
        }
    }

    let declarations = if domain.declarations.is_empty() && !synthesized.is_empty() {
        syntax.root_item_handles().to_vec()
    } else {
        work.declarations(syntax)
    };
    if !synthesized.is_empty() {
        relabel_closed_data_uses_in_constants(syntax, &synthesized, selection, &declarations);
        relabel_closed_data_uses_in_exact_assignments(
            syntax,
            &synthesized,
            selection,
            &declarations,
        );
        relabel_closed_data_uses_in_exact_calls_and_returns(
            syntax,
            &synthesized,
            selection,
            &declarations,
        );
        relabel_closed_sum_memberships_from_local_types(
            syntax,
            &synthesized,
            selection,
            &declarations,
        );
    }

    normalize_generic_template_const_expressions(syntax, selection, warnings, &declarations)
        .map_err(|diagnostic| vec![diagnostic])?;
    Ok(())
}

/*
    Build one closed instance of a generic data declaration, unless an
    earlier round already built the same template and argument tuple: the
    template's members and facts with its type and `const` parameters
    substituted, as a new concrete record.
*/
fn synthesize_instance(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    warnings: &mut Vec<Diagnostic>,
    synthesized: &mut Vec<Instantiation>,
    generic_data: &crate::tables::HandleMap<syntax_trees::item::Item, GenericData>,
    selection: Option<&ConstantSelection>,
    mut instance: Instantiation,
) -> Result<(), Vec<Diagnostic>> {
    if synthesized.iter().any(|prior| {
        prior.template == instance.template && prior.argument_identity == instance.argument_identity
    }) {
        return Ok(());
    }
    let base_info = &generic_data[&instance.template];
    let substitution: SortedMap<String, TypeReferenceHandle> = base_info
        .parameter_names
        .iter()
        .cloned()
        .zip(instance.argument_handles.iter().copied())
        .collect();
    let has_const_params = base_info.const_parameter_types.iter().any(Option::is_some);
    let has_requires_facts = !base_info.requires_facts.is_empty();
    let mut const_parameter_values: SortedMap<String, BigInt> = SortedMap::new();
    let mut const_parameter_types = SortedMap::new();
    let mut const_expressions: SortedMap<String, ExpressionNode> = SortedMap::new();
    let mut const_parameter_scalars: SortedMap<String, ConstScalarValue> = SortedMap::new();
    if has_const_params {
        for ((name, parameter_type), &argument) in base_info
            .parameter_names
            .iter()
            .zip(&base_info.const_parameter_types)
            .zip(&instance.argument_handles)
        {
            let Some(parameter_type) = *parameter_type else {
                continue;
            };
            let carrier = crate::declarations::generic_data::const_integer_type(
                syntax,
                parameter_type,
                selection,
            );
            if has_requires_facts && let Some(carrier) = carrier {
                const_parameter_types.insert(name.clone(), carrier);
            }
            let Some(named) = syntax_type_references(syntax)
                .type_reference(argument)
                .as_named()
            else {
                continue;
            };
            let raw = named.as_str(syntax);
            if let Ok(value) = raw.parse::<BigInt>() {
                use numeric_literals::IntegerLanding;
                let Some(landed_type) = carrier else {
                    return Err(vec![
                        Diagnostic::error(format!(
                            "const parameter `{name}` must have a supported integer type"
                        ))
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConstGenericArgument,
                        ),
                    ]);
                };
                let literal = IntegerLiteral::from_parts(
                    value.is_negative(),
                    IntegerRadix::Decimal,
                    value.abs().to_string().as_str(),
                )
                .expect("a concrete const argument is a valid decimal integer literal")
                .with_landing(IntegerLanding {
                    landed_type,
                    domain: numerics::arithmetic::ArithmeticDomain::Exact,
                });
                const_expressions.insert(name.clone(), ExpressionNode::Integer(literal));
                if has_requires_facts {
                    const_parameter_scalars.insert(
                        name.clone(),
                        ConstScalarValue::DeclaredInteger {
                            value: value.clone(),
                            integer_type: landed_type,
                        },
                    );
                    const_parameter_values.insert(name.clone(), value);
                }
            } else if let Some(boolean) = normalized_boolean_argument(raw) {
                const_expressions.insert(name.clone(), ExpressionNode::Boolean(boolean));
                if has_requires_facts {
                    const_parameter_scalars
                        .insert(name.clone(), ConstScalarValue::Boolean(boolean));
                }
            }
        }
    }

    let type_watermark = syntax.type_references.node_count();
    let type_count_before = syntax.type_references.type_reference_count();
    let fact_expression_watermark = syntax.expressions.frontier();
    let mut impossible_variants: SortedSet<String> = SortedSet::new();
    let mut first_fact = Handle::invalid();
    let mut fact_count = 0u32;
    if has_requires_facts {
        let mut type_identities: Option<SortedMap<String, ClosedArgumentIdentity>> = None;
        let mut template_variant_names: Option<Vec<&str>> = None;
        let mut copied_fact_roots: Vec<ExpressionHandle> = Vec::new();
        for (offset, fact) in syntax_items(snapshot)
            .proof_facts(base_info.requires_facts)
            .iter()
            .enumerate()
        {
            if base_info
                .type_equations
                .iter()
                .any(|equation| equation.fact_offset == offset)
            {
                continue;
            }
            let fact_warning_start = warnings.len();
            let const_result = match fact {
                ProofFact::Expression(expression) => evaluate_const_fact_expression(
                    snapshot,
                    *expression,
                    &const_parameter_scalars,
                    selection,
                    warnings,
                )
                .map(|value| match value {
                    Some(ConstFactValue::Boolean(value)) => Some(value),
                    _ => None,
                }),
                ProofFact::Membership(membership) => evaluate_const_membership_fact(
                    snapshot,
                    membership,
                    &const_parameter_values,
                    &const_parameter_types,
                    selection,
                    warnings,
                ),
            }
            .map_err(|reason| {
                vec![
                    Diagnostic::error(format!(
                        "const fact for generic instance `{}` is invalid: {reason}",
                        instance.synthetic_name
                    ))
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::InvalidConstGenericArgument,
                    ),
                ]
            })?;
            if const_result == Some(true) {
                continue;
            }
            warnings.truncate(fact_warning_start);
            let source = Handle::from_parts(
                base_info
                    .requires_facts
                    .start()
                    .arena_index()
                    .checked_add(u32::try_from(offset).expect("proof fact offset overflow"))
                    .expect("proof fact source handle overflow"),
                base_info.requires_facts.start().generation(),
            );
            let handle = syntax.copy_proof_fact_from(snapshot, source);
            let copied_root = match syntax.items.proof_fact(handle) {
                ProofFact::Expression(root) => Some(*root),
                _ => None,
            };
            if let Some(copied_root) = copied_root {
                let identities = type_identities.get_or_insert_with(|| {
                    let Some(template) = snapshot.root_item(instance.template).as_data() else {
                        unreachable!("a discovered template is a data item");
                    };
                    syntax_items(snapshot)
                        .type_parameters(template.type_parameters)
                        .iter()
                        .zip(instance.argument_identity.iter())
                        .filter(|(parameter, _)| matches!(parameter.kind, TypeParameterKind::Type))
                        .map(|(parameter, identity)| {
                            (parameter.name.as_str(snapshot).to_owned(), identity.clone())
                        })
                        .collect()
                });
                super::substitution::decide_instance_type_equalities(
                    syntax,
                    copied_root,
                    identities,
                    selection,
                    &instance.synthetic_name,
                )?;
                copied_fact_roots.push(copied_root);
                let variant_names = template_variant_names.get_or_insert_with(|| {
                    syntax_items(snapshot)
                        .data_members(base_info.members)
                        .iter()
                        .filter_map(|member| match member {
                            DataMember::Variant(variant) => Some(variant.name.as_str(snapshot)),
                            _ => None,
                        })
                        .collect()
                });
                for &variant_name in variant_names.iter() {
                    if impossible_variants.contains(variant_name) {
                        continue;
                    }
                    if matches!(
                        variant_fact_verdict(syntax, copied_root, &base_info.name, variant_name),
                        super::substitution::VariantFactVerdict::Refuted
                    ) {
                        impossible_variants.insert(variant_name.to_owned());
                    }
                }
            }
            if fact_count == 0 {
                first_fact = handle;
            }
            fact_count += 1;
        }
        if !impossible_variants.is_empty() {
            for copied_root in copied_fact_roots {
                fold_impossible_case_memberships(
                    syntax,
                    copied_root,
                    &base_info.name,
                    &impossible_variants,
                );
            }
        }
    }
    let requires_facts = HandleSpan::from_parts(first_fact, fact_count);

    let properties = base_info.properties;
    let mut first: Handle<DataMember> = Handle::invalid();
    let mut count = 0u32;
    for member in snapshot.tables.items.data_members(base_info.members) {
        let substituted = substitute_member(
            syntax,
            snapshot,
            member.clone(),
            &substitution,
            &impossible_variants,
            selection,
            warnings,
        )
        .map_err(|diagnostic| vec![diagnostic])?;
        let handle = syntax.tables.items.append_data_member(substituted);
        if count == 0 {
            first = handle;
        }
        count += 1;
    }
    if syntax.type_references.type_reference_count() > type_count_before && !substitution.is_empty()
    {
        let copied_types = syntax_type_references(syntax).named_nodes_from(type_watermark, syntax);
        substitute_copied_type_names(syntax, copied_types, &substitution);
    }
    let origin_arguments = syntax
        .tables
        .type_references
        .insert_type_reference_handles(instance.argument_handles.iter().copied());
    let generic_instance = syntax
        .tables
        .type_references
        .insert(TypeReferenceNode::Generic {
            base_name: base_info.origin_name.clone(),
            lifetime_arguments: Vec::new(),
            arguments: origin_arguments,
        });
    if !const_expressions.is_empty() {
        replace_const_expression_names_from(syntax, fact_expression_watermark, &const_expressions);
    }
    let cleanup_selection = base_info.cleanup_selection.clone().map(|cleanup| {
        Box::new(super::substitution::substitute_cleanup_selection(
            syntax,
            snapshot,
            *cleanup,
            &substitution,
            selection,
            warnings,
        ))
    });
    // A quotient application is the quotient of the carrier applied at the
    // same arguments, by the relation and conformance applied at them.
    let quotient = base_info.quotient.clone().map(|mut quotient| {
        let mut substitute = |syntax: &mut SyntaxTrees, handle| {
            super::substitution::substitute_type_reference(
                syntax,
                snapshot,
                handle,
                &substitution,
                selection,
                warnings,
            )
        };
        quotient.carrier = substitute(syntax, quotient.carrier);
        let mut substitute_span =
            |syntax: &mut SyntaxTrees, span: HandleSpan<TypeReferenceHandle>| {
                if span.is_empty() {
                    return span;
                }
                let substituted = snapshot
                    .type_references
                    .type_reference_handles(span)
                    .iter()
                    .map(|&handle| substitute(syntax, handle))
                    .collect::<Vec<_>>();
                syntax
                    .tables
                    .type_references
                    .insert_type_reference_handles(substituted)
            };
        quotient.relation_arguments = substitute_span(syntax, quotient.relation_arguments);
        if let Some(selection) = &mut quotient.equivalence {
            selection.relation_arguments = substitute_span(syntax, selection.relation_arguments);
            selection.trait_arguments = substitute_span(syntax, selection.trait_arguments);
            selection.conformance_arguments =
                substitute_span(syntax, selection.conformance_arguments);
        }
        quotient
    });
    let declaration = syntax.push_root_item(Item::Data(DataDefinition {
        name: Identifier::new(
            instance.synthetic_name.as_str(),
            base_info.origin_name.source_span(),
        ),
        is_public: base_info.is_public,
        supply_mode: base_info.supply_mode,
        lifetime_parameters: base_info.lifetime_parameters.clone(),
        type_parameters: HandleSpan::default(),
        conformance_bounds: Vec::new(),
        generic_instance: Some(generic_instance),
        cleanup_selection,
        properties,
        requires_facts,
        members: HandleSpan::from_parts(first, count),
        quotient,
    }));

    instance.declaration = declaration;
    synthesized.push(instance);

    Ok(())
}
