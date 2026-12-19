// Parses `trait` and `boundary trait` declarations, transparent refinements
// (`= Base`), trait fields, machine requirements, and `native callback` slots.

use crate::contracts::effects::EffectRow;
use crate::contracts::facts::parse_required_logical_proof_facts_until;
use crate::contracts::signatures::parse_signature_clauses;
use crate::declarations::data::parse_field_type;
use crate::declarations::machine_bodies::parse_body;
use crate::declarations::operators::parse_operator_spelling;
use crate::parameters::callable::{parse_optional_return_type, parse_parameter};
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::parameters::relevance::parse_binding_relevance_brackets;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::parameters::requirements::validate_machine_parameter_contracts;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::{TypeList, parse_type_list, parse_type_reference_handle};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{DataField, StateSignature, TraitDefinition};
use syntax_trees::types::TypeReferenceNode;
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_trait_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    is_boundary: bool,
) -> ParseResult<'tokens, 'source, TraitDefinition> {
    let input = input.take_contextual("trait")?;
    let (name, mut input) = input.take_identifier()?;
    let (generic_parameters, next) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::TraitRequirements,
    )?;
    input = next;
    let type_parameters = generic_parameters.type_parameters;
    let (refines, next) = if input.at_punctuation(PunctuationKind::Equal) {
        let after_equal = input.take_punctuation(PunctuationKind::Equal, "=")?;
        let (base, rest) = parse_type_reference_handle(syntax_trees, after_equal)?;
        (Some(base), rest)
    } else {
        (None, input)
    };
    input = next;
    let (parents, next) = if refines.is_some() {
        if input.at_punctuation(PunctuationKind::Colon) {
            return Err(input.error_here(
                "a transparent refinement declares its base with `= Base`; the `:` parent list belongs to ordinary traits",
            ));
        }
        (HandleSpan::empty(), input)
    } else {
        parse_trait_parents(syntax_trees, input)?
    };
    input = next;
    let mut requires_facts = arena::HandleSpan::empty();
    if input.at_contextual("requires") {
        if refines.is_some() {
            return Err(input.error_here(
                "a transparent refinement takes no `requires` clauses; bounds on its parameters belong to the base trait",
            ));
        }
        let ((), next) = reject_proposition_parameter_contracts(input)?;
        let ((), next) = parse_machine_parameter_contracts(syntax_trees, type_parameters, next)?;
        input = next;
        while input.at_contextual("requires") {
            input = input.take_contextual("requires")?;
            let (facts, rest) =
                parse_required_logical_proof_facts_until(syntax_trees, input, |input, _| {
                    input.is_empty()
                        || input.at_punctuation(PunctuationKind::LeftBrace)
                        || input.at_contextual("requires")
                })?;
            requires_facts.extend_contiguous(facts);
            input = rest;
        }
    }
    validate_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
    let conformance_bounds = generic_parameters.conformance_bounds;
    input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut requires = arena::HandleSpan::empty();
    let mut machines = arena::HandleSpan::empty();
    let mut fields = arena::HandleSpan::empty();
    let mut refinement_clauses = Vec::new();

    if refines.is_some() {
        while !input.at_punctuation(PunctuationKind::RightBrace) {
            match input.current_word_spelling() {
                Some("requires") => {
                    return Err(input.error_here(
                        "a refinement narrows its base contract; it cannot add `requires` requirements",
                    ));
                }
                Some("invariant") => {
                    return Err(input.error_here(
                        "the `invariant` clause is retired: a refinement narrows operational axes only",
                    ));
                }
                _ => {}
            }
            input = input.take_keyword(KeywordKind::Machine, "machine")?;
            let ((), next) =
                parse_refinement_clause(syntax_trees, input, refines, &mut refinement_clauses)?;
            input = next;
        }
        input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
        return Ok((
            TraitDefinition {
                is_boundary,
                is_public: false,
                name,
                lifetime_parameters: generic_parameters.lifetime_parameters,
                type_parameters,
                conformance_bounds,
                parents,
                requires: HandleSpan::empty(),
                machines: HandleSpan::empty(),
                fields: HandleSpan::empty(),
                requires_facts: HandleSpan::empty(),
                refines,
                refinement_clauses,
            },
            input,
        ));
    }

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        match input.current_word_spelling() {
            Some("invariant") => {
                return Err(input.error_here(
                    "`invariant` clauses are removed; use `requires` and `ensures` on traits, or put value-wide facts in the type's default domain",
                ));
            }
            Some("requires") => {
                let (required_trait, rest) = parse_trait_requirement(input)?;
                let handle = syntax_trees
                    .items
                    .append_identifier_path_member(required_trait);
                requires.push_contiguous(handle);
                input = rest;
                continue;
            }
            Some("default") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "the `default` keyword is retired: a trait machine with a body IS \
                     the default -- drop the keyword and keep the body",
                ));
            }
            Some("operator") => {
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "the `operator` introducer is retired: a trait requirement binds operator \
                     syntax as an ordinary machine -- write `machine + name(...)`, or \
                     `machine name(...)` without a token",
                ));
            }
            Some("machine") => {}
            Some(_) if input.at_name_like() => {
                let (field_name, after_field_name) = input.take_identifier()?;
                let (relevance, after_relevance) =
                    parse_binding_relevance_brackets(after_field_name, "trait-field")?;
                if !after_relevance.at_punctuation(PunctuationKind::Colon) {
                    return Err(input.error_here(
                        "expected `machine`, `requires`, or a field declaration (`name: Type;`) in trait body",
                    ));
                }
                let field_type_start =
                    after_relevance.take_punctuation(PunctuationKind::Colon, ":")?;
                let ((type_reference, mathematical_type), after_field_type) =
                    parse_field_type(syntax_trees, field_type_start)?;
                let after_field =
                    after_field_type.take_punctuation(PunctuationKind::Semicolon, ";")?;
                let handle = syntax_trees.items.append_trait_field(DataField {
                    identity: None,
                    name: field_name,
                    relevance,
                    type_reference,
                    mathematical_type,
                });
                fields.push_contiguous(handle);
                input = after_field;
                continue;
            }
            _ => {}
        }
        input = input.take_keyword(KeywordKind::Machine, "machine")?;
        let spelling = if input
            .first_punctuation()
            .is_some_and(|punctuation| punctuation != PunctuationKind::Semicolon)
        {
            let (spelling, rest) = parse_operator_spelling(input)?;
            input = rest;
            Some(spelling)
        } else {
            None
        };
        let (mut signature, rest) = parse_trait_machine_signature(syntax_trees, input)?;
        signature.spelling = spelling;
        let (clauses, rest) =
            parse_signature_clauses(syntax_trees, rest, signature.type_parameters)?;
        validate_machine_parameter_contracts(syntax_trees, signature.type_parameters, rest)?;
        let is_default = rest.at_punctuation(PunctuationKind::LeftBrace);
        if clauses.admitted_same_stack_bytes != 0 && (!is_boundary || is_default) {
            return Err(
                rest.error_here("`stack N bytes` requires a bodyless foreign boundary requirement")
            );
        }
        if !signature.native_callback_parameters.is_empty() && (!is_boundary || is_default) {
            return Err(rest.error_here(
                "`native callback ... from ...` is permitted only on a bodyless boundary-trait requirement",
            ));
        }
        if is_boundary && clauses.service_reach_keyword_source_spans.is_empty() {
            return Err(rest.error_here(format!(
                "boundary trait method `{}::{}` must declare an explicit `reaches` clause (use `reaches none` for pure methods)",
                name.as_str(syntax_trees),
                signature.name.as_str(syntax_trees),
            )));
        }
        if clauses.service_reach_is_installation_bound && (!is_boundary || is_default) {
            return Err(rest.error_here(
                "`reaches <= Bound` is permitted only on a bodyless boundary-trait requirement",
            ));
        }
        signature.service_reach_is_installation_bound = clauses.service_reach_is_installation_bound;
        signature.service_reach_keyword_source_spans = clauses.service_reach_keyword_source_spans;
        signature.service_reaches = clauses.service_reaches;
        signature.invokes = clauses.invokes;
        signature.suspends_keyword_source_spans = clauses.suspends_keyword_source_spans;
        signature.blocks_keyword_source_spans = clauses.blocks_keyword_source_spans;
        signature.suspends = clauses.suspends;
        signature.blocks = clauses.blocks;
        signature.suspend_modality = clauses.suspend_modality;
        signature.block_modality = clauses.block_modality;
        signature.admitted_same_stack_bytes = clauses.admitted_same_stack_bytes;
        signature.contracts = clauses.contracts;
        signature.terminates_guarantee = clauses.terminates_guarantee;
        signature.contract_axes = clauses.contract_axes;
        let (default_body, next) =
            parse_body(syntax_trees, rest, signature.return_type.is_valid())?;
        signature.default_body = default_body;
        let handle = syntax_trees.items.insert_state_signature(&signature);
        let handle = syntax_trees.items.append_state_signature_handle(handle);
        machines.push_contiguous(handle);
        input = next;
    }

    input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    Ok((
        TraitDefinition {
            is_boundary,
            is_public: false,
            name,
            lifetime_parameters: generic_parameters.lifetime_parameters,
            type_parameters,
            conformance_bounds,
            parents,
            requires,
            machines,
            fields,
            requires_facts,
            refines,
            refinement_clauses,
        },
        input,
    ))
}

fn parse_refinement_clause<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
    refines: Option<syntax_trees::types::TypeReferenceHandle>,
    clauses: &mut Vec<syntax_trees::item::TraitRefinementClause>,
) -> ParseResult<'tokens, 'source, ()> {
    let requirement = if input.at_punctuation(PunctuationKind::Asterisk) {
        input = input.take_punctuation(PunctuationKind::Asterisk, "*")?;
        None
    } else {
        let (first_member, rest) = input.take_identifier()?;
        input = rest;
        if !input.at_path_member() {
            Some(first_member)
        } else {
            input = input.take_path_separator()?;
            let (second_member, rest) = input.take_identifier()?;
            input = rest;
            let mut extra_qualifier = false;
            while input.at_path_member() {
                extra_qualifier = true;
                input = input.take_path_separator()?;
                let (_, rest) = input.take_identifier()?;
                input = rest;
            }
            let base_name =
                refines.and_then(
                    |base| match syntax_trees.type_references.type_reference(base) {
                        TypeReferenceNode::Named(name) => Some(name.as_str(syntax_trees)),
                        TypeReferenceNode::Generic { base_name, .. } => {
                            Some(base_name.as_str(syntax_trees))
                        }
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => None,
                    },
                );
            let qualifies_base =
                !extra_qualifier && base_name == Some(first_member.as_str(syntax_trees));
            if !qualifies_base {
                return Err(input.error_here(
                    "a refinement clause qualifies its requirement with the base trait name",
                ));
            }
            Some(second_member)
        }
    };
    if matches!(
        input.first_punctuation(),
        Some(PunctuationKind::LeftParen | PunctuationKind::Arrow | PunctuationKind::Less)
    ) {
        return Err(input.error_here(
            "a refinement clause names an existing base requirement; it declares no parameters, generics, or result",
        ));
    }
    let mut signature = crate::parameters::callable::blank_state_signature();
    signature.name = requirement
        .clone()
        .unwrap_or_else(|| Identifier::generated("*"));
    let mut authored_suspends = false;
    let mut authored_blocks = false;
    let mut authored_terminates = false;
    let mut authored_reaches = false;
    let mut contracts = Vec::new();
    loop {
        match input.current_word_spelling() {
            Some("ensures") => {
                if requirement.is_none() {
                    return Err(input.error_here(
                        "a refinement postcondition names one exact base requirement",
                    ));
                }
                let keyword_source_span = Some(input.current_source_span());
                input = input.take_contextual("ensures")?;
                let (binding, fact_input) = input.take_optional_label()?;
                let (facts, rest) = crate::contracts::facts::parse_required_proof_facts_until(
                    syntax_trees,
                    fact_input,
                    refinement_reaches_clause_boundary,
                    false,
                )?;
                contracts.push(syntax_trees::item::CapabilityContract {
                    kind: syntax_trees::item::CapabilityContractKind::Ensures,
                    keyword_source_span,
                    binding,
                    facts,
                });
                input = rest;
                continue;
            }
            Some("reaches") => {
                if authored_reaches {
                    return Err(
                        input.error_here("duplicate `reaches` clause on a refinement member")
                    );
                }
                authored_reaches = true;
                let after_keyword = input.take_contextual("reaches")?;
                if after_keyword.at_punctuation(PunctuationKind::LessEqual) {
                    return Err(after_keyword.error_here(
                        "`reaches <= Bound` is only allowed on an installation row; a refinement narrows the declared reach set",
                    ));
                }
                let mut reaches = EffectRow::default();
                let mut installation_bound = false;
                input = crate::contracts::effects::take_operational_reaches_clause(
                    syntax_trees,
                    input,
                    &mut signature.service_reach_keyword_source_spans,
                    &mut reaches,
                    &mut installation_bound,
                    refinement_reaches_clause_boundary,
                )?;
                signature.service_reaches = reaches.publish(syntax_trees);
                signature.contract_axes.reaches = language_core::ReachAxis::Closed;
                continue;
            }
            Some("suspends") => {
                if authored_suspends {
                    return Err(
                        input.error_here("duplicate `suspends` clause on a refinement member")
                    );
                }
                authored_suspends = true;
                signature
                    .suspends_keyword_source_spans
                    .push(input.current_source_span());
                input = input.take_contextual("suspends")?;
                (signature.suspend_modality, input) = refinement_operational_modality(input)?;
                signature.suspends = signature.suspend_modality.is_possible();
                continue;
            }
            Some("blocks") => {
                if authored_blocks {
                    return Err(
                        input.error_here("duplicate `blocks` clause on a refinement member")
                    );
                }
                authored_blocks = true;
                signature
                    .blocks_keyword_source_spans
                    .push(input.current_source_span());
                input = input.take_contextual("blocks")?;
                (signature.block_modality, input) = refinement_operational_modality(input)?;
                signature.blocks = signature.block_modality.is_possible();
                continue;
            }
            Some("terminates") => {
                if authored_terminates {
                    return Err(
                        input.error_here("duplicate `terminates?` clause on a refinement member")
                    );
                }
                authored_terminates = true;
                input = input.take_contextual("terminates")?;
                if input.at_punctuation(PunctuationKind::Question) {
                    input = input.take_punctuation(PunctuationKind::Question, "?")?;
                    signature.terminates_guarantee = false;
                    continue;
                }
                return Err(input.error_here_with_kind(
                    diagnostics::ParseRefusalKind::RetiredSyntax,
                    "bare `terminates` is retired: termination is the uniform default — write `terminates?` to opt out",
                ));
            }
            _ => break,
        }
    }
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    signature.contracts = if contracts.is_empty() {
        HandleSpan::empty()
    } else {
        crate::contracts::effects::publish_capability_contracts(syntax_trees, contracts)
    };
    clauses.push(syntax_trees::item::TraitRefinementClause {
        requirement,
        signature,
    });
    Ok(((), input))
}

fn refinement_operational_modality<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, language_core::OperationalModality> {
    if input.at_keyword(KeywordKind::False) {
        Ok((
            language_core::OperationalModality::Never,
            input.take_keyword(KeywordKind::False, "false")?,
        ))
    } else {
        crate::contracts::effects::operational_modality(input)
    }
}

fn refinement_reaches_clause_boundary(input: Input<'_, '_>) -> bool {
    if matches!(
        input.first_punctuation(),
        Some(PunctuationKind::Semicolon | PunctuationKind::RightBrace)
    ) {
        return true;
    }
    match input.current_word_spelling() {
        Some("requires" | "ensures") => true,
        Some(
            "terminates" | "decreases" | "reaches" | "effects" | "invokes" | "suspends" | "blocks"
            | "crashes" | "boundary",
        ) => !input.clause_word_is_an_operand(),
        _ => false,
    }
}

/// A relation family declares its signature as its binder's mathematical
/// type; the former `requires proposition Relation(...);` clause is retired.
fn reject_proposition_parameter_contracts<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ()> {
    if input.at_contextual("requires")
        && input
            .take_contextual("requires")
            .is_ok_and(|rest| rest.at_contextual("proposition"))
    {
        return Err(input.error_here(
            "`requires proposition Relation(...);` was removed; declare the relation as a parameter such as `<C, R: C -> C -> |proof|::Type>`",
        ));
    }
    Ok(((), input))
}

fn parse_trait_parents<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    mut input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<syntax_trees::types::TypeReferenceHandle>> {
    if !input.at_punctuation(PunctuationKind::Colon) {
        return Ok((HandleSpan::empty(), input));
    }

    input = input.take_punctuation(PunctuationKind::Colon, ":")?;
    parse_type_list(syntax_trees, input, TypeList::TraitParents)
}

fn parse_trait_machine_signature<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, StateSignature> {
    let (name, input) = parse_trait_machine_name(input)?;
    let (generic_parameters, input) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::RequirementSignature,
    )?;
    let ((parameters, native_callback_parameters), input) =
        parse_boundary_parameter_telescope(syntax_trees, input)?;
    let (return_type, input) = parse_optional_return_type(syntax_trees, input)?;
    let ((), input) =
        parse_machine_parameter_contracts(syntax_trees, generic_parameters.type_parameters, input)?;

    Ok((
        StateSignature {
            name,
            lifetime_parameters: generic_parameters.lifetime_parameters,
            type_parameters: generic_parameters.type_parameters,
            conformance_bounds: generic_parameters.conformance_bounds,
            parameters,
            native_callback_parameters,
            return_type,
            ..crate::parameters::callable::blank_state_signature()
        },
        input,
    ))
}

fn parse_boundary_parameter_telescope<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<
    'tokens,
    'source,
    (
        HandleSpan<syntax_trees::item::StateParameterHandle>,
        Vec<syntax_trees::item::NativeCallbackParameterNode>,
    ),
> {
    if !input.at_punctuation(PunctuationKind::LeftParen) {
        return Ok(((HandleSpan::empty(), Vec::new()), input));
    }

    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut parameters = arena::HandleSpan::empty();
    let mut native_callback_parameters = Vec::new();
    // Counts across both ordinary and `native callback` parameters so ABI
    // lowering knows each callback's exact foreign-signature slot index.
    let mut native_ordinal = 0u32;

    while !input.at_punctuation(PunctuationKind::RightParen) {
        if input.at_contextual("native") {
            let input_after_native = input.take_contextual("native")?;
            let input_after_callback = input_after_native.take_contextual("callback")?;
            let (name, input_after_name) = input_after_callback.take_identifier()?;
            let input_after_from = input_after_name.take_contextual("from")?;
            let (binder, rest) = input_after_from.take_identifier()?;
            let name_str = name.as_str(syntax_trees);
            if native_callback_parameters.iter().any(
                |prior: &syntax_trees::item::NativeCallbackParameterNode| {
                    prior.name.as_str(syntax_trees) == name_str
                },
            ) {
                return Err(rest.error_here(format!(
                    "native callback parameter `{name_str}` is declared more than once",
                )));
            }
            native_callback_parameters.push(syntax_trees::item::NativeCallbackParameterNode {
                name,
                binder,
                native_ordinal,
            });
            input = rest;
        } else {
            let (parameter, rest) = parse_parameter(syntax_trees, input)?;
            let handle = syntax_trees.items.append_state_parameter_handle(parameter);
            parameters.push_contiguous(handle);
            input = rest;
        }
        native_ordinal = native_ordinal
            .checked_add(1)
            .expect("native parameter telescope count overflow");

        if input.at_punctuation(PunctuationKind::Comma) {
            input = input.take_punctuation(PunctuationKind::Comma, ",")?;
            continue;
        }
        break;
    }

    let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
    Ok(((parameters, native_callback_parameters), input))
}

fn parse_trait_machine_name<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Identifier> {
    let (name, input) = input.take_identifier()?;
    if input.at_punctuation(PunctuationKind::ColonColon) {
        return Err(input.error_here(
            "trait requirements must use a bare name; pass needed data types as trait parameters instead of qualifying the name",
        ));
    }
    Ok((name, input))
}

fn parse_trait_requirement<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, syntax_trees::identifier::Identifier> {
    let input = input.take_contextual("requires")?;
    let (required_trait, input) = input.take_identifier()?;
    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    Ok((required_trait, input))
}
