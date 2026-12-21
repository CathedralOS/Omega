// Parses `domain` declarations, refinement chains (`Carrier::Parent::Child`),
// domain aliases, `requires` predicates, `dropped by` cleanup selections, and
// `access` issuance policies.

use crate::contracts::facts::parse_required_logical_proof_facts_until;
use crate::expressions::postfix::try_parse_static_symbol_application;
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use crate::types::references::parse_domain_argument_handles;
use crate::types::references::parse_named_type_reference;
use arena::HandleSpan;
use language_core::DomainPredicatePresence;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::TypeParameterKind;
use syntax_trees::item::{DomainAliasDefinition, DomainDefinition, ProofFact, ProofMembershipFact};
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::types::TypeReferenceNode;
use tokens::PunctuationKind;

pub(crate) fn parse_domain_definition<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, DomainDefinition> {
    let (generic_parameters, input) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::DomainDeclaration,
    )?;
    if !generic_parameters.lifetime_parameters.is_empty() {
        return Err(input.error_here(
            "domain families take a base type and const parameters, not lifetime parameters",
        ));
    }
    let file_carrier = input.at_punctuation(PunctuationKind::Pipe);
    let (target_type, target_identifier, input) =
        if input.at_punctuation(PunctuationKind::LeftBracket) {
            let (handle, input) =
                crate::types::references::parse_type_reference_handle(syntax_trees, input)?;
            (handle, None, input)
        } else {
            let (target_name, member, input) = if file_carrier {
                input.take_file_qualified_head()?
            } else {
                let (name, input) = input.take_identifier()?;
                (name.clone(), name, input)
            };
            let (handle, input) = parse_named_type_reference(
                syntax_trees,
                target_name,
                input,
                crate::types::references::TypePosition::WithoutDomainSuffix,
            )?;
            (handle, Some(member), input)
        };
    let input = input.take_punctuation(PunctuationKind::ColonColon, "::")?;
    let (mut member, input) = input.take_identifier()?;
    let (mut index_arguments, mut input) = parse_domain_argument_handles(syntax_trees, input)?;
    // Domain arguments use the type and expression pages. Previous members
    // can go straight into the declaration's contiguous parent path.
    let mut parent_path = HandleSpan::empty();
    let mut parent_arguments = HandleSpan::empty();
    while input.at_punctuation(PunctuationKind::ColonColon) {
        let rest = input.take_punctuation(PunctuationKind::ColonColon, "::")?;
        let (child, rest) = rest.take_identifier()?;
        let (arguments, rest) = parse_domain_argument_handles(syntax_trees, rest)?;
        if parent_path.is_empty()
            && let Some(carrier) = &target_identifier
        {
            parent_path.push_contiguous(
                syntax_trees
                    .items
                    .append_identifier_path_member(carrier.clone()),
            );
        }
        parent_path.push_contiguous(syntax_trees.items.append_identifier_path_member(member));
        parent_arguments = index_arguments;
        member = child;
        index_arguments = arguments;
        input = rest;
    }
    if input.at_punctuation(PunctuationKind::LeftParen) {
        return Err(input.error_here(
            "explicit domain subject binders are retired; use `self` in the domain's `requires` predicates",
        ));
    }
    let (classification, input) = parse_domain_classification(input)?;
    if input.at_contextual("dropped") {
        return Err(input.error_here(RETIRED_DROPPED_BY));
    }
    let parent_members = syntax_trees.items.identifier_path_members(parent_path);
    let parameters = syntax_trees
        .items
        .type_parameters(generic_parameters.type_parameters);
    let fixed_name = file_carrier
        || target_identifier.as_ref().is_some_and(|carrier| {
            let carrier_name = carrier.as_str(syntax_trees);
            !parameters.iter().any(|parameter| {
                matches!(parameter.kind, TypeParameterKind::Type)
                    && parameter.name.as_str(syntax_trees) == carrier_name
            })
        });
    // The declaring file exposes Carrier::Domain for a fixed carrier. A
    // carrier supplied by a type parameter is determined at the use.
    let include_target = parameters.is_empty() || fixed_name;
    let qualified_member =
        (include_target || !parent_path.is_empty()).then(|| Box::new(member.clone()));
    let name = if !include_target && parent_path.is_empty() {
        member
    } else {
        // A type parameter still belongs to the parent membership, even
        // when the exposed name starts at the first domain segment.
        let ancestors = if target_identifier.is_some() && !parent_members.is_empty() {
            &parent_members[1..]
        } else {
            parent_members
        };
        let suffix_length = member.as_str(syntax_trees).len()
            + ancestors
                .iter()
                .map(|segment| 2 + segment.as_str(syntax_trees).len())
                .sum::<usize>();
        let mut qualified_name = if include_target {
            let mut label = match target_identifier.as_ref() {
                Some(carrier) => {
                    let name = carrier.as_str(syntax_trees);
                    let mut label = String::with_capacity(name.len() + 2 + suffix_length);
                    label.push_str(name);
                    label
                }
                None => {
                    type_reference_target_label(syntax_trees, target_type, 0, 2 + suffix_length)
                }
            };
            label.push_str("::");
            label
        } else {
            String::with_capacity(suffix_length)
        };
        for segment in ancestors {
            qualified_name.push_str(segment.as_str(syntax_trees));
            qualified_name.push_str("::");
        }
        qualified_name.push_str(member.as_str(syntax_trees));
        Identifier::new(qualified_name, member.source_span())
    };
    let refinement_parent = if let Some(parent) = parent_members.last() {
        let parent_span = parent.source_span();
        let subject_path = HandleSpan::from_parts(
            syntax_trees
                .expressions
                .append_identifier_path_member(Identifier::generated("self")),
            1,
        );
        Some((
            ProofMembershipFact {
                value: syntax_trees.expressions.insert(ExpressionNode::Name {
                    members: subject_path,
                    application: None,
                }),
                domain: parent_path,
                domain_arguments: parent_arguments,
            },
            parent_span,
        ))
    } else {
        None
    };
    let (alias, access_policy, predicate_presence, facts, input) = if input
        .at_punctuation(PunctuationKind::Equal)
    {
        if refinement_parent.is_some() {
            return Err(input.error_here(
                "a domain refinement chain cannot be an alias; write the parent membership in the alias explicitly",
            ));
        }
        let (alias, input) = parse_domain_alias(syntax_trees, input)?;
        (
            Some(Box::new(alias)),
            None,
            DomainPredicatePresence::Absent,
            HandleSpan::empty(),
            input,
        )
    } else {
        let parent_fact = refinement_parent.map(|(membership, parent_span)| {
            let handle = syntax_trees
                .items
                .append_proof_fact(ProofFact::Membership(membership));
            syntax_trees
                .items
                .set_proof_fact_source_span(handle, parent_span);
            handle
        });
        let ((predicate_presence, authored_facts), input) =
            parse_domain_requires(syntax_trees, input)?;
        let (predicate_presence, facts) = match parent_fact {
            Some(handle) => (
                DomainPredicatePresence::Present,
                HandleSpan::from_parts(handle, 1 + authored_facts.count()),
            ),
            None => (predicate_presence, authored_facts),
        };
        let (access_policy, input) =
            parse_domain_access_policy(syntax_trees, input, predicate_presence.is_present())?;
        (None, access_policy, predicate_presence, facts, input)
    };

    Ok((
        DomainDefinition {
            name,
            qualified_member,
            type_parameters: generic_parameters.type_parameters,
            target_type,
            index_arguments,
            is_public: false,
            alias,
            access_policy,
            classification,
            predicate_presence,
            facts,
        },
        input,
    ))
}

fn parse_domain_classification<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Option<language_core::DomainClassification>> {
    if !input.at_contextual("satisfies") {
        return Ok((None, input));
    }
    let input = input.take_contextual("satisfies")?;
    let (name, input) = input.take_identifier()?;
    let classification = match name.as_str(&input) {
        "ProgressProfile" => language_core::DomainClassification::ProgressProfile,
        other => {
            return Err(input.error_here(format!(
                "unknown compiler-owned domain classification `{other}`; expected `ProgressProfile`"
            )));
        }
    };
    if input.at_contextual("satisfies") {
        return Err(
            input.error_here("a domain may select at most one compiler-owned classification")
        );
    }
    Ok((Some(classification), input))
}

fn parse_domain_requires<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (DomainPredicatePresence, HandleSpan<ProofFact>)> {
    if !input.at_contextual("requires") {
        return Ok((
            (DomainPredicatePresence::Absent, HandleSpan::empty()),
            input,
        ));
    }

    let input = input.take_contextual("requires")?;
    let (facts, input) =
        parse_required_logical_proof_facts_until(syntax_trees, input, domain_requires_terminator)?;
    Ok(((DomainPredicatePresence::Present, facts), input))
}

fn domain_requires_terminator(input: Input<'_, '_>, after_separator: bool) -> bool {
    if input.is_empty() || input.at_punctuation(PunctuationKind::LeftBrace) {
        return true;
    }
    let word = input.current_word_spelling();
    if matches!(word, Some("established" | "access" | "satisfies")) {
        return true;
    }
    // A comma continues the facts. At a semicolon the fact parser already
    // checked the complete following declaration before advancing past it.
    !after_separator && starts_domain_successor(input, word)
}

// Machine introductions start with public, boundary or machine, all of
// which already end the predicate without scanning further modifiers.
fn starts_domain_successor(input: Input<'_, '_>, word: Option<&str>) -> bool {
    matches!(
        word,
        Some(
            "public"
                | "data"
                | "machine"
                | "use"
                | "domain"
                | "operator"
                | "boundary"
                | "trait"
                | "const"
                | "export"
                | "module"
                | "package"
        )
    ) || crate::declarations::items::named_implementation_prefix(input)
}

fn parse_domain_alias<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, DomainAliasDefinition> {
    let mut input = input.take_punctuation(PunctuationKind::Equal, "=")?;
    let mut constituents = Vec::new();

    loop {
        let (domain, rest) = parse_path_handle_span(input, |member| {
            syntax_trees.items.append_identifier_path_member(member)
        })?;
        constituents.push(domain);
        if !rest.at_punctuation(PunctuationKind::Ampersand) {
            input = rest;
            break;
        }
        input = rest.take_punctuation(PunctuationKind::Ampersand, "&")?;
    }

    let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
    Ok((DomainAliasDefinition { constituents }, input))
}

// Size the entire spelling on the way down. Only the exposed name
// normalizes fixed lengths to N. The original type keeps every bound.
fn type_reference_target_label(
    syntax_trees: &SyntaxTrees,
    handle: TypeReferenceHandle,
    depth: usize,
    suffix_length: usize,
) -> String {
    let node = syntax_trees.type_references.type_reference(handle);
    let (element_type, closing) = match node {
        TypeReferenceNode::Slice { element_type } => (*element_type, "]"),
        TypeReferenceNode::FixedArray { element_type, .. } => (*element_type, "; N]"),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => {
            let element = match node {
                TypeReferenceNode::Named(name) => name.as_str(syntax_trees),
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => "?",
            };
            let mut label = String::with_capacity(depth + element.len() + suffix_length);
            label.extend(std::iter::repeat_n('[', depth));
            label.push_str(element);
            return label;
        }
    };
    let mut label = type_reference_target_label(
        syntax_trees,
        element_type,
        depth + 1,
        suffix_length + closing.len(),
    );
    label.push_str(closing);
    label
}

// Who may introduce the domain: the clause after the predicates. `access
// Policy` selects the named policy whose plan states the issuance
// (`domains.md`, "Domain-owned read and write authority"). The `established by`
// clause is retired (`access.md`).
const RETIRED_ESTABLISHED_BY: &str = "the `established by` domain clause is retired; \
        use `access |layout|::IssuedBy<|reflect|::callable(...)>;` or \
        `access |layout|::IssuedByAny<N, [...]>;`";

fn parse_domain_access_policy<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    requires_consumed: bool,
) -> ParseResult<'tokens, 'source, Option<Box<syntax_trees::expression::StaticMachineArgument>>> {
    match input.first_punctuation() {
        Some(PunctuationKind::Semicolon) => {
            let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            return Ok((None, input));
        }
        Some(PunctuationKind::LeftBrace) => {
            let body = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
            if body.at_punctuation(PunctuationKind::RightBrace) {
                return Err(input
                    .error_here("empty domain bodies are retired; end the declaration with `;`"));
            }
            if at_legacy_authored_route(body) {
                return Err(input.error_here(
                    "domain route bodies are retired; use \
                     `access |layout|::IssuedBy<|reflect|::callable(...)>;` or \
                     `access |layout|::IssuedByAny<N, [...]>;`",
                ));
            }
            if matches!(body.current_word_spelling(), Some("operator" | "boundary")) {
                return Err(body.error_here(
                    "domain operators must be top-level declarations; write `machine <token> Type::Domain::operation ...` outside the domain",
                ));
            }
            return Err(body.error_here(
                "write domain predicates in `requires`; for issuer restrictions use `access |layout|::IssuedBy<|reflect|::callable(...)>;` or `access |layout|::IssuedByAny<N, [...]>;`",
            ));
        }
        _ => {}
    }

    match input.current_word_spelling() {
        Some("access") => {
            let input = input.after_raw_prefix(1);
            let (policy, input) = parse_static_selection(
                syntax_trees,
                input,
                "access requires a complete policy application",
            )?;
            if input.at_contextual("established") {
                return Err(input.error_here(RETIRED_ESTABLISHED_BY));
            }
            let input = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
            Ok((Some(Box::new(policy)), input))
        }
        Some("satisfies") => {
            Err(input.error_here(
                "a domain classification must appear immediately after the domain head, before `requires`",
            ))
        }
        Some("established") => {
            Err(input.error_here(RETIRED_ESTABLISHED_BY))
        }
        word if requires_consumed && (input.is_empty() || starts_domain_successor(input, word)) => {
            Ok((None, input))
        }
        _ => Err(input.error_here("expected `;` to end the domain declaration or an `access` clause")),
    }
}

fn at_legacy_authored_route(mut input: Input<'_, '_>) -> bool {
    if !input.at_identifier() {
        return false;
    }
    let Ok((_, rest)) = input.take_identifier() else {
        return false;
    };
    input = rest;
    let mut members = 1usize;
    while input.at_path_member() {
        let Ok(rest) = input.take_path_separator() else {
            return false;
        };
        let Ok((_, rest)) = rest.take_identifier() else {
            return false;
        };
        input = rest;
        members += 1;
    }
    members >= 2 && input.at_punctuation(PunctuationKind::Semicolon)
}

fn parse_authored_route<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Box<[Identifier]>> {
    let (head, mut input) = input.take_path_head()?;
    if !input.at_path_member() {
        return Ok((Box::from([head]), input));
    }
    let mut route = vec![head];
    while input.at_path_member() {
        let member_start = input.take_path_separator()?;
        let (member, after_member) = member_start.take_identifier()?;
        route.push(member);
        input = after_member;
    }
    Ok((route.into_boxed_slice(), input))
}

pub(crate) const RETIRED_DROPPED_BY: &str = "`dropped by` is retired; use `access |layout|::DroppedBy<|reflect|::callable(...)>` \
     or an `AccessPolicy` with `allow_consumers` and `auto_cleanup`";

pub(crate) fn parse_data_access_policy<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Option<Box<syntax_trees::expression::StaticMachineArgument>>> {
    if input.at_contextual("dropped") {
        return Err(input.error_here(RETIRED_DROPPED_BY));
    }
    if !input.at_contextual("access") {
        return Ok((None, input));
    }
    let input = input.take_contextual("access")?;
    let (policy, input) = parse_static_selection(
        syntax_trees,
        input,
        "access requires a complete policy application",
    )?;
    if input.at_contextual("dropped") {
        return Err(input.error_here(RETIRED_DROPPED_BY));
    }
    Ok((Some(Box::new(policy)), input))
}

/// One declaration an `access` clause selects, with the static arguments it
/// is applied at.
fn parse_static_selection<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    incomplete_application: &'static str,
) -> ParseResult<'tokens, 'source, syntax_trees::expression::StaticMachineArgument> {
    let (path, input) = parse_authored_route(input)?;
    let (application, input) = match try_parse_static_symbol_application(syntax_trees, input)? {
        Some((application, input)) => (Some(application), input),
        None if input.at_punctuation(PunctuationKind::Less) => {
            return Err(input.error_here(incomplete_application));
        }
        None => (None, input),
    };
    Ok((
        syntax_trees::expression::StaticMachineArgument {
            type_reference: Default::default(),
            path,
            application,
            const_literal: None,
            evidence_projection: None,
        },
        input,
    ))
}
