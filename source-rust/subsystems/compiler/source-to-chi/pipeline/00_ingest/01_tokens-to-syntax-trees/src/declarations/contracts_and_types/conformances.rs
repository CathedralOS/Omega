// Parses named conformance blocks (`Name satisfies Trait<...> { ... }`)
// containing inline machine implementations and `Trait::member = Target;` rows.

use crate::contracts::conformance::parse_conformance_trait_application;
use crate::declarations::items::{ParsedDeclaration, parse_item};
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::parameters::requirements::validate_machine_parameter_contracts;
use crate::token_input::cursor::{Input, ParseResult, parse_path_handle_span};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::item::{ConformanceMember, Item, Machine, State};
use tokens::{KeywordKind, PunctuationKind};

pub(crate) fn parse_conformance<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    alias: syntax_trees::identifier::Identifier,
    rest: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, Item> {
    let (generic_parameters, rest) =
        parse_generic_parameters(syntax_trees, rest, GenericParameterSyntax::StaticBinders)?;
    if rest.at_punctuation(PunctuationKind::Colon) {
        return Err(rest.error_here(
            "`data` cannot satisfy traits directly; write `Name satisfies Trait<Data> { ... }` with the data type as a trait argument",
        ));
    }
    let rest = rest.take_contextual("satisfies")?;
    let ((trait_name, trait_lifetime_arguments, trait_arguments), rest) =
        parse_conformance_trait_application(syntax_trees, rest)?;
    let ((), rest) =
        parse_machine_parameter_contracts(syntax_trees, generic_parameters.type_parameters, rest)?;
    validate_machine_parameter_contracts(syntax_trees, generic_parameters.type_parameters, rest)?;
    if !rest.at_punctuation(PunctuationKind::LeftBrace) {
        return Err(rest.error_here(
            "a named implementation owns one complete closed map; add `{ ... }` binding every requirement after the selected trait application",
        ));
    }
    let (members, rest) = parse_conformance_members(syntax_trees, rest)?;
    Ok((
        Item::Conformance(syntax_trees::item::ConformanceItem {
            is_public: false,
            lifetime_parameters: generic_parameters.lifetime_parameters,
            type_parameters: generic_parameters.type_parameters,
            trait_name,
            trait_lifetime_arguments,
            trait_arguments,
            alias: Some(alias),
            members,
        }),
        rest,
    ))
}

fn parse_conformance_members<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, HandleSpan<ConformanceMember>> {
    let mut input = input.take_punctuation(PunctuationKind::LeftBrace, "{")?;
    let mut members = arena::HandleSpan::empty();

    while !input.at_punctuation(PunctuationKind::RightBrace) {
        let head = if input.at_keyword(KeywordKind::Public) {
            input.restarted_after_first()
        } else {
            input
        };
        let head = if head.at_contextual("boundary") || head.at_contextual("asm") {
            head.restarted_after_first()
        } else {
            head
        };
        if !head.at_keyword(KeywordKind::Machine) {
            // A selection row fills one slot with an existing machine. It
            // carries no visibility or boundary marker of its own: both
            // belong to the selected declaration.
            if !input.at_path_head() {
                return Err(input.error_here(
                    "a named implementation member is an inline `machine` or a selection \
                         row `Trait::member = Existing::machine;`",
                ));
            }
            let (declaring_trait, rest) = input.take_path_head()?;
            let rest = rest.take_punctuation(PunctuationKind::ColonColon, "::")?;
            let (requirement, rest) = rest.take_identifier()?;
            let rest = rest.take_punctuation(PunctuationKind::Equal, "=")?;
            let (target, rest) = parse_path_handle_span(rest, |member| {
                syntax_trees.items.append_identifier_path_member(member)
            })?;
            let rest = rest.take_punctuation(PunctuationKind::Semicolon, ";")?;
            let handle =
                syntax_trees
                    .items
                    .append_conformance_member(ConformanceMember::Selection {
                        declaring_trait,
                        requirement,
                        target,
                    });
            members.push_contiguous(handle);
            input = rest;
            continue;
        }
        let (declaration, rest) = parse_item(syntax_trees, input)?;
        let mut machine = match declaration {
            ParsedDeclaration::Item(Item::Machine(machine)) => machine,
            ParsedDeclaration::Mathematical(_) => {
                return Err(input.error_here(
                    "transparent machine equations (`machine ... = ...;`) must be declared at package/module scope and selected via `Trait::member = equation_name;`",
                ));
            }
            ParsedDeclaration::Item(_) | ParsedDeclaration::DataFamily(_) => {
                return Err(input.error_here("a named implementation member must be a machine"));
            }
        };
        if machine.service_reach_is_installation_bound {
            return Err(rest.error_here(
                "`reaches <= Bound` is legal only on a top-level bodyless `boundary machine` requirement",
            ));
        }
        if machine.spelling.is_some() {
            return Err(rest.error_here(
                "a conformance member supplies an implementation and cannot declare an \
                 operator token; the requirement owns the token binding",
            ));
        }
        if machine.attached_data.is_some() {
            return Err(input.error_here(
                "a conformance-block machine names only its requirement slot; declare its data parameters explicitly",
            ));
        }
        if syntax_trees
            .items
            .satisfies_clauses(machine.satisfies)
            .iter()
            .any(|edge| edge.requirement.is_none())
        {
            return Err(input
                .error_here("an inline member's satisfies clauses must name exact requirements"));
        }
        normalize_conformance_machine_entry(syntax_trees, &mut machine);
        let handle = syntax_trees
            .items
            .append_conformance_member(ConformanceMember::Machine(machine));
        members.push_contiguous(handle);
        input = rest;
    }

    let input = input.take_punctuation(PunctuationKind::RightBrace, "}")?;
    Ok((members, input))
}

// An inline conformance machine names its requirement slot directly, so we
// rename any compiler-generated `"entry"` state (or synthesize one when the
// machine is bodyless) to match `machine.name` before resolution binds slots.
fn normalize_conformance_machine_entry(syntax_trees: &mut SyntaxTrees, machine: &mut Machine) {
    if let Some(first) = syntax_trees
        .items
        .state_handles(machine.states)
        .first()
        .copied()
    {
        let state = syntax_trees.items.state(first);
        if state.name.as_str(syntax_trees) == "entry" && !state.name.is_source_backed() {
            syntax_trees.items.state_mut(first).name = machine.name.clone();
        }
        return;
    }

    let state = syntax_trees.items.insert_state(&State {
        assembly_target_requirement: Default::default(),
        assembly_verbatim: false,
        name: machine.name.clone(),
        parameters: HandleSpan::empty(),
        return_type: syntax_trees::types::TypeReferenceHandle::invalid(),
        contracts: HandleSpan::empty(),
        statements: HandleSpan::empty(),
    });
    let state = syntax_trees.items.append_state_handle(state);
    machine.states = HandleSpan::from_parts(state, 1);
}
