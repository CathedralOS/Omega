// Parses `machine` and `asm machine` declarations, splitting attached-data
// paths, binding operator spellings and clauses, and building the entry state.

use crate::declarations::machine_bodies::parse_body;
use crate::declarations::operators::parse_operator_spelling;
use crate::parameters::callable::{parse_optional_parameters, parse_optional_return_type};
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::token_input::cursor::{Input, ParseResult};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{Machine, State};
use tokens::PunctuationKind;

use crate::contracts::clauses::parse_machine_clauses;
use crate::contracts::conformance::parse_satisfies_traits;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::parameters::requirements::validate_machine_parameter_contracts;

#[derive(Clone, Copy)]
pub(crate) enum BodyLanguage {
    Omega,    // Ordinary Omega statement body (or `;` for bodyless requirements).
    Assembly, // Checked inline-assembly body parsed by `crate::assembly::parse`.
}

pub(crate) fn parse_machine<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    language: BodyLanguage,
) -> ParseResult<'tokens, 'source, Machine> {
    let declaration_start = input;
    // Do not mistake a `|alias|::Name` file-qualified path for the `|` operator.
    let (spelling, input) = if !input.at_name_like()
        && !(input.at_punctuation(PunctuationKind::Pipe)
            && input.punctuation_at_contiguous(2) == Some(PunctuationKind::Pipe))
        && input
            .first_punctuation()
            .is_some_and(|punctuation| punctuation != PunctuationKind::Semicolon)
    {
        let (spelling, input) = parse_operator_spelling(input)?;
        (Some(spelling), input)
    } else {
        (None, input)
    };
    let (
        MachinePath {
            name,
            attached_data,
            entry_name,
        },
        input,
    ) = parse_machine_path(input)?;
    let (generic_parameters, input) = parse_generic_parameters(
        syntax_trees,
        input,
        GenericParameterSyntax::MachineDeclaration,
    )?;
    let type_parameters = generic_parameters.type_parameters;
    let lifetime_parameters = generic_parameters.lifetime_parameters;
    let (machine_parameters, input) = parse_optional_parameters(syntax_trees, input)?;
    let (machine_return_type, input) = parse_optional_return_type(syntax_trees, input)?;
    let ((), mut input) = parse_machine_parameter_contracts(syntax_trees, type_parameters, input)?;
    let (satisfies, next) = parse_satisfies_traits(syntax_trees, input)?;
    if spelling.is_some() && !satisfies.is_empty() {
        return Err(next.error_here(
            "a machine with a `satisfies` clause is a realization and cannot declare an \
             operator token; the satisfied requirement owns the token binding",
        ));
    }
    if next.at_contextual("via") {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::RetiredSyntax,
            "`via` native bindings are retired; bind native realizations with `Build::bind_native` in `build.omg`",
            next.current_source_span(),
        ));
    }
    let (clauses, next) = parse_machine_clauses(
        syntax_trees,
        next,
        type_parameters,
        matches!(language, BodyLanguage::Assembly),
        !satisfies.is_empty(),
    )?;
    validate_machine_parameter_contracts(syntax_trees, type_parameters, next)?;
    let conformance_bounds = generic_parameters.conformance_bounds;
    input = next;
    let machine_return_type = if machine_return_type.is_valid() {
        machine_return_type
    } else {
        clauses.return_type
    };

    let body_start = input;
    let (body, input) = match language {
        BodyLanguage::Omega => parse_body(syntax_trees, input, machine_return_type.is_valid())?,
        BodyLanguage::Assembly => {
            let (body, rest) = crate::assembly::parse::parse_machine_body(
                syntax_trees,
                input,
                clauses.assembly_verbatim,
            )?;
            (Some(body), rest)
        }
    };
    if let Some(uses) = input.file_qualifiers() {
        let body_span = body
            .as_ref()
            .map(|_| body_start.source_span_until(input).span);
        uses.close_declaration(
            declaration_start.source_span_until(input).span,
            name.source_span().span,
            body_span,
        );
        if let Some(span) = body_span
            && (!type_parameters.is_empty() || !conformance_bounds.is_empty())
        {
            uses.record_build_binder(syntax_trees, span, type_parameters, &conformance_bounds);
        }
    }
    let bodyless = body.is_none();
    let body = body.unwrap_or_default();
    let assembly_verbatim = body.assembly_verbatim || clauses.assembly_verbatim;
    let entry = State {
        name: entry_name.unwrap_or_else(|| Identifier::generated("entry")),
        parameters: machine_parameters,
        return_type: machine_return_type,
        contracts: HandleSpan::empty(),
        assembly_target_requirement: body.assembly_target_requirement,
        assembly_verbatim,
        statements: body.statements,
    };
    let state = syntax_trees.items.insert_state(&entry);
    let state = syntax_trees.items.append_state_handle(state);
    if clauses.admitted_same_stack_bytes != 0 && !bodyless {
        let span = clauses
            .same_stack_clause_span
            .expect("a positive stack demand records its clause span");
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            "`stack N bytes` admits demand only on a bodyless boundary requirement",
            span,
        ));
    }
    if !bodyless
        && let Some(span) =
            crate::contracts::effects::callback_delegation_span(syntax_trees, clauses.contracts)
    {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            "`from <Callback>` operational delegation is permitted only on a bodyless `boundary machine` or `boundary trait` requirement",
            span,
        ));
    }
    Ok((
        Machine {
            name,
            generic_data_template: Default::default(),
            default_body_trait: Default::default(),
            attached_data,
            spelling,
            is_public: false,
            boundary: false,
            bodyless,
            lifetime_parameters,
            type_parameters,
            satisfies,
            conformance_bounds,
            terminates_guarantee: clauses.terminates_guarantee,
            ranking_subjects: clauses.ranking_subjects,
            ranking_view: clauses.ranking_view,
            ranking_view_arguments: clauses.ranking_view_arguments,
            ranking_range: clauses.ranking_range,
            service_reach_keyword_source_spans: clauses.service_reach_keyword_source_spans,
            service_reach_is_installation_bound: clauses.service_reach_is_installation_bound,
            service_reaches: clauses.service_reaches,
            invokes: clauses.invokes,
            suspends_keyword_source_spans: clauses.suspends_keyword_source_spans,
            blocks_keyword_source_spans: clauses.blocks_keyword_source_spans,
            suspends: clauses.suspends,
            blocks: clauses.blocks,
            suspend_modality: clauses.suspend_modality,
            block_modality: clauses.block_modality,
            admitted_same_stack_bytes: clauses.admitted_same_stack_bytes,
            assembly_verbatim,
            declares_no_crash_route: clauses.declares_no_crash_route,
            contracts: clauses.contracts,
            states: HandleSpan::from_parts(state, 1),
            nested_machines: body.nested_machines,
        },
        input,
    ))
}

struct MachinePath {
    name: Identifier, // Full declaration name (`Owner::entry` when attached, or bare `name`).
    attached_data: Option<Identifier>, // Everything before the final `::` for attached methods; `None` for free machines.
    entry_name: Option<Identifier>, // Final segment used as the entry state's name; defaults to generated `"entry"`.
}

fn parse_machine_path<'tokens, 'source>(
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, MachinePath> {
    let (qualifier, declaration) = input.take_optional_file_qualifier()?;
    let (first, after_first) = declaration.take_identifier()?;
    let mut owner_length = first.source_span().span.len();
    let mut rest = after_first;
    // The last separator splits the owner from the entry. Wait for a
    // complete path before recording the qualifier or spelling the owner.
    let entry = if rest.at_path_member() {
        loop {
            let (member, after_member) = rest.take_path_separator()?.take_identifier()?;
            if !after_member.at_path_member() {
                break Some((member, after_member));
            }
            owner_length += "::".len() + member.source_span().span.len();
            rest = after_member;
        }
    } else {
        None
    };

    let owner = match qualifier {
        Some(alias) => input.file_qualified_name_until(rest, alias, owner_length),
        None if rest.token_position() == after_first.token_position() => first,
        None => input.path_name_until(rest, owner_length),
    };
    let Some((entry_name, after_entry)) = entry else {
        return Ok((
            MachinePath {
                name: owner,
                attached_data: None,
                entry_name: None,
            },
            rest,
        ));
    };
    let members = [owner, entry_name];
    let name = Identifier::from_path(&input, &members);
    let [attached_data, entry_name] = members;

    Ok((
        MachinePath {
            name,
            attached_data: Some(attached_data),
            entry_name: Some(entry_name),
        },
        after_entry,
    ))
}
