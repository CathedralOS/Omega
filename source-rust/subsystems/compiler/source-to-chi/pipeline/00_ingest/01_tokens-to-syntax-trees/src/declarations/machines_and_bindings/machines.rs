// Parses `machine` and `asm machine` declarations, splitting attached-data
// paths, binding operator spellings and clauses, and building the entry state.

use crate::declarations::items::ParsedDeclaration;
use crate::declarations::machine_bodies::parse_body;
use crate::declarations::mathematical_bindings::{
    TypeReferenceMode, parse_mathematical_type_with_mode, try_parse_dependent_arrow_binder,
};
use crate::declarations::operators::parse_operator_spelling;
use crate::expressions::parse::parse_expression_handle;
use crate::parameters::generics::GenericParameterSyntax;
use crate::parameters::generics::parse_generic_parameters;
use crate::parameters::relevance::parse_binding_relevance_brackets;
use crate::token_input::cursor::{Input, ParseResult};
use crate::types::references::{
    parse_binding_type_reference, parse_type_reference_handle_allowing_borrow,
};
use arena::HandleSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::{
    Item, Machine, MathematicalDefinition, MathematicalDefinitionBody, MathematicalParameterNode,
    MathematicalTypeHandle, MathematicalTypeNode, State, StateParameterHandle, StateParameterNode,
};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use tokens::{KeywordKind, PunctuationKind};

use crate::contracts::clauses::parse_machine_clauses;
use crate::contracts::conformance::parse_satisfies_traits;
use crate::parameters::requirements::parse_machine_parameter_contracts;
use crate::parameters::requirements::validate_machine_parameter_contracts;

#[derive(Clone, Copy)]
pub(crate) enum BodyLanguage {
    Omega,    // Ordinary Omega statement body, `= expression;`, or `;` for bodyless declarations.
    Assembly, // Checked inline-assembly body parsed by `crate::assembly::parse`.
}

struct ParsedMachineParameter {
    name: Identifier,
    is_const: bool,
    is_mutable: bool,
    relevance: language_core::BindingRelevance,
    ordinary_type: Option<TypeReferenceHandle>,
    math_type: Option<MathematicalTypeHandle>,
}

struct ParsedReturnType {
    ordinary_type: Option<TypeReferenceHandle>,
    math_type: Option<MathematicalTypeHandle>,
    is_mathematical_only: bool,
}

#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn parse_machine<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    language: BodyLanguage,
) -> ParseResult<'tokens, 'source, Machine> {
    let start = input;
    let (declaration, rest) = parse_machine_or_equation(syntax_trees, input, language, false)?;
    match declaration {
        ParsedDeclaration::Item(Item::Machine(machine)) => Ok((machine, rest)),
        ParsedDeclaration::Item(_)
        | ParsedDeclaration::DataFamily(_)
        | ParsedDeclaration::Mathematical(_) => {
            Err(start.error_here("expected a braced or bodyless machine declaration"))
        }
    }
}

pub(crate) fn parse_machine_or_equation<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
    language: BodyLanguage,
    boundary: bool,
) -> ParseResult<'tokens, 'source, ParsedDeclaration> {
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
    let ((has_parameter_list, parsed_parameters, has_math_only_param), input) =
        parse_optional_machine_parameters(syntax_trees, input)?;
    let (parsed_return, input) = parse_optional_machine_return_type(syntax_trees, input)?;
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
    input = next;

    let effective_ordinary_return = parsed_return.ordinary_type.unwrap_or(clauses.return_type);
    let has_return_type = effective_ordinary_return.is_valid() || parsed_return.math_type.is_some();
    let has_math_only_types = has_math_only_param || parsed_return.is_mathematical_only;

    // Transparent machine equation: `machine name<...>(...) -> Result [clauses] = expression;`
    if input.at_punctuation(PunctuationKind::Equal) {
        if boundary {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "a `boundary machine` declares an assumption or external requirement and cannot have an equation body `= expression;`; remove `boundary` for a transparent equation or end with `;`",
            ));
        }
        if matches!(language, BodyLanguage::Assembly) {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "an `asm machine` requires a `{ ... }` assembly body, not an equation `= expression;`",
            ));
        }
        if !has_parameter_list {
            return Err(input.error_here(
                "a transparent machine equation requires an explicit parameter list `(...)` (write `()` for zero parameters)",
            ));
        }
        if !has_return_type {
            return Err(input.error_here(
                "a transparent machine equation requires an explicit result type `-> Result`",
            ));
        }
        validate_mathematical_clauses(
            syntax_trees,
            input,
            &parsed_parameters,
            &clauses,
            "a transparent machine equation",
        )?;

        let body_start = input;
        let mut rest = input.take_punctuation(PunctuationKind::Equal, "=")?;
        let mut arrow_binders = HandleSpan::empty();
        while let Some((parameter, after_binder)) =
            try_parse_dependent_arrow_binder(syntax_trees, rest)
        {
            let handle = syntax_trees.items.insert_mathematical_parameter(parameter);
            let handle = syntax_trees
                .items
                .append_mathematical_parameter_handle(handle);
            arrow_binders.push_contiguous(handle);
            rest = after_binder;
        }
        let (term, rest) = parse_expression_handle(syntax_trees, rest)?;
        let rest = rest.take_punctuation(PunctuationKind::Semicolon, ";")?;
        let body = if arrow_binders.is_empty() {
            MathematicalDefinitionBody::Definition(term)
        } else {
            MathematicalDefinitionBody::DependentArrow {
                binders: arrow_binders,
                body: term,
            }
        };

        if let Some(uses) = rest.file_qualifiers() {
            let body_span = Some(body_start.source_span_until(rest).span);
            uses.close_declaration(
                declaration_start.source_span_until(rest).span,
                name.source_span().span,
                body_span,
            );
            if let Some(span) = body_span
                && !type_parameters.is_empty()
            {
                uses.record_build_binder(syntax_trees, span, type_parameters);
            }
        }

        let (parameters, executable_parameters) =
            materialize_equation_parameters(syntax_trees, parsed_parameters);
        let executable_statements = match body {
            MathematicalDefinitionBody::Definition(expression) if expression.is_valid() => {
                let statement = syntax_trees.statements.insert(
                    syntax_trees::statement::StatementNode::Expression(expression),
                );
                let handle = syntax_trees.items.append_statement_handle(statement);
                let mut span = HandleSpan::empty();
                span.push_contiguous(handle);
                span
            }
            MathematicalDefinitionBody::Definition(_)
            | MathematicalDefinitionBody::DependentArrow { .. }
            | MathematicalDefinitionBody::Assumption => HandleSpan::empty(),
        };
        let result = materialize_mathematical_return_type(
            syntax_trees,
            parsed_return.math_type,
            effective_ordinary_return,
        );
        return Ok((
            ParsedDeclaration::Mathematical(MathematicalDefinition {
                name,
                attached_data,
                spelling,
                is_public: false,
                lifetime_parameters,
                type_parameters,
                satisfies,
                parameters,
                result,
                ranking_subjects: clauses.ranking_subjects,
                ranking_view: clauses.ranking_view,
                ranking_view_arguments: clauses.ranking_view_arguments,
                contracts: clauses.contracts,
                declares_reaches_none: !clauses.service_reach_keyword_source_spans.is_empty(),
                executable_parameters,
                executable_statements,
                body,
            }),
            rest,
        ));
    }

    // Bodyless `boundary machine` with mathematical-only arrow/dependent types -> assumption.
    if input.at_punctuation(PunctuationKind::Semicolon) && has_math_only_types {
        if !boundary {
            return Err(input.error_here(
                "a transparent machine equation requires a body `= expression;`; use `boundary machine ...;` for an assumption",
            ));
        }
        if !has_parameter_list {
            return Err(input.error_here(
                "a mathematical `boundary machine` assumption requires an explicit parameter list `(...)` (write `()` for zero parameters)",
            ));
        }
        if !has_return_type {
            return Err(input.error_here(
                "a mathematical `boundary machine` assumption requires an explicit result type `-> Result`",
            ));
        }
        if !satisfies.is_empty() {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "a mathematical `boundary machine` assumption cannot declare `satisfies`",
            ));
        }
        if !lifetime_parameters.is_empty() {
            return Err(input.error_here_with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                "a mathematical `boundary machine` assumption cannot declare lifetime parameters",
            ));
        }
        validate_mathematical_clauses(
            syntax_trees,
            input,
            &parsed_parameters,
            &clauses,
            "a mathematical `boundary machine` assumption",
        )?;
        let rest = input.take_punctuation(PunctuationKind::Semicolon, ";")?;
        if let Some(uses) = rest.file_qualifiers() {
            uses.close_declaration(
                declaration_start.source_span_until(rest).span,
                name.source_span().span,
                None,
            );
        }
        let parameters = materialize_mathematical_parameters(syntax_trees, parsed_parameters);
        let result = materialize_mathematical_return_type(
            syntax_trees,
            parsed_return.math_type,
            effective_ordinary_return,
        );
        return Ok((
            ParsedDeclaration::Mathematical(MathematicalDefinition {
                name,
                attached_data,
                spelling,
                is_public: false,
                lifetime_parameters,
                type_parameters,
                satisfies,
                parameters,
                result,
                ranking_subjects: clauses.ranking_subjects,
                ranking_view: clauses.ranking_view,
                ranking_view_arguments: clauses.ranking_view_arguments,
                contracts: clauses.contracts,
                declares_reaches_none: !clauses.service_reach_keyword_source_spans.is_empty(),
                executable_parameters: HandleSpan::empty(),
                executable_statements: HandleSpan::empty(),
                body: MathematicalDefinitionBody::Assumption,
            }),
            rest,
        ));
    }

    if has_math_only_types {
        return Err(input.error_here(
            "mathematical arrow and dependent application types are only valid on transparent machine equations (`= expression;`) or `boundary machine` assumptions",
        ));
    }

    let machine_parameters = materialize_state_parameters(syntax_trees, parsed_parameters);
    let machine_return_type = effective_ordinary_return;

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
            && !type_parameters.is_empty()
        {
            uses.record_build_binder(syntax_trees, span, type_parameters);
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
        ParsedDeclaration::Item(Item::Machine(Machine {
            name,
            generic_data_template: Default::default(),
            default_body_trait: Default::default(),
            attached_data,
            spelling,
            is_public: false,
            boundary,
            bodyless,
            lifetime_parameters,
            type_parameters,
            satisfies,
            terminates_guarantee: clauses.terminates_guarantee,
            ranking_subjects: clauses.ranking_subjects,
            ranking_view: clauses.ranking_view,
            ranking_view_arguments: clauses.ranking_view_arguments,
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
        })),
        input,
    ))
}

fn validate_mathematical_clauses(
    syntax_trees: &SyntaxTrees,
    input: Input<'_, '_>,
    parameters: &[ParsedMachineParameter],
    clauses: &crate::contracts::clauses::MachineClauses,
    subject: &str,
) -> Result<(), crate::errors::parse_error::ParseError> {
    for parameter in parameters {
        if parameter.is_mutable {
            return Err(crate::errors::parse_error::ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                format!("{subject} cannot take mutable (`@mutable`) parameters"),
                parameter.name.source_span(),
            ));
        }
        if parameter.is_const {
            return Err(crate::errors::parse_error::ParseError::with_kind(
                diagnostics::ParseRefusalKind::InvalidClause,
                format!(
                    "{subject} cannot take `const` ordinary parameters; declare static parameters in `<...>`"
                ),
                parameter.name.source_span(),
            ));
        }
    }
    if clauses.service_reach_is_installation_bound {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `reaches <= ...`; reach is empty"),
        ));
    }
    if !clauses.service_reaches.is_empty() {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} has empty reach; omit `reaches` or write `reaches none`"),
        ));
    }
    if !clauses.invokes.is_empty() {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `invokes`"),
        ));
    }
    if !clauses.suspends_keyword_source_spans.is_empty() {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `suspends` or `suspends?`"),
            clauses.suspends_keyword_source_spans[0],
        ));
    }
    if !clauses.blocks_keyword_source_spans.is_empty() {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `blocks` or `blocks?`"),
            clauses.blocks_keyword_source_spans[0],
        ));
    }
    if !clauses.declares_no_crash_route {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `crashes` or `crashes?`"),
        ));
    }
    if !clauses.terminates_guarantee {
        return Err(input.error_here_with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} must terminate and cannot declare `terminates?`"),
        ));
    }
    if clauses.admitted_same_stack_bytes != 0 {
        let span = clauses
            .same_stack_clause_span
            .unwrap_or_else(|| input.current_source_span());
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `stack N bytes`"),
            span,
        ));
    }
    if let Some(span) =
        crate::contracts::effects::callback_delegation_span(syntax_trees, clauses.contracts)
    {
        return Err(crate::errors::parse_error::ParseError::with_kind(
            diagnostics::ParseRefusalKind::InvalidClause,
            format!("{subject} cannot declare `from <Callback>` operational delegation"),
            span,
        ));
    }
    Ok(())
}

fn parse_optional_machine_parameters<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (bool, Vec<ParsedMachineParameter>, bool)> {
    if !input.at_punctuation(PunctuationKind::LeftParen) {
        return Ok(((false, Vec::new(), false), input));
    }
    let mut input = input.take_punctuation(PunctuationKind::LeftParen, "(")?;
    let mut parameters = Vec::new();
    let mut has_math_only = false;
    if !input.at_punctuation(PunctuationKind::RightParen) {
        loop {
            let ((parameter, param_is_math_only), rest) =
                parse_machine_parameter(syntax_trees, input)?;
            has_math_only |= param_is_math_only;
            parameters.push(parameter);
            input = rest;
            let Some(next) = input.take_comma()? else {
                break;
            };
            input = next;
        }
    }
    let input = input.take_punctuation(PunctuationKind::RightParen, ")")?;
    Ok(((true, parameters, has_math_only), input))
}

fn parse_machine_parameter<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, (ParsedMachineParameter, bool)> {
    let (is_const, input) = if input.at_contextual("const") {
        (true, input.take_contextual("const")?)
    } else {
        (false, input)
    };
    let original = input;
    let (leading_mutable, input) = input.take_binding_mutability()?;

    let (receiver_access, input) = if input.at_punctuation(PunctuationKind::At) {
        let input = input.take_punctuation(PunctuationKind::At, "@")?;
        let (access, input) = input.take_reference_access();
        (Some(access), input)
    } else {
        (None, input)
    };

    if input.at_keyword(KeywordKind::SelfValue) {
        return Err(input.error_here(
            "`self` receivers are retired; declare an explicit named parameter and type",
        ));
    }
    if leading_mutable {
        return Err(original.error_here(
            "a parameter is an immutable input; declare a writable local with `mutable name: T`",
        ));
    }
    let (name, input) = input.take_identifier()?;
    let (relevance, input) = parse_binding_relevance_brackets(input, "parameter")?;
    let input = input.take_punctuation(PunctuationKind::Colon, ":")?;

    let starts_with_at = input.at_punctuation(PunctuationKind::At);
    let (ordinary_type, math_type, is_math_only, borrowed_mutable, rest) = if input
        .at_punctuation(PunctuationKind::LeftParen)
    {
        let (math_handle, rest) = parse_mathematical_type_with_mode(
            syntax_trees,
            input,
            TypeReferenceMode::BindingAnnotation,
        )?;
        let ordinary = match syntax_trees.items.mathematical_type(math_handle) {
            MathematicalTypeNode::Ordinary(type_ref) => Some(*type_ref),
            MathematicalTypeNode::Arrow { .. } | MathematicalTypeNode::Application { .. } => None,
        };
        let is_math_only = ordinary.is_none();
        (ordinary, Some(math_handle), is_math_only, false, rest)
    } else {
        let checkpoint = syntax_trees.append_checkpoint();
        let (type_reference, rest) = parse_binding_type_reference(syntax_trees, input)?;
        if rest.at_punctuation(PunctuationKind::Arrow)
            || rest.at_punctuation(PunctuationKind::LeftParen)
            || rest.at_punctuation(PunctuationKind::Dot)
            || rest.at_expression_arguments()
        {
            syntax_trees.rewind_appended(checkpoint);
            let (math_handle, rest) = parse_mathematical_type_with_mode(
                syntax_trees,
                input,
                TypeReferenceMode::BindingAnnotation,
            )?;
            (None, Some(math_handle), true, false, rest)
        } else {
            let borrowed_mutable = starts_with_at
                && matches!(
                    syntax_trees.type_references.type_reference(type_reference),
                    TypeReferenceNode::Reference {
                        access: language_core::ReferenceAccess::Mutable
                            | language_core::ReferenceAccess::WriteOnly,
                        ..
                    }
                );
            (Some(type_reference), None, false, borrowed_mutable, rest)
        }
    };

    Ok((
        (
            ParsedMachineParameter {
                name,
                is_const,
                is_mutable: receiver_access.is_some_and(|access| access.is_exclusive())
                    || borrowed_mutable,
                relevance,
                ordinary_type,
                math_type,
            },
            is_math_only,
        ),
        rest,
    ))
}

fn parse_optional_machine_return_type<'tokens, 'source>(
    syntax_trees: &mut SyntaxTrees,
    input: Input<'tokens, 'source>,
) -> ParseResult<'tokens, 'source, ParsedReturnType> {
    if !input.at_punctuation(PunctuationKind::Arrow) {
        return Ok((
            ParsedReturnType {
                ordinary_type: None,
                math_type: None,
                is_mathematical_only: false,
            },
            input,
        ));
    }
    let input = input.take_punctuation(PunctuationKind::Arrow, "->")?;
    if input.at_punctuation(PunctuationKind::LeftParen) {
        let (math_handle, rest) = parse_mathematical_type_with_mode(
            syntax_trees,
            input,
            TypeReferenceMode::AllowingBorrow,
        )?;
        let ordinary_type = match syntax_trees.items.mathematical_type(math_handle) {
            MathematicalTypeNode::Ordinary(type_ref) => Some(*type_ref),
            MathematicalTypeNode::Arrow { .. } | MathematicalTypeNode::Application { .. } => None,
        };
        let is_mathematical_only = ordinary_type.is_none();
        return Ok((
            ParsedReturnType {
                ordinary_type,
                math_type: Some(math_handle),
                is_mathematical_only,
            },
            rest,
        ));
    }
    let checkpoint = syntax_trees.append_checkpoint();
    let (type_reference, rest) = parse_type_reference_handle_allowing_borrow(syntax_trees, input)?;
    if rest.at_punctuation(PunctuationKind::Arrow)
        || rest.at_punctuation(PunctuationKind::LeftParen)
        || rest.at_punctuation(PunctuationKind::Dot)
        || rest.at_expression_arguments()
    {
        syntax_trees.rewind_appended(checkpoint);
        let (math_handle, rest) = parse_mathematical_type_with_mode(
            syntax_trees,
            input,
            TypeReferenceMode::AllowingBorrow,
        )?;
        return Ok((
            ParsedReturnType {
                ordinary_type: None,
                math_type: Some(math_handle),
                is_mathematical_only: true,
            },
            rest,
        ));
    }
    Ok((
        ParsedReturnType {
            ordinary_type: Some(type_reference),
            math_type: None,
            is_mathematical_only: false,
        },
        rest,
    ))
}

fn materialize_mathematical_parameters(
    syntax_trees: &mut SyntaxTrees,
    parameters: Vec<ParsedMachineParameter>,
) -> HandleSpan<syntax_trees::item::MathematicalParameterHandle> {
    let mut handles = HandleSpan::empty();
    for parameter in parameters {
        let ty = parameter.math_type.unwrap_or_else(|| {
            let ordinary = parameter
                .ordinary_type
                .unwrap_or_else(TypeReferenceHandle::invalid);
            syntax_trees
                .items
                .insert_mathematical_type(MathematicalTypeNode::Ordinary(ordinary))
        });
        let node = syntax_trees
            .items
            .insert_mathematical_parameter(MathematicalParameterNode {
                name: parameter.name,
                relevance: parameter.relevance,
                ty,
            });
        let handle = syntax_trees
            .items
            .append_mathematical_parameter_handle(node);
        handles.push_contiguous(handle);
    }
    handles
}

fn materialize_equation_parameters(
    syntax_trees: &mut SyntaxTrees,
    parameters: Vec<ParsedMachineParameter>,
) -> (
    HandleSpan<syntax_trees::item::MathematicalParameterHandle>,
    HandleSpan<StateParameterHandle>,
) {
    let mut math_handles = HandleSpan::empty();
    let mut state_handles = HandleSpan::empty();
    for parameter in parameters {
        let ty = parameter.math_type.unwrap_or_else(|| {
            let ordinary = parameter
                .ordinary_type
                .unwrap_or_else(TypeReferenceHandle::invalid);
            syntax_trees
                .items
                .insert_mathematical_type(MathematicalTypeNode::Ordinary(ordinary))
        });
        let math_node =
            syntax_trees
                .items
                .insert_mathematical_parameter(MathematicalParameterNode {
                    name: parameter.name.clone(),
                    relevance: parameter.relevance,
                    ty,
                });
        let math_handle = syntax_trees
            .items
            .append_mathematical_parameter_handle(math_node);
        math_handles.push_contiguous(math_handle);

        let state_node = syntax_trees
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: parameter.name,
                type_reference: parameter
                    .ordinary_type
                    .unwrap_or_else(TypeReferenceHandle::invalid),
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
                relevance: parameter.relevance,
            });
        let state_handle = syntax_trees.items.append_state_parameter_handle(state_node);
        state_handles.push_contiguous(state_handle);
    }
    (math_handles, state_handles)
}

fn materialize_mathematical_return_type(
    syntax_trees: &mut SyntaxTrees,
    math_type: Option<MathematicalTypeHandle>,
    ordinary_type: TypeReferenceHandle,
) -> MathematicalTypeHandle {
    math_type.unwrap_or_else(|| {
        syntax_trees
            .items
            .insert_mathematical_type(MathematicalTypeNode::Ordinary(ordinary_type))
    })
}

fn materialize_state_parameters(
    syntax_trees: &mut SyntaxTrees,
    parameters: Vec<ParsedMachineParameter>,
) -> HandleSpan<StateParameterHandle> {
    let mut handles = HandleSpan::empty();
    for parameter in parameters {
        let node = syntax_trees
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: parameter.name,
                type_reference: parameter
                    .ordinary_type
                    .unwrap_or_else(TypeReferenceHandle::invalid),
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
                relevance: parameter.relevance,
            });
        let handle = syntax_trees.items.append_state_parameter_handle(node);
        handles.push_contiguous(handle);
    }
    handles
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
