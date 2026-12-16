use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::expression::{
    ExpressionHandle, ExpressionNode, ExpressionTable, MatchPattern,
};
use crate::source_resolved::types::DomainConstraint;
use crate::source_symbols::SymbolTable;
use arena::{HandleSpan, RetainedArena as Arena};
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expressions::{NameRole, assign_struct_literal_symbols};
use crate::names::lookup::child_symbol_by_kinds;
use crate::names::paths::{
    resolve_state_scoped_table_path, resolve_state_scoped_table_path_member_symbols,
};
use crate::names::targets::{
    assign_static_argument_symbols, normalize_expression_module_call,
    resolve_free_call_target_symbol,
};

fn assign_expression_span_symbols(
    expressions: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<DomainConstraint>,
    symbols: &SymbolTable,
    owner_symbol: SymbolHandle,
    local_type_parameters: &[TypeParameter],
    span: HandleSpan<ExpressionHandle>,
) {
    for index in 0..span.len() {
        let child = expressions.expression_handles(span)[index];
        assign_expression_symbols(
            expressions,
            child_type_references,
            type_constraints,
            symbols,
            owner_symbol,
            local_type_parameters,
            child,
        );
    }
}

/*
    Resolve the authored names inside one proof-surface expression.
    `owner_symbol` is the declaration whose binder/parameter children are in
    scope; callable declarations use the shared source target resolver.
    Exact lexical binders precede authored declarations, which precede the
    outermost compiler builtins. Ambiguous declarations stay unresolved.
    Resolves mathematical `let` and `boundary let` terms.
*/
pub(in crate::names) fn assign_expression_symbols(
    expressions: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<DomainConstraint>,
    symbols: &SymbolTable,
    owner_symbol: SymbolHandle,
    local_type_parameters: &[TypeParameter],
    expression: ExpressionHandle,
) {
    assign_expression_symbols_in_role(
        expressions,
        child_type_references,
        type_constraints,
        symbols,
        owner_symbol,
        local_type_parameters,
        (expression, NameRole::Value),
    );
}

/*
    A foundation declaration applied in a formula, `|proof|::Box::<S>`, is
    named through the import alias like any type, so an applied member or
    argument the binder rules left unresolved is read as the fixed core
    declaration its spelling selects, when it selects one.
*/
fn fixed_core_static_symbols(
    symbols: &SymbolTable,
    argument: &mut crate::source_resolved::expression::StaticMachineArgument,
) {
    if !argument.symbol.is_valid()
        && !argument.type_reference.is_valid()
        && let [name] = argument.path.as_ref()
        && let Some(symbol) = symbols
            .lookup_source_type(name.as_str(), name.source_span())
            .unique()
        && symbols.fixed_core_declaration_for_symbol(symbol).is_some()
    {
        argument.symbol = symbol;
    }
    if let Some(application) = &mut argument.application {
        for nested in &mut application.arguments {
            fixed_core_static_symbols(symbols, nested);
        }
    }
}

/// A foundation type in a contract owns the expressions in its static
/// arguments. Resolve the imported constructor first, so unrelated static
/// applications retain their ordinary declaration binding.
pub(in crate::names) fn foundation_arguments(
    symbols: &SymbolTable,
    owner: SymbolHandle,
    parameters: &[TypeParameter],
    types: &Arena<crate::source_resolved::types::TypeReference>,
    expressions: &mut ExpressionTable,
    expression: ExpressionHandle,
) -> Option<Vec<ExpressionHandle>> {
    let ExpressionNode::Name(path) = expressions.expression(expression) else {
        return None;
    };
    let application = path.static_application;
    let mut member = expressions.static_member(application)?.clone();
    let written = formula_arguments(symbols, owner, parameters, types, &mut member);
    let symbol = member.symbol;
    if !matches!(
        symbols.fixed_core_declaration_for_symbol(symbol),
        Some(symbols::FixedCoreDeclaration::Box | symbols::FixedCoreDeclaration::Squash)
    ) {
        return None;
    }
    *expressions.static_member_mut(application)? = member;
    if let ExpressionNode::Name(path) = expressions.expression_mut(expression) {
        path.head_symbol = symbol;
        path.symbol = symbol;
    }
    Some(written)
}

/// Resolve the selected type and return the expressions in its static
/// arguments. The caller binds each expression in its own contract scope.
fn formula_arguments(
    symbols: &SymbolTable,
    owner_symbol: SymbolHandle,
    local_type_parameters: &[TypeParameter],
    child_type_references: &Arena<crate::source_resolved::types::TypeReference>,
    member: &mut crate::source_resolved::expression::StaticMachineArgument,
) -> Vec<ExpressionHandle> {
    assign_static_argument_symbols(symbols, owner_symbol, local_type_parameters, member, true);
    fixed_core_static_symbols(symbols, member);
    let mut written = Vec::new();
    let mut pending = vec![&*member];
    while let Some(argument) = pending.pop() {
        if argument.type_reference.is_valid()
            && let crate::source_resolved::types::TypeReference::ConstExpression(constant) =
                child_type_references.get(argument.type_reference)
        {
            written.push(constant.expression);
        }
        if let Some(application) = &argument.application {
            pending.extend(application.arguments.iter());
        }
    }
    written
}

fn assign_expression_symbols_in_role(
    expressions: &mut ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<DomainConstraint>,
    symbols: &SymbolTable,
    owner_symbol: SymbolHandle,
    local_type_parameters: &[TypeParameter],
    (expression, role): (ExpressionHandle, NameRole),
) {
    let local = |name: &str| {
        local_type_parameters
            .iter()
            .rev()
            .find(|binding| {
                binding.name.as_str() == name
                    && binding.symbol.is_valid()
                    && matches!(
                        symbols.get(binding.symbol).kind,
                        SymbolKind::Local | SymbolKind::Parameter
                    )
            })
            .map(|binding| binding.symbol)
    };
    macro_rules! recurse {
        ($expression:expr) => {
            assign_expression_symbols(
                expressions,
                child_type_references,
                type_constraints,
                symbols,
                owner_symbol,
                local_type_parameters,
                $expression,
            )
        };
    }
    enum Action {
        None,
        Match(crate::source_resolved::expression::TableMatchExpression),
        ArrayLiteral(HandleSpan<ExpressionHandle>),
        Atomic(ExpressionHandle, ExpressionHandle),
        Binary(ExpressionHandle, ExpressionHandle),
        Cast(
            ExpressionHandle,
            arena::Handle<crate::source_resolved::types::TypeReference>,
            HandleSpan<crate::source_resolved::types::TypeReference>,
        ),
        Call(ExpressionHandle, HandleSpan<ExpressionHandle>),
        Indexed(ExpressionHandle, ExpressionHandle),
        Membership(
            ExpressionHandle,
            HandleSpan<crate::source_resolved::types::TypeReference>,
        ),
        Member(ExpressionHandle),
        Borrow(ExpressionHandle),
        StaticApplication(arena::Handle<crate::source_resolved::expression::StaticMachineArgument>),
        Name(crate::source_resolved::expression::TableNamePath),
        Range(ExpressionHandle, ExpressionHandle),
        StructLiteral(HandleSpan<crate::source_resolved::expression::TableStructLiteralField>),
        RequirementBinding(ExpressionHandle),
        Unary(ExpressionHandle),
        TypeRef(arena::Handle<crate::source_resolved::types::TypeReference>),
    }

    let action = match expressions.expression(expression) {
        // Typing refuses a block value in a proposition.
        ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => Action::None,
        ExpressionNode::Match(dispatch) => Action::Match(*dispatch),
        ExpressionNode::ArrayLiteral(values) => Action::ArrayLiteral(*values),
        ExpressionNode::Atomic(atomic) => Action::Atomic(atomic.value, atomic.result),
        ExpressionNode::Binary(binary) => Action::Binary(binary.left, binary.right),
        ExpressionNode::Cast(cast) => {
            Action::Cast(cast.value, cast.target_type, cast.semantic_domain_arguments)
        }
        ExpressionNode::Call(call) => Action::Call(call.receiver, call.arguments),
        ExpressionNode::Indexed(indexed) => Action::Indexed(indexed.collection, indexed.index),
        ExpressionNode::Membership(membership) => {
            Action::Membership(membership.value, membership.domain_arguments)
        }
        ExpressionNode::Member(member) => Action::Member(member.receiver),
        ExpressionNode::Borrow(inner) => Action::Borrow(inner.target),
        ExpressionNode::Name(path)
            if path.static_application.is_valid()
                && expressions.static_member(path.static_application).is_some() =>
        {
            Action::StaticApplication(path.static_application)
        }
        ExpressionNode::Name(path) => Action::Name(*path),
        ExpressionNode::Range(range) => Action::Range(range.start, range.end),
        ExpressionNode::StructLiteral(struct_literal) => {
            Action::StructLiteral(struct_literal.fields)
        }
        ExpressionNode::RequirementBinding(binding) => Action::RequirementBinding(binding.machine),
        ExpressionNode::Unary(unary) => Action::Unary(unary.operand),
        ExpressionNode::TypeExpression(type_reference)
        | ExpressionNode::ZeroValue(type_reference) => Action::TypeRef(*type_reference),
    };

    match action {
        Action::None => {}
        Action::Match(dispatch) => {
            for index in 0..dispatch.subjects.len() {
                let capture = expressions.match_captures(dispatch)[index];
                let subject = expressions.match_subject(capture).subject;
                recurse!(subject);
            }
            for arm_index in 0..dispatch.arms.len() {
                let arm = expressions.match_arms(dispatch.arms)[arm_index];
                for pattern_index in 0..arm.patterns.len() {
                    let component = expressions.match_patterns(arm.patterns)[pattern_index];
                    let (head, dependencies) = match component {
                        MatchPattern::Value(head) => (head, [head, ExpressionHandle::invalid()]),
                        MatchPattern::Destructure(pattern) => {
                            (pattern.head, [pattern.head, pattern.condition])
                        }
                        MatchPattern::Wildcard => (
                            ExpressionHandle::invalid(),
                            [ExpressionHandle::invalid(); 2],
                        ),
                    };
                    for pattern in dependencies {
                        if !pattern.is_valid() {
                            continue;
                        }
                        assign_expression_symbols_in_role(
                            expressions,
                            child_type_references,
                            type_constraints,
                            symbols,
                            owner_symbol,
                            local_type_parameters,
                            (
                                pattern,
                                if pattern == head {
                                    NameRole::PatternHead
                                } else {
                                    NameRole::Value
                                },
                            ),
                        );
                    }
                    if let MatchPattern::Destructure(pattern) = component {
                        crate::names::expression_paths::assign_pattern_field_symbols(
                            symbols,
                            expressions,
                            pattern,
                        );
                    }
                }
                if arm.guard.is_valid() {
                    recurse!(arm.guard);
                }
                recurse!(arm.value);
            }
        }
        Action::ArrayLiteral(values) => assign_expression_span_symbols(
            expressions,
            child_type_references,
            type_constraints,
            symbols,
            owner_symbol,
            local_type_parameters,
            values,
        ),
        Action::Atomic(value, result) => {
            recurse!(value);
            if result.is_valid() {
                recurse!(result);
            }
        }
        Action::Binary(left, right) => {
            recurse!(left);
            recurse!(right);
        }
        Action::Cast(value, target_type, semantic_domain_arguments) => {
            recurse!(value);
            crate::names::type_references::reassign_type_reference_symbols(
                symbols,
                child_type_references,
                type_constraints,
                local_type_parameters,
                target_type,
            );
            for handle in semantic_domain_arguments.handles() {
                crate::names::type_references::reassign_type_reference_symbols(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    handle,
                );
            }
        }
        Action::Call(receiver, arguments) => {
            if receiver.is_valid() {
                recurse!(receiver);
            }
            assign_expression_span_symbols(
                expressions,
                child_type_references,
                type_constraints,
                symbols,
                owner_symbol,
                local_type_parameters,
                arguments,
            );
            let normalized = normalize_expression_module_call(
                symbols,
                local_type_parameters,
                expressions,
                expression,
            );
            let target_symbol = if let Some(target) = normalized {
                target
            } else if receiver.is_valid() {
                SymbolHandle::invalid()
            } else if let ExpressionNode::Call(call) = expressions.expression(expression) {
                let parameter = local(call.target.as_str()).unwrap_or_else(|| {
                    let kinds: &[SymbolKind] = if owner_symbol.is_valid()
                        && symbols.get(owner_symbol).kind == SymbolKind::Trait
                    {
                        &[
                            SymbolKind::Parameter,
                            SymbolKind::PropositionParameter,
                            SymbolKind::MachineParameter,
                            SymbolKind::State,
                        ]
                    } else {
                        &[
                            SymbolKind::Parameter,
                            SymbolKind::PropositionParameter,
                            SymbolKind::MachineParameter,
                        ]
                    };
                    child_symbol_by_kinds(symbols, owner_symbol, kinds, call.target.as_str())
                });
                if parameter.is_valid() {
                    parameter
                } else {
                    resolve_free_call_target_symbol(symbols, &call.target)
                }
            } else {
                SymbolHandle::invalid()
            };
            if let ExpressionNode::Call(call) = expressions.expression_mut(expression) {
                call.target_symbol = target_symbol;
                for argument in &mut call.machine_arguments {
                    assign_static_argument_symbols(
                        symbols,
                        owner_symbol,
                        local_type_parameters,
                        argument,
                        true,
                    );
                }
            }
            if !target_symbol.is_valid()
                && !receiver.is_valid()
                && let ExpressionNode::Call(call) = expressions.expression(expression)
            {
                let outcome = crate::names::paths::unresolved_scoped_call_name(
                    symbols,
                    owner_symbol,
                    &[],
                    &call.target,
                );
                expressions.set_unresolved_name(expression, outcome);
            }
        }
        Action::Indexed(collection, index) => {
            recurse!(collection);
            recurse!(index);
        }
        Action::Membership(value, domain_arguments) => {
            recurse!(value);
            for handle in domain_arguments.handles() {
                crate::names::type_references::reassign_type_reference_symbols(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    handle,
                );
            }
        }
        Action::Member(receiver) => {
            recurse!(receiver);
            let field = match expressions.expression(expression) {
                ExpressionNode::Member(member) => {
                    crate::names::expression_paths::saved_payload_field_symbol(
                        symbols,
                        expressions,
                        receiver,
                        &member.member,
                    )
                }
                _ => None,
            };
            if let Some(field) = field
                && let ExpressionNode::Member(selected) = expressions.expression_mut(expression)
            {
                selected.member_symbol = field;
            }
        }
        Action::Borrow(target) => recurse!(target),
        // A foundation type applied in a formula, `|proof|::Box::<S>` or
        // `|proof|::Squash::<W>`, names the type its static arguments form;
        // a proposition written as one of those arguments is resolved here
        // like the formula around it.
        Action::StaticApplication(static_application) => {
            let mut member = expressions
                .static_member(static_application)
                .cloned()
                .expect("the guard found the applied member");
            let written = formula_arguments(
                symbols,
                owner_symbol,
                local_type_parameters,
                child_type_references,
                &mut member,
            );
            for argument in written {
                recurse!(argument);
            }
            let symbol = member.symbol;
            *expressions
                .static_member_mut(static_application)
                .expect("the applied member belongs to this table") = member;
            if let ExpressionNode::Name(path) = expressions.expression_mut(expression) {
                path.head_symbol = symbol;
                path.symbol = symbol;
            }
        }
        Action::Name(path) => {
            let members = expressions.name_path_members(path.members);
            let parameter = match members {
                [name] => local(name.as_str()).unwrap_or_else(|| {
                    child_symbol_by_kinds(
                        symbols,
                        owner_symbol,
                        &[
                            SymbolKind::Parameter,
                            SymbolKind::TypeParameter,
                            SymbolKind::PropositionMachineParameter,
                        ],
                        name.as_str(),
                    )
                }),
                _ => SymbolHandle::invalid(),
            };
            let (head_symbol, symbol) =
                if parameter.is_valid() || (members.len() == 1 && role == NameRole::Value) {
                    (parameter, parameter)
                } else {
                    resolve_state_scoped_table_path(
                        symbols,
                        owner_symbol,
                        SymbolHandle::invalid(),
                        expressions,
                        &path,
                        None,
                    )
                };
            let member_count = members.len();
            // Mathematical bodies and proof formulas construct the same case
            // values as machine expressions. Resolve the lexical head first so
            // a value binding cannot be reinterpreted as a constructor namespace.
            if role == NameRole::Value
                && (!head_symbol.is_valid()
                    || matches!(
                        symbols.get(head_symbol).kind,
                        SymbolKind::Data | SymbolKind::Module
                    ))
                && crate::names::expressions::normalize_qualified_case_value(
                    symbols,
                    None,
                    expressions,
                    &path,
                    expression,
                )
            {
                return;
            }
            if member_count == 1 && head_symbol.is_valid() {
                expressions.set_name_path_member_symbol_at_offset(
                    path.member_symbols,
                    0,
                    head_symbol,
                );
            } else if head_symbol.is_valid() {
                let member_symbols = resolve_state_scoped_table_path_member_symbols(
                    symbols,
                    owner_symbol,
                    SymbolHandle::invalid(),
                    expressions,
                    &path,
                );
                for (offset, member_symbol) in (0u32..).zip(member_symbols) {
                    expressions.set_name_path_member_symbol_at_offset(
                        path.member_symbols,
                        offset,
                        member_symbol,
                    );
                }
            }
            if let ExpressionNode::Name(path) = expressions.expression_mut(expression) {
                path.head_symbol = head_symbol;
                path.symbol = symbol;
            }
            if !symbol.is_valid() && !path.reserved_result_of.is_valid() {
                let outcome = crate::names::paths::unresolved_scoped_name(
                    symbols,
                    owner_symbol,
                    SymbolHandle::invalid(),
                    expressions.name_path_members(path.members),
                );
                expressions.set_unresolved_name(expression, outcome);
            }
        }
        Action::Range(start, end) => {
            if start.is_valid() {
                recurse!(start);
            }
            if end.is_valid() {
                recurse!(end);
            }
        }
        Action::StructLiteral(fields) => {
            for index in 0..fields.len() {
                let value = expressions.struct_fields(fields)[index].value;
                recurse!(value);
            }
            assign_struct_literal_symbols(symbols, None, expressions, expression);
        }
        Action::RequirementBinding(machine) => {
            recurse!(machine);
            crate::names::expressions::assign_requirement_binding_symbols(
                symbols,
                expressions,
                expression,
            );
        }
        Action::Unary(operand) => recurse!(operand),
        Action::TypeRef(type_reference) => {
            crate::names::type_references::reassign_type_reference_symbols(
                symbols,
                child_type_references,
                type_constraints,
                local_type_parameters,
                type_reference,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::frontend_fixture::Lexer;
    use crate::resolver::{ResolutionRequest, resolve_complete as resolve};
    use crate::source_resolved::mathematical::MathematicalBody;
    use symbols::FixedCoreDeclaration;

    #[test]
    fn mathematical_match_keeps_case_selector_separate_from_constructed_value() {
        let text = r#"
                data Choice { case First(item: bool); case Other; }
                let select(value: Choice): Choice = match value {
                    Choice::First { item } -> Choice::First { item: item },
                    _ -> Choice::Other
                };
            "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add("mathematical-match.omg".into(), text.into())
            .source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        let syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let MathematicalBody::Definition(body) = program.mathematical_definitions[0].body else {
            panic!("the mathematical match must retain its definition");
        };
        let expressions = &program.tables.bodies.expressions;
        let ExpressionNode::Match(dispatch) = expressions.expression(body) else {
            panic!("the mathematical body must retain its match");
        };
        let arm = &expressions.match_arms(dispatch.arms)[0];
        let [MatchPattern::Destructure(pattern)] = expressions.match_patterns(arm.patterns) else {
            panic!("the case pattern must retain its destructure selector");
        };
        let ExpressionNode::Name(selector) = expressions.expression(pattern.head) else {
            panic!("a pattern selector must retain declaration identity");
        };
        assert_eq!(
            program.symbols.get(selector.symbol).kind,
            SymbolKind::Variant
        );
        let ExpressionNode::StructLiteral(value) = expressions.expression(arm.value) else {
            panic!("the arm result must construct its case value");
        };
        assert_eq!(value.case_symbol, Some(selector.symbol));
        let field = &expressions.match_fields(pattern.fields)[0];
        let result_field = &expressions.struct_fields(value.fields)[0];
        let ExpressionNode::Member(read) = expressions.expression(result_field.value) else {
            panic!("the case body reads its bound field");
        };
        assert!(field.field_symbol.is_valid());
        assert_eq!(read.member_symbol, field.field_symbol);
        assert_eq!(result_field.field_symbol, field.field_symbol);
    }

    #[test]
    fn a_contract_call_selects_the_fixed_core_identity_like_a_body_call() {
        let text = "use {omega}/language/core/proof/foundation.omg as logic;\n\
                    use foundation.omg as user;\n\
                    machine user_witness(value: |user|::Identity) {}\n\
                    machine same(value: f64) -> f64\n\
                    ensures |logic|::Identity::<f64>(result, value)\n\
                    { transition |logic|::Identity::<f64>(value, value) { _ -> (value) } }\n\
                    machine unbound(value: f64) -> f64\n\
                    ensures core::Identity::<f64>(result, value)\n\
                    { transition core::Identity::<f64>(value, value) { _ -> (value) } }\n";
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add("app/identity.omg".into(), text.into())
            .source_id;
        sources.add_with_metadata(
            "core/proof/foundation.omg".into(),
            std::str::from_utf8(bundled_declarations::bytes(
                language_core::bundled_files::BundledFile::CoreFoundation,
            ))
            .unwrap()
            .into(),
            "core".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
        );
        let user_text = "public data Identity {}";
        let user_id = sources
            .add("app/foundation.omg".into(), user_text.into())
            .source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        let mut syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).unwrap();
        crate::frontend_fixture::parse(
            &mut syntax,
            user_id,
            &Lexer::new(user_text).tokenize().unwrap(),
        )
        .unwrap();
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let identity = program
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Identity)
            .expect("the fixed core vocabulary is installed");
        let calls = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .filter_map(|(_, node)| match node {
                ExpressionNode::Call(call) => Some(call.target_symbol),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(calls.len(), 4);
        assert_eq!(
            calls.iter().filter(|&&symbol| symbol == identity).count(),
            2
        );
        assert_eq!(calls.iter().filter(|symbol| !symbol.is_valid()).count(), 2);

        let reference = source_text::SourceSpan::new(source_id, source_text::Span::new(0, 3));
        let lookup = |path: &str| program.symbols.lookup_source_type(path, reference).unique();
        for (member, fixed) in [
            ("Level", FixedCoreDeclaration::Level),
            ("Type", FixedCoreDeclaration::Type),
            ("Strict", FixedCoreDeclaration::Strict),
            ("Squash", FixedCoreDeclaration::Squash),
            ("Identity", FixedCoreDeclaration::Identity),
            ("Box", FixedCoreDeclaration::Box),
        ] {
            assert_eq!(
                lookup(&format!("|logic|::{member}")),
                program.symbols.fixed_core_declaration_symbol(fixed)
            );
            assert_eq!(lookup(&format!("|absent|::{member}")), None);
            assert_eq!(lookup(member), None);
            assert_eq!(lookup(fixed.name()), None);
        }
        let user_identity = lookup("|user|::Identity").unwrap();
        assert_eq!(program.symbols.get(user_identity).kind, SymbolKind::Data);
        assert_eq!(
            program
                .symbols
                .fixed_core_declaration_for_symbol(user_identity),
            None
        );
    }
}
