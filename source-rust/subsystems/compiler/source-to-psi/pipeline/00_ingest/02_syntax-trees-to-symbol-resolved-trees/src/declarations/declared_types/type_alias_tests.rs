/* Real parser trees exercise caller-first expansion and declaration cycles. */

use super::*;

fn normalized(text: &str) -> Result<SyntaxTrees, Vec<Diagnostic>> {
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let id = sources
        .add("alias/main.omg".into(), text.to_owned())
        .source_id;
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
    let selection =
        ConstantSelection::new(&syntax, Some(std::sync::Arc::new(sources)), Vec::new())?;
    normalize(&mut syntax, &selection)?;
    Ok(syntax)
}

fn parsed(text: &str) -> (SyntaxTrees, crate::source_inputs::SourceMap) {
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let mut sources = crate::source_inputs::SourceMap::default();
    let id = sources
        .add("headers/main.omg".into(), text.to_owned())
        .source_id;
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
    (syntax, sources)
}

/* Normalization reads each name's roles through the header index; the
index must answer exactly what scanning every root item answers. */
#[test]
fn indexed_header_roles_match_the_full_root_scan() {
    let text = "data Pair<A, B> { first: A; second: B; }
         machine choose<T, const N: u32>(value: T) -> T { value }
         trait Shape<T> {}
         data Count = u64;
         data Twice<T> = Pair<T, T>;";
    let (syntax, sources) = parsed(text);
    let selection =
        ConstantSelection::new(&syntax, Some(std::sync::Arc::new(sources)), Vec::new()).unwrap();
    let headers = RootHeaders::of(&syntax);
    assert!(headers.serves(&syntax));
    let kinds = [
        SymbolKind::Data,
        SymbolKind::TypeAlias,
        SymbolKind::Machine,
        SymbolKind::Trait,
    ];
    let names = syntax
        .root_items()
        .filter_map(|item| match item {
            Item::Data(data) => Some(data.name.clone()),
            Item::Machine(machine) => Some(machine.name.clone()),
            Item::Trait(definition) => Some(definition.name.clone()),
            Item::TypeAlias(alias) => Some(alias.name.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(names.len(), 5);
    for name in &names {
        assert_eq!(
            selection.generic_parameter_roles_in(&syntax, &headers, name, &kinds),
            selection.generic_parameter_roles(&syntax, name, &kinds),
            "roles of `{}`",
            name.as_str(&syntax)
        );
    }
    let roles = |spelling: &str| {
        let name = names
            .iter()
            .find(|name| name.as_str(&syntax) == spelling)
            .unwrap();
        selection.generic_parameter_roles_in(&syntax, &headers, name, &kinds)
    };
    use GenericParameterRole::{Const, Type};
    assert_eq!(roles("Pair"), Some(vec![Type, Type]));
    assert_eq!(roles("choose"), Some(vec![Type, Const]));
    assert_eq!(roles("Count"), Some(Vec::new()));
}

/* A forest that gained a root item after indexing is not served by the
old rows, so a lookup falls back to scanning every root item. */
#[test]
fn a_header_index_refuses_a_forest_with_more_root_items() {
    let (small, _) = parsed("data One<T> { value: T; }");
    let (larger, _) = parsed("data One<T> { value: T; } data Two<T> { value: T; }");
    let headers = RootHeaders::of(&small);
    assert!(headers.serves(&small));
    assert!(!headers.serves(&larger));
}

#[test]
fn a_domain_declared_on_an_alias_retains_its_qualified_carrier_and_index_binders() {
    let syntax = normalized(
        "data Word {} data Count = u64; data P = bool;
         data Segment<T> { value: T; } domain<T> Segment<T>::Stored<T>;
         data Kept = Segment<Word> in Stored<Word>;
         domain<P, const N: Count> Kept::Side<P, N>;",
    )
    .unwrap();
    let domain = syntax
        .root_items()
        .filter_map(Item::as_domain)
        .last()
        .unwrap();
    assert_eq!(domain.name.as_str(&syntax), "Kept::Side");
    let refs = &syntax.type_references;
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = refs.type_reference(domain.target_type)
    else {
        panic!("the alias's Stored qualification must remain on the carrier")
    };
    let TypeReferenceNode::Generic { base_name, .. } = refs.type_reference(*base_type) else {
        panic!("the alias's carrier is Segment<Word>")
    };
    assert_eq!(base_name.as_str(&syntax), "Segment");
    let [syntax_trees::types::TypeConstraintNode::Domain(stored)] = refs.constraints(*constraints)
    else {
        panic!("the carrier has one indexed domain")
    };
    assert_eq!(stored.name.as_str(&syntax), "Stored");
    assert_eq!(refs.type_alias_applications(domain.target_type).count(), 1);
    let parameters = syntax.items.type_parameters(domain.type_parameters);
    let TypeParameterKind::Const { type_reference } = parameters[1].kind else {
        panic!("N has a declared index type")
    };
    assert_eq!(
        refs.type_reference(type_reference)
            .as_named()
            .unwrap()
            .as_str(&syntax),
        "u64"
    );
    let indices = refs.type_reference_handles(domain.index_arguments);
    assert_eq!(
        indices
            .iter()
            .map(|index| refs
                .type_reference(*index)
                .as_named()
                .unwrap()
                .as_str(&syntax))
            .collect::<Vec<_>>(),
        ["P", "N"]
    );
}

#[test]
fn proof_bindings_share_arm_names_and_preserve_nested_scopes() {
    use syntax_trees::expression::ExpressionNode;

    let (syntax, _) = parsed(
        "machine inspect(input: Outcome) -> u64 {
             match input {
                 Outcome::Success { ; selected: outer_proof } if ready() -> match input {
                     Outcome::Success { ; selected: inner_proof } if allowed() -> accept(),
                     _ -> retry()
                 },
                 _ -> fallback()
             }
         }",
    );
    let table = &syntax.expressions;
    let matched = |handle| {
        let ExpressionNode::Match(dispatch) = table.expression(handle) else {
            panic!("expected a match expression");
        };
        table.match_arms(dispatch.arms)
    };
    let root = table
        .iter_expressions()
        .filter_map(|(handle, node)| matches!(node, ExpressionNode::Match(_)).then_some(handle))
        .find(|&handle| {
            matches!(
                table.expression(matched(handle)[0].value),
                ExpressionNode::Match(_)
            )
        })
        .expect("outer match");
    let [outer, fallback] = matched(root) else {
        panic!("two outer arms")
    };
    let [inner, retry] = matched(outer.value) else {
        panic!("two inner arms")
    };
    let mut expressions = crate::tables::HandleSet::new();
    crate::declarations::generic_data::collect_expression_handles(&syntax, root, &mut expressions);
    let enclosing = [String::from("input")];
    let bindings = static_operands::proof_bindings(&syntax, &expressions, &enclosing);
    assert_eq!(bindings.get(outer.guard), ["input", "outer_proof"]);
    assert!(std::ptr::eq(
        bindings.get(outer.guard),
        bindings.get(retry.value)
    ));
    assert_eq!(
        bindings.get(inner.value),
        ["input", "outer_proof", "inner_proof"]
    );
    assert!(std::ptr::eq(
        bindings.get(inner.guard),
        bindings.get(inner.value)
    ));
    assert!(std::ptr::eq(
        bindings.get(fallback.value),
        enclosing.as_slice()
    ));
}

#[test]
fn static_call_rewrites_preserve_type_inputs_and_literal_operands() {
    use syntax_trees::expression::ExpressionNode;

    for (arguments, needs_rewrite) in [
        ("@Word", false),
        ("@Word, 7, witness.limit", false),
        ("@Word, 7, witness.limit, Word", true),
        ("@Word, 7, witness.limit, Container<Word>", true),
    ] {
        let source = format!(
            "data Word = u64;
             machine read() -> u64 {{ inspect::<{arguments}>() }}"
        );
        let (mut syntax, sources) = parsed(&source);
        let call_handle = syntax
            .expressions
            .iter_expressions()
            .find_map(|(handle, node)| matches!(node, ExpressionNode::Call(_)).then_some(handle))
            .expect("inspect call");
        let ExpressionNode::Call(call) = syntax.expressions.expression(call_handle) else {
            unreachable!()
        };
        assert_eq!(
            static_operands::call_needs_static_rewrite(&call.machine_arguments),
            needs_rewrite
        );
        let reference = call.machine_arguments[0].type_reference;
        let selection =
            ConstantSelection::new(&syntax, Some(std::sync::Arc::new(sources)), Vec::new())
                .unwrap();
        normalize(&mut syntax, &selection).unwrap();

        let ExpressionNode::Call(call) = syntax.expressions.expression(call_handle) else {
            panic!("expected the original call");
        };
        let arguments = &call.machine_arguments;
        assert_eq!(arguments[0].type_reference, reference);
        let types = &syntax.type_references;
        let TypeReferenceNode::Reference { referee, .. } = types.type_reference(reference) else {
            panic!("expected a reference to Word");
        };
        let TypeReferenceNode::Named(name) = types.type_reference(*referee) else {
            panic!("expected the expanded Word alias");
        };
        assert_eq!(name.as_str(&syntax), "u64");
        assert_eq!(types.type_alias_applications(*referee).count(), 1);
        if arguments.len() > 1 {
            assert!(arguments[1].const_literal.is_some());
            assert!(arguments[2].evidence_projection.is_some());
        }
        if needs_rewrite {
            let alias = match &arguments[3].application {
                Some(application) => &application.arguments[0],
                None => &arguments[3],
            };
            assert!(alias.type_reference.is_valid());
            assert_eq!(
                types.type_alias_applications(alias.type_reference).count(),
                1
            );
        }
    }
}

#[test]
fn a_generic_alias_supplies_an_open_static_machine_contract() {
    let syntax = normalized(
        "machine admissible<T>(value: T) -> bool { true }
         data Predicate<T> = machine(value: T) -> bool requires admissible(value);
         machine accepts<const Test: Predicate<u32>>(value: u32) -> bool { Test(value) }",
    )
    .unwrap();
    let machine = syntax
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) if machine.name.as_str(&syntax) == "accepts" => Some(machine),
            _ => None,
        })
        .unwrap();
    let parameters = syntax.items.type_parameters(machine.type_parameters);
    let TypeParameterKind::Machine {
        contract: Some(syntax_trees::item::MachineParameterContract::Structural(signature)),
    } = &parameters[0].kind
    else {
        panic!("Test must be a structural callable binder");
    };
    assert_eq!(signature.name.as_str(&syntax), "Test");
    assert!(signature.service_reach_keyword_source_spans.is_empty());
    assert!(signature.contract_axes.declares_no_crash_route());
    let argument = syntax.items.state_parameters(signature.parameters)[0];
    let reference = syntax.items.state_parameter(argument).type_reference;
    let TypeReferenceNode::Named(name) = syntax.type_references.type_reference(reference) else {
        panic!("the applied predicate has a concrete input");
    };
    assert_eq!(name.as_str(&syntax), "u32");
}

#[test]
fn alias_typed_proofs_keep_the_contract_without_selecting_code() {
    let syntax = normalized(
        "data NonzeroIsPositive = machine(n: u8) requires n != 0u8 ensures n > 0u8;
         machine accepts<Step: NonzeroIsPositive, const Run: NonzeroIsPositive>(n: u8) {}",
    )
    .unwrap();
    let machine = syntax
        .root_items()
        .find_map(|item| match item {
            Item::Machine(machine) => Some(machine),
            _ => None,
        })
        .unwrap();
    let parameters = syntax.items.type_parameters(machine.type_parameters);
    let TypeParameterKind::Proof { contract } = &parameters[0].kind else {
        panic!("an alias-typed header parameter requests proof");
    };
    assert_eq!(contract.name.as_str(&syntax), "Step");
    assert_eq!(
        syntax.items.capability_contracts(contract.contracts).len(),
        2
    );
    assert_eq!(syntax.items.state_parameters(contract.parameters).len(), 1);
    assert!(matches!(
        parameters[1].kind,
        TypeParameterKind::Machine { .. }
    ));
}

#[test]
fn proof_header_resolution_retains_distinct_formal_namespaces() {
    use crate::resolver::resolve_complete as resolve;
    use crate::source_resolved::data::TypeParameterKind as ResolvedKind;
    use crate::source_resolved::domain::ProofFact;
    use crate::source_resolved::expression::ExpressionNode as ResolvedExpression;
    let source = "data Positive = machine(n: u8) requires n != 0u8 ensures n > 0u8;
        machine positive(n: u8) requires n != 0u8 ensures n > 0u8 {}
        machine accepts<First: Positive, Second: Positive>(n: u8) { First(n); Second(n); }
        machine entry() -> u8 { accepts::<positive, positive>(7u8); 0u8 }";
    let program = resolve(crate::tests::source_request(source)).unwrap();
    let machine = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "accepts")
        .unwrap();
    let parameters = program.data_type_parameters(machine.type_parameters);
    let formals = parameters
        .iter()
        .map(|parameter| {
            let ResolvedKind::Proof { contract } = &parameter.kind else {
                panic!("the declared proof must keep its kind");
            };
            assert_eq!(contract.symbol, parameter.symbol);
            let formal = program.state_parameters(contract.parameters)[0].symbol;
            assert_eq!(program.symbols.get(formal).parent, parameter.symbol);
            let expressions = &program.tables.bodies.expressions;
            let declarations = &program.tables.declarations;
            for clause in declarations
                .signature_contracts
                .span_or_empty(contract.contracts)
            {
                for fact in declarations.proof_facts.span_or_empty(clause.facts) {
                    let ProofFact::Expression(expression) = fact else {
                        panic!("the fixture uses scalar clauses");
                    };
                    let ResolvedExpression::Binary(binary) = expressions.expression(*expression)
                    else {
                        panic!("each clause compares its formal with zero");
                    };
                    let ResolvedExpression::Name(name) = expressions.expression(binary.left) else {
                        panic!("the left operand names the alias formal");
                    };
                    assert_eq!(
                        name.symbol, formal,
                        "each alias use owns its value references"
                    );
                }
            }
            formal
        })
        .collect::<Vec<_>>();
    assert_ne!(formals[0], formals[1]);
    let calls = program
        .tables
        .declarations
        .state_statements
        .iter()
        .filter_map(|(_, statement)| match statement {
            crate::source_resolved::statement::Statement::Call(call) => {
                matches!(call.target.as_str(), "First" | "Second").then_some(call.target_symbol)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        calls,
        parameters
            .iter()
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>(),
        "logical applications retain their exact proof binders, not executable targets"
    );
    let positive = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "positive")
        .unwrap();
    let call = program
        .tables
        .declarations
        .state_statements
        .iter()
        .find_map(|(_, statement)| match statement {
            crate::source_resolved::statement::Statement::Call(call)
                if call.target.as_str() == "accepts" =>
            {
                Some(call)
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(call.machine_arguments.len(), 2);
    for argument in &call.machine_arguments {
        assert!(program.symbols.symbols().nodes().is_valid(argument.symbol));
        let selected = program.symbols.get(argument.symbol);
        assert_eq!(selected.kind, symbols::SymbolKind::State);
        assert_eq!(selected.parent, positive.symbol);
    }
}

/// lifetimes.md: "Duplicate binders and undeclared tags reject." An
/// alias owns the lifetimes its expansion writes, so `'capture`
/// rejects at the alias whether or not the receiving machine happens
/// to declare a binder with that tag. The alias that declares and
/// substitutes `'capture` expands to the use site's own argument.
#[test]
fn an_alias_lifetime_is_bound_by_the_alias_not_by_its_use_site() {
    for source in [
        "data View = @'capture [u8]; machine build_entry(view: View) { }",
        "data View = @'capture [u8]; machine build_entry<'capture>(view: View) { }",
    ] {
        let errors = normalized(source).unwrap_err();
        assert_eq!(
            errors
                .iter()
                .map(|error| error.refusal_kind)
                .collect::<Vec<_>>(),
            [Some(
                diagnostics::ResolutionRefusalKind::TypeAliasExpansionInvalid.into()
            )],
            "{source}: {errors:?}"
        );
        let span = errors[0].source_span.expect("the tag is authored").span;
        assert_eq!(&source[span.start..span.end], "capture", "{source}");
    }
    normalized(
        "data View<'capture> = @'capture [u8]; \
             machine build_entry<'storage>(view: View<'storage>) { }",
    )
    .unwrap();
}

#[test]
fn aliases_expand_supplied_arguments_before_rhs_cycles_and_keep_obligations() {
    let syntax =
        normalized("data Identity<T> = T; data Cell { value: Identity<Identity<u8>>; }").unwrap();
    let data = syntax
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) => Some(data),
            _ => None,
        })
        .unwrap();
    let syntax_trees::item::DataMember::Field(field) = &syntax.items.data_members(data.members)[0]
    else {
        panic!("field");
    };
    let TypeReferenceNode::Named(name) =
        syntax.type_references.type_reference(field.type_reference)
    else {
        panic!("transparent expansion");
    };
    assert_eq!(name.as_str(&syntax), "u8");
    assert_eq!(
        syntax
            .type_references
            .type_alias_applications(field.type_reference)
            .count(),
        2
    );
    let mut repeated = normalized(
        "data T = bool; data Id<X> = X; data Wrap<U> = Id<U>; data Box<T> { value: Wrap<T>; }",
    )
    .unwrap();
    let new_source = "data Other<T> { value: Wrap<T>; }";
    let tokens = crate::frontend_fixture::Lexer::new(new_source)
        .tokenize()
        .unwrap();
    let later =
        crate::frontend_fixture::parse_syntax_trees_with_id(source_text::SourceId(77), &tokens)
            .unwrap();
    repeated.extend_from(&later);
    let selection = ConstantSelection::new(&repeated, None, Vec::new()).unwrap();
    normalize(&mut repeated, &selection).unwrap();
    let data = repeated
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) if data.name.as_str(&repeated) == "Other" => Some(data),
            _ => None,
        })
        .unwrap();
    let syntax_trees::item::DataMember::Field(field) =
        &repeated.items.data_members(data.members)[0]
    else {
        panic!("field");
    };
    let TypeReferenceNode::Named(name) = repeated
        .type_references
        .type_reference(field.type_reference)
    else {
        panic!("caller type parameter");
    };
    assert_eq!(name.as_str(&repeated), "T");
    let settled = repeated.clone();
    normalize(&mut repeated, &selection).unwrap();
    assert_eq!(
        repeated, settled,
        "a settled source phase must not allocate more header work"
    );

    let mut global = normalized("data Real { value: u8; } data Global<X> = Real; data Outer<Real> = Global<u8>; data View { value: Outer<bool>; }").unwrap();
    let tokens = crate::frontend_fixture::Lexer::new("data Later { value: Outer<bool>; }")
        .tokenize()
        .unwrap();
    let later =
        crate::frontend_fixture::parse_syntax_trees_with_id(source_text::SourceId(78), &tokens)
            .unwrap();
    global.extend_from(&later);
    let selection = ConstantSelection::new(&global, None, Vec::new()).unwrap();
    normalize(&mut global, &selection).unwrap();
    let later = global
        .root_items()
        .find_map(|item| match item {
            Item::Data(data) if data.name.as_str(&global) == "Later" => Some(data),
            _ => None,
        })
        .unwrap();
    let syntax_trees::item::DataMember::Field(field) = &global.items.data_members(later.members)[0]
    else {
        panic!("field");
    };
    let TypeReferenceNode::Named(name) =
        global.type_references.type_reference(field.type_reference)
    else {
        panic!("global nominal");
    };
    assert_eq!(
        name.as_str(&global),
        "Real",
        "a normalized global must not become Outer’s same-spelled formal"
    );
    for source in [
        "data Recursive<T> = Recursive<[T; 2]>;",
        "data First<T> = Second<T>; data Second<T> = First<[T; 2]>;",
    ] {
        let errors = normalized(source).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|error| error.to_string().contains("recursive declaration cycle"))
        );
    }
}

#[test]
fn callable_signature_inner_type_binder_shadows_enclosing_same_spelled_binder() {
    use crate::resolver::resolve_complete as resolve;
    use crate::source_resolved::data::{MachineParameterContract, TypeParameterKind as Kind};
    use crate::source_resolved::types::TypeReference;

    let source = "data Visitor = machine<T>(item: T) -> T reaches none;
        machine combine<T, const V: Visitor>(outer: T) -> T reaches none {
            V::<T>(outer)
        }";
    let program = resolve(crate::tests::source_request(source)).unwrap();
    let combine = program
        .machines
        .iter()
        .find(|machine| machine.name.as_str() == "combine")
        .unwrap();
    let parameters = program.machine_type_parameters(combine);
    let outer_t = parameters[0].symbol;
    let Kind::Machine {
        contract: MachineParameterContract::Structural(signature),
    } = &parameters[1].kind
    else {
        panic!("V must resolve as a structural callable parameter");
    };
    let inner_t = program.data_type_parameters(signature.type_parameters)[0].symbol;
    assert_ne!(
        inner_t, outer_t,
        "the callable signature's own `T` must be distinct from enclosing `combine::T`"
    );
    let formal = &program.state_parameters(signature.parameters)[0];
    let TypeReference::Named { symbol, .. } = &formal.type_reference else {
        panic!("item parameter must name a type binder");
    };
    assert_eq!(
        *symbol, inner_t,
        "item: T must bind to the callable signature's inner `T`, not enclosing `combine::T`"
    );
    let Some(TypeReference::Named {
        symbol: return_symbol,
        ..
    }) = &signature.return_type
    else {
        panic!("return type must name a type binder");
    };
    assert_eq!(
        *return_symbol, inner_t,
        "return type T must bind to the callable signature's inner `T`, not enclosing `combine::T`"
    );
}
