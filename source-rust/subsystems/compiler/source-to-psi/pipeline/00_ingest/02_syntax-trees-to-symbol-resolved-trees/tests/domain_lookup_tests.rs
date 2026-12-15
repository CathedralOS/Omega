/*
    Proof-fact membership and expression membership used to answer one
    spelling differently. A domain and a case that share the spelling are
    one contested membership: the fact does not bind the domain.
*/

use crate::frontend_fixture::Lexer;
use crate::resolver::{ResolutionRequest, resolve_complete as resolve};
use crate::source_resolved::domain::ProofFact;
use symbols::SymbolHandle;

pub(super) fn resolve_result(
    source_text: &str,
) -> Result<crate::source_resolved::SymbolResolvedTrees, Vec<diagnostics::Diagnostic>> {
    let tokens = Lexer::new(source_text).tokenize().expect("tokens");
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add("domain-lookup/main.omg".into(), source_text.to_owned())
        .source_id;
    let syntax =
        crate::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).expect("parse");
    let core = std::path::Path::new("core");
    sources.add_with_metadata(
        core.join("foundation.omg"),
        std::str::from_utf8(bundled_declarations::bytes(
            language_core::bundled_files::BundledFile::CoreFoundation,
        ))
        .unwrap()
        .into(),
        core.into(),
        None,
        source_admission::SourceOrigin::Toolchain,
    );
    let imports = crate::fixtures::fixture_local_and_core_imports(&syntax, &sources, core);
    resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(sources)),
        top_level_bindings: imports,
        retained_base: None,
    })
}

fn resolve_source(source_text: &str) -> crate::source_resolved::SymbolResolvedTrees {
    resolve_result(source_text).unwrap_or_else(|errors| panic!("resolve failed: {errors:?}"))
}

#[test]
fn data_and_domain_cleanup_select_the_machine_declaration() {
    let program = resolve_source(
        "data Lease dropped by release { mark: u32; }
         data Guard { mark: u32; }
         domain Guard::Held dropped by unlock;
         machine release(lease: Lease) {}
         machine unlock(guard: Guard) {}",
    );
    let data_cleanup = program
        .data_definitions
        .iter()
        .find_map(|data| data.cleanup_selection.as_ref())
        .expect("Lease cleanup");
    let domain_cleanup = program
        .domain_definitions
        .iter()
        .find_map(|domain| domain.cleanup_selection.as_ref())
        .expect("Held cleanup");
    for (selection, expected) in [(data_cleanup, "release"), (domain_cleanup, "unlock")] {
        let machine = program
            .machines
            .by_symbol(selection.symbol)
            .expect("cleanup machine");
        assert_eq!(program.symbols.name(machine.symbol), expected);
        let entry = program.machine_state_handles(machine.states)[0];
        assert_ne!(program.machine_state(entry).symbol, selection.symbol);
    }
}

#[test]
fn qualified_cleanup_never_retries_the_leaf() {
    let program = resolve_source(
        "data Lease dropped by Missing::Policy::release { mark: u32; }
         machine release(lease: Lease) {}",
    );
    let cleanup = program
        .data_definitions
        .iter()
        .find_map(|data| data.cleanup_selection.as_ref())
        .expect("Lease cleanup");
    assert!(!cleanup.symbol.is_valid());
}

#[test]
fn cleanup_application_retains_the_data_parameter() {
    let program = resolve_source(
        "data Lease<Element> dropped by release<Element> { mark: Element; }
         machine release<Element>(lease: Lease<Element>) {}",
    );
    let cleanup = program
        .data_definitions
        .iter()
        .find_map(|data| data.cleanup_selection.as_ref())
        .expect("Lease cleanup");
    assert_eq!(program.symbols.name(cleanup.symbol), "release");
    let application = cleanup.application.as_ref().expect("release application");
    assert_eq!(
        program.symbols.name(application.arguments[0].symbol),
        "Element"
    );
}

#[test]
fn cleanup_does_not_choose_between_overloads() {
    let program = resolve_source(
        "data Lease dropped by release { mark: u32; }
         machine release(lease: Lease) {}
         machine release(mark: u32) {}",
    );
    let cleanup = program
        .data_definitions
        .iter()
        .find_map(|data| data.cleanup_selection.as_ref())
        .expect("Lease cleanup");
    assert!(!cleanup.symbol.is_valid());
}

fn fact_domain(program: &crate::source_resolved::SymbolResolvedTrees) -> SymbolHandle {
    let data = program
        .data_definitions
        .iter()
        .next()
        .expect("one data declaration");
    let [ProofFact::Membership(membership)] = program.proof_facts(data.requires_facts) else {
        panic!(
            "expected one membership fact, got {:?}",
            program.proof_facts(data.requires_facts)
        );
    };
    membership.domain_symbol
}

#[test]
fn a_foreign_carrier_keeps_its_symbol_and_the_domain_stays_in_the_declaring_file() {
    use crate::source_resolved::types::TypeReference;

    let mut files = crate::source_inputs::SourceMap::default();
    let mut syntax = syntax_trees::SyntaxTrees::default();
    let mut add = |path: &str, text: &str| {
        let id = files.add(path.into(), text.into()).source_id;
        let tokens = Lexer::new(text).tokenize().unwrap();
        crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
        id
    };
    let rat = add("units/rat.omg", "public data Rat {}");
    let rules = add(
        "units/rules.omg",
        "use rat.omg as chosen; data Rat {} public domain |chosen|::Rat::NonZero; \
         machine local(x: |chosen|::Rat in NonZero) {}",
    );
    add(
        "units/client.omg",
        "use rules.omg as policy; use rat.omg; \
         data Checked requires value in |policy|::Rat::NonZero { value: |rat|::Rat; }",
    );
    let imports = crate::fixtures::fixture_file_bindings(
        &files,
        &[
            ("units/rules.omg", "units/rat.omg", "chosen"),
            ("units/client.omg", "units/rules.omg", "policy"),
            ("units/client.omg", "units/rat.omg", "rat"),
        ],
    );
    let program = resolve(ResolutionRequest {
        syntax,
        sources: Some(std::sync::Arc::new(files)),
        top_level_bindings: imports,
        retained_base: None,
    })
    .unwrap();
    let domain = program.domain_definitions.iter().next().unwrap();
    assert_eq!(domain.name.as_str(), "Rat::NonZero");
    let TypeReference::Named { symbol, .. } = &domain.target_type else {
        panic!("expected a nominal carrier");
    };
    let home = |symbol| {
        program
            .symbols
            .symbol_source_span(symbol)
            .unwrap()
            .source_id
    };
    assert_eq!(home(*symbol), rat);
    assert_eq!(home(domain.symbol), rules);
    let checked = program
        .data_definitions
        .iter()
        .find(|data| data.name.as_str() == "Checked")
        .unwrap();
    let [ProofFact::Membership(fact)] = program.proof_facts(checked.requires_facts) else {
        panic!("expected the client's domain membership");
    };
    assert_eq!(fact.domain_symbol, domain.symbol);
}

#[test]
fn proof_fact_membership_rejects_a_domain_competing_with_a_case() {
    let source = r#"
            data Player
                requires self in Player::Valid
            {
                case Valid;
            }
            domain Player::Valid;
            "#;
    let errors = resolve_result(source).expect_err("a domain competing with a case rejects");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::AmbiguousMembership,
                ))
        })
        .unwrap_or_else(|| panic!("expected AmbiguousMembership, got {errors:?}"));
    let span = diagnostic.source_span.expect("membership span").span;
    assert_eq!(&source[span.start..span.end], "Player::Valid");
}

#[test]
fn proof_fact_membership_keeps_a_domain_when_no_case_competes() {
    let program = resolve_source(
        r#"
            data Player
                requires self in Player::Valid
            {
                case Other;
            }
            domain Player::Valid;
            "#,
    );
    let domain = fact_domain(&program);
    assert_eq!(program.symbols.display_path(domain, "::"), "Player::Valid",);
}

#[test]
fn refinement_membership_preserves_every_parent_in_facts_and_expressions() {
    use crate::source_resolved::expression::ExpressionNode;

    let program = resolve_source(
        "data Packet {}
         domain Packet::Open;
         domain Packet::Open::Ready;
         domain Packet::Open::Ready::Verified;
         domain Packet::Checked requires (self in Open :: Ready) || false;",
    );
    let mut domains = program.domain_definitions.iter();
    let open = domains.next().unwrap();
    let ready = domains.next().unwrap();
    let verified = domains.next().unwrap();
    for (child, parent) in [(ready, open), (verified, ready)] {
        let [ProofFact::Membership(fact)] = program.proof_facts(child.facts) else {
            panic!("expected the immediate parent membership");
        };
        assert_eq!(fact.domain_symbol, parent.symbol);
    }
    let selected = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .find_map(|(_, node)| {
            let ExpressionNode::Membership(test) = node else {
                return None;
            };
            assert!(!test.case_symbol.is_valid() && !test.case_type_symbol.is_valid());
            Some(test.domain_symbol)
        });
    assert_eq!(selected, Some(ready.symbol));
}

#[test]
fn refinement_membership_does_not_skip_a_parent_or_guess_a_carrier() {
    for reference in ["Packet::Ready", "Packet::Other::Ready", "Open::Ready"] {
        let program = resolve_source(&format!(
            "data Packet requires self in {reference} {{}}
             data Message {{}}
             domain Packet::Open;
             domain Packet::Open::Ready;
             domain Message::Open;
             domain Message::Open::Ready;"
        ));
        assert!(!fact_domain(&program).is_valid(), "{reference}");
    }
}

#[test]
fn proof_expression_membership_rejects_a_domain_competing_with_a_case() {
    let source = r#"
            data Player
                requires (self in Player::Valid) || false
            {
                case Valid;
            }
            domain Player::Valid;
            "#;
    let errors = resolve_result(source)
        .expect_err("a domain inside a proof expression competing with a case rejects");
    let diagnostic = errors
        .iter()
        .find(|error| {
            error.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::AmbiguousMembership,
                ))
        })
        .unwrap_or_else(|| panic!("expected AmbiguousMembership, got {errors:?}"));
    let span = diagnostic.source_span.expect("membership span").span;
    assert_eq!(&source[span.start..span.end], "Player::Valid");
}

#[test]
fn domain_index_names_resolve_in_their_declared_type_or_const_role() {
    use crate::source_resolved::types::TypeReference;

    let program = resolve_source(
        "data Index {}
         domain<T, Frame, const Index: u64> T::Calibrated<Frame, Index>;
         domain<const Index: u64> u32::At<Index>;",
    );
    assert_eq!(program.domain_definitions.len(), 2);
    for domain in &program.domain_definitions {
        let parameters = program.data_type_parameters(domain.type_parameters);
        let arguments = program.child_type_references(domain.index_arguments);
        let indices = match domain.name.as_str().rsplit("::").next().unwrap() {
            "Calibrated" => &parameters[1..],
            "At" => parameters,
            other => panic!("unexpected domain {other}"),
        };
        assert_eq!(arguments.len(), indices.len());
        for (argument, binder) in arguments.iter().zip(indices) {
            assert!(
                matches!(argument, TypeReference::Named { symbol, .. } if symbol.is_valid() && *symbol == binder.symbol),
                "{argument:?} must select the binder {binder:?}",
            );
        }
    }
}

#[test]
fn a_refinement_supplies_its_own_binders_in_its_parents_declared_roles() {
    use crate::source_resolved::types::TypeReference;

    let source = "data N {} data OnlyAType {}
         domain<Frame, const N: u8> u32::At<Frame, N>;
         domain<Frame, const N: u8> u32::At<Frame, N>::Child<Frame, N>;";
    for (source, valid_const) in [
        (source.to_owned(), true),
        (
            source.replace("At<Frame, N>::Child", "At<Frame, OnlyAType>::Child"),
            false,
        ),
    ] {
        let program = resolve_source(&source);
        let mut domains = program.domain_definitions.iter();
        let parent = domains.next().unwrap();
        let child = domains.next().unwrap();
        let [ProofFact::Membership(fact)] = program.proof_facts(child.facts) else {
            panic!("a refinement has one parent fact");
        };
        assert_eq!(fact.domain_symbol, parent.symbol);
        let child_binders = program.data_type_parameters(child.type_parameters);
        let [
            TypeReference::Named { symbol: frame, .. },
            TypeReference::Named { symbol: index, .. },
        ] = program.child_type_references(fact.domain_arguments)
        else {
            panic!("the parent application takes a type and a const");
        };
        assert_eq!(*frame, child_binders[0].symbol);
        if valid_const {
            assert_eq!(*index, child_binders[1].symbol);
            assert_ne!(
                *index,
                program.data_type_parameters(parent.type_parameters)[1].symbol
            );
        } else {
            assert!(!index.is_valid());
        }
    }
}

#[test]
fn a_domain_application_selects_its_const_in_signatures_and_casts() {
    use crate::source_resolved::expression::ExpressionNode;
    use crate::source_resolved::types::{TypeConstraint, TypeReference};

    let program = resolve_source(
        "data Survey {}
         const Survey::LENGTH: u64 = 7;
         domain<T, const N: u64> T::Scale<N>;
         machine length(value: u32) -> u32 in Scale<Survey::LENGTH> {
             value as +Scale<Survey::LENGTH>
         }",
    );
    let constant = program.const_declarations.iter().next().unwrap().symbol;
    let assert_selected = |arguments| {
        let [TypeReference::Named { symbol, .. }] = program.child_type_references(arguments) else {
            panic!("expected one named index")
        };
        assert_eq!(*symbol, constant);
    };
    let mut constraints = program
        .tables
        .types
        .constraints
        .iter()
        .filter_map(|(_, constraint)| {
            if let TypeConstraint::Domain(domain) = constraint {
                Some(domain.arguments)
            } else {
                None
            }
        });
    assert_selected(
        constraints
            .next()
            .expect("the return type has an indexed domain"),
    );
    let mut casts = program
        .tables
        .bodies
        .expressions
        .iter_expressions()
        .filter_map(|(_, node)| {
            if let ExpressionNode::Cast(cast) = node {
                Some(cast.semantic_domain_arguments)
            } else {
                None
            }
        });
    assert_selected(casts.next().expect("the body adds an indexed domain"));
}

#[test]
fn explicit_domain_application_resolves_to_the_same_declared_type_equation() {
    let source = "
        domain<const Bound: u64> u64::AtMost<Bound> requires self <= Bound;
        machine ordinary<const Bound: u64>() -> u64 { Bound }
        machine capacity<Length, const Capacity: u64>() -> u64
        requires Length == u64::AtMost::<Capacity>
        { Capacity }
    ";
    let definition = |source: &str| {
        let resolved = resolve_source(source);
        let mut equations = resolved.tables.declarations.declared_type_equations.iter();
        let (_, equation) = equations
            .next()
            .expect("the machine declares the type equation");
        assert!(equations.next().is_none());
        assert_eq!(equation.parameter.display_name(), "Length");
        assert!(matches!(
            equation.definition,
            crate::source_resolved::types::TypeReference::Constrained(_)
                | crate::source_resolved::types::TypeReference::Generic(_)
        ));
        equation.definition.display_name()
    };
    assert_eq!(
        definition(source),
        definition(&source.replace("AtMost::<", "AtMost<"))
    );
    let wrong_role = source.replace("Length == u64::AtMost::<", "Length == ordinary::<")
        + "machine use_closed_type() -> u64 { capacity::<u64>() }";
    let rejected = |source: &str| {
        let errors =
            resolve_result(source).expect_err("a machine cannot supply the type constructor");
        errors
            .into_iter()
            .map(|error| error.message)
            .collect::<Vec<_>>()
    };
    let expected = rejected(&wrong_role.replace("ordinary::<", "ordinary<"));
    assert!(!expected.is_empty());
    assert_eq!(rejected(&wrong_role), expected);
}

#[test]
fn a_domain_carrier_forwards_its_const_binder_through_a_type_alias() {
    use crate::source_resolved::types::{TypeConstraint, TypeReference};

    let program = resolve_source(
        r#"
            data Word { bits: u32; }
            domain<const N: u8> Word::Slot<N>;
            data Slotted<const N: u8> = Word in Slot<N>;
            domain<const N: u8> Slotted<N>::Ready<N>;
        "#,
    );
    let alias = program.type_aliases.iter().next().expect("Slotted");
    let domain = program
        .domain_definitions
        .iter()
        .find(|domain| domain.name.as_str() == "Slotted::Ready")
        .expect("Slotted::Ready");
    let binder = program.data_type_parameters(domain.type_parameters)[0].symbol;
    assert!(binder.is_valid());
    assert_ne!(
        binder,
        program.data_type_parameters(alias.type_parameters)[0].symbol
    );

    let TypeReference::AliasUse {
        application,
        expansion,
        ..
    } = &domain.target_type
    else {
        panic!("expected the applied carrier alias");
    };
    let TypeReference::Generic(applied) = application.as_ref() else {
        panic!("expected Slotted<N>");
    };
    let TypeReference::Constrained(expanded) = expansion.as_ref() else {
        panic!("expected Word in Slot<N>");
    };
    let [TypeConstraint::Domain(slot)] = program
        .tables
        .types
        .constraints
        .span_or_empty(expanded.constraints)
    else {
        panic!("expected Slot<N>");
    };
    for arguments in [applied.arguments, slot.arguments] {
        let [TypeReference::Named { symbol, .. }] = program.child_type_references(arguments) else {
            panic!("expected the forwarded const argument");
        };
        assert_eq!(*symbol, binder);
    }
}
