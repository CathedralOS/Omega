use typed_trees::data::DataMember;
use typed_trees::types::TypeReferenceNode;

#[test]
fn cleanup_subject_uses_declaration_order_independent_of_machine_arguments() {
    let resolved = crate::resolve_fixture(
        "data Lease<Resource, Owner> dropped by release<Owner, Resource> { value: Resource; owner: Owner; }
         machine release<Owner, Resource>(lease: Lease<Resource, Owner>) {}",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let lease = program.data_definition_by_name_str("Lease").expect("Lease");
    let cleanup = lease.cleanup_selection.expect("Lease cleanup");
    let application = program
        .expression_table
        .static_machine_application(cleanup.application);
    assert_eq!(application.lexical_owner, lease.symbol);
    assert_eq!(
        application.lifetime_binding_declaration,
        application.binding_declaration
    );
    assert!(application.lifetime_bindings.is_empty());
    assert_eq!(
        program.symbols.name(application.binding_declaration),
        "release"
    );
    let types = &program.type_reference_table;
    let TypeReferenceNode::Generic {
        base_symbol,
        arguments,
        ..
    } = types.type_reference(cleanup.subject)
    else {
        panic!("generic cleanup subject");
    };
    assert_eq!(*base_symbol, lease.symbol);
    let [resource, owner] = types.type_reference_handles(*arguments) else {
        panic!("two subject parameters");
    };
    assert_eq!(
        program.symbols.name(types.type_symbol(*resource)),
        "Resource"
    );
    assert_eq!(program.symbols.name(types.type_symbol(*owner)), "Owner");
}

#[test]
fn cleanup_subject_excludes_interleaved_package_witnesses() {
    let resolved = crate::resolve_fixture(
        "data Lease<some Resource, Tag, some Owner, Label> dropped by release<Tag, Label> {
            resource: @Resource; tag: Tag; owner: @Owner; label: Label;
        }
        machine release<Tag, Label>(lease: Lease<Tag, Label>) {}",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let lease = program.data_definition_by_name_str("Lease").unwrap();
    let Some([tag, label]) = program.data_type_parameters(lease).as_array() else {
        panic!("expected only public parameters");
    };
    let Some([resource, owner]) = program
        .data_type_parameters
        .span_or_empty(lease.package_parameters)
        .as_array()
    else {
        panic!("expected both package witnesses");
    };
    assert_eq!([tag.name.as_str(), label.name.as_str()], ["Tag", "Label"]);
    assert_eq!(
        [resource.name.as_str(), owner.name.as_str()],
        ["Resource", "Owner"]
    );
    let types = &program.type_reference_table;
    let subject = lease.cleanup_selection.unwrap().subject;
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(subject) else {
        panic!("expected a generic cleanup subject");
    };
    let [first, second] = types.type_reference_handles(*arguments) else {
        panic!("only the two public parameters belong in the subject");
    };
    assert_eq!(types.type_symbol(*first), tag.symbol);
    assert_eq!(types.type_symbol(*second), label.symbol);
}

#[test]
fn cleanup_binds_explicit_lifetimes_in_authored_order() {
    let resolved = crate::resolve_fixture(
        "data Lease<'storage, 'view> dropped by release<'view, 'storage> { mark: u32; }
         machine release<'first, 'second>(lease: Lease<'second, 'first>) {}",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let lease = program.data_definition_by_name_str("Lease").unwrap();
    let selection = lease.cleanup_selection.unwrap();
    let table = &program.expression_table;
    let application = table.static_machine_application(selection.application);
    assert_eq!(
        program
            .symbols
            .name(application.lifetime_binding_declaration),
        "release"
    );
    let [first, second] = table.static_machine_application_lifetimes(selection.application) else {
        panic!("expected two cleanup lifetime bindings");
    };
    assert_eq!(
        (first.parameter.as_str(), first.argument.as_str()),
        ("first", "view")
    );
    assert_eq!(
        (second.parameter.as_str(), second.argument.as_str()),
        ("second", "storage")
    );
}

#[test]
fn cleanup_lifetime_arguments_must_match_the_selected_machine() {
    let resolved = crate::resolve_fixture(
        "data Guard<'storage> dropped by release<'storage> { mark: u32; }
         machine release(guard: Guard) {}",
    );
    let diagnostic =
        crate::lower_symbol_resolved_trees(&resolved).expect_err("extra cleanup lifetime");
    assert_eq!(
        diagnostic.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::InvalidLifetimeArgument,
        )),
        "{diagnostic:?}"
    );
}

#[test]
fn domain_cleanup_uses_the_carrier_as_its_subject() {
    let resolved = crate::resolve_fixture(
        "data Guard { mark: u32; } domain Guard::Held dropped by unlock; machine unlock(guard: Guard) {}",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let held = program.domain_definitions().first().expect("Held");
    let cleanup = held.cleanup_selection.expect("Held cleanup");
    let application = program
        .expression_table
        .static_machine_application(cleanup.application);
    assert_eq!(application.lexical_owner, held.symbol);
    assert_eq!(
        program.symbols.name(application.binding_declaration),
        "unlock"
    );
    assert_eq!(cleanup.subject, held.target_type);
}

#[test]
fn a_named_layout_closes_only_its_own_data_application() {
    let declarations = r#"
data Word { bits: u64; }
data Other { other: u8; }
trait Layout<T> { machine measure(value: T) -> u64; }
WordLayout satisfies Layout<Word> { machine measure(value: Word) -> u64 { value.bits } }
OtherLayout satisfies Layout<Other> { machine measure(value: Other) -> u64 { 0u64 } }
"#;
    for parameter in ["const Policy: Layout<T>"] {
        let source = format!("{declarations}data Storage<T, {parameter}> {{ value: T; }}");
        for (holder, closed) in [
            (
                "data Holder { storage: Storage<Word, WordLayout>; }".to_owned(),
                true,
            ),
            (
                format!("data Holder<T, {parameter}> {{ field: Storage<T, Policy>; }}"),
                false,
            ),
        ] {
            let resolved = crate::resolve_fixture(&format!("{source}\n{holder}"));
            let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
            let holder = program
                .data_definitions()
                .iter()
                .find(|d| d.name.as_str() == "Holder")
                .unwrap();
            let DataMember::Field(field) = &program.data_members(holder)[0] else {
                panic!("Holder.storage");
            };
            assert_eq!(
                program.data_application_is_closed(field.type_reference),
                closed,
                "{parameter}"
            );
        }
        let resolved = crate::resolve_fixture(&format!(
            "{source}\ndata Holder {{ storage: Storage<Word, OtherLayout>; }}"
        ));
        let error = crate::lower_symbol_resolved_trees(&resolved).expect_err("wrong layout");
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::DataApplicationInvalid,
            )),
            "{}",
            error.message
        );
    }
}

#[test]
fn a_case_payload_can_use_its_enclosing_machine_lifetime() {
    let text = r#"
data Found<'input> { position: u64; bytes: @'input [u8]; }
data Maybe<T> { case Missing; case Present(value: T); }
machine position<'input>(found: Maybe<Found<'input>>) -> u64 {
    transition found {
        Maybe::Present { value } -> value.position,
        Maybe::Missing -> 0u64
    }
}
"#;
    let resolved = crate::resolve_fixture(text);
    crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let unbound = text.replace("Maybe<Found<'input>>", "Maybe<Found<'missing>>");
    let diagnostic = crate::lower_symbol_resolved_trees(&crate::resolve_fixture(&unbound))
        .expect_err("the payload's lifetime must belong to a declaration");
    assert_eq!(
        diagnostic.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::DataApplicationInvalid,
        )),
        "{diagnostic:?}"
    );
}

#[test]
fn a_specialized_member_prepares_its_nested_domain_before_its_outer_coordinate() {
    let text = "
data Word { value: u64; }
domain<T> T::Placed;
domain<T> T::Other;
data Run<P,T> { count: u64; }
domain<P,T> Run<P,T>::Live<P,T>;
data Cells<P,T> = Run<P,T> in Run::Live<P,T>;
data Vec<T> { live: Cells<T in Placed,T>; }
machine pack<T>(live: Cells<T in Placed,T>) -> Vec<T> { Vec { live: live } }
machine carry(live: Cells<Word in Placed,Word>) -> Vec<Word> { pack::<Word>(live) }
machine other(live: Cells<Word in Other,Word>) {}";
    let resolved = crate::resolve_fixture(text);
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let mut placements = Vec::new();
    for applied in program
        .applied_domain_applications
        .iter()
        .filter(|row| row.is_closed)
    {
        if program
            .domain_definition(applied.declaration)
            .unwrap()
            .name
            .as_str()
            != "Run::Live"
        {
            continue;
        }
        let typed_trees::types::TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = program
            .type_reference_table
            .type_reference(applied.arguments[0])
        else {
            continue;
        };
        if program.display_type_reference_with_constraints(*base_type) != "Word" {
            continue;
        }
        let [typed_trees::types::TypeConstraintNode::Domain(placement)] =
            program.type_reference_table.constraints(*constraints)
        else {
            continue;
        };
        let Some([subject]) =
            program.domain_arguments_for_instance(placement.symbol, placement.semantic_id)
        else {
            continue;
        };
        assert_eq!(
            program.normalized_type_identity(*subject),
            program.normalized_type_identity(*base_type),
            "a closed placement on Word must retain Word as the domain's carrier"
        );
        placements.push(placement.semantic_id);
    }
    placements.sort_by_key(|id| id.0);
    placements.dedup();
    assert_eq!(
        placements.len(),
        2,
        "both distinct concrete placements are retained"
    );
    assert_ne!(
        placements[0], placements[1],
        "distinct placement domains keep distinct indices"
    );
}

#[test]
fn an_uninvoked_data_application_carries_its_type_arguments() {
    use typed_trees::expression::ExpressionNode;

    let resolved = crate::resolve_fixture(
        "data Ledger<T> { balance: T; }
         machine inspect(subject: ()) {}
         machine run() { inspect(Ledger::<u32>); }",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let application = program
        .expression_table
        .iter_expressions()
        .find_map(|(_, node)| {
            let ExpressionNode::TypeExpression(reference) = node else {
                return None;
            };
            let TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } = program.type_reference_table.type_reference(*reference)
            else {
                return None;
            };
            (program.symbols.name(*base_symbol) == "Ledger").then_some(*arguments)
        })
        .expect("the data operand retains its complete type application");
    let [actual] = program
        .type_reference_table
        .type_reference_handles(application)
    else {
        panic!("Ledger selects one actual type");
    };
    let selected = program.type_reference_table.type_symbol(*actual);
    assert_eq!(program.symbols.name(selected), "u32");
}

#[test]
fn an_open_static_data_operand_retains_its_callers_field_type() {
    let resolved = crate::resolve_fixture(
        "data Ledger<T> { balance: T; }
         machine inspect<Subject>() -> u32 { 0u32 }
         machine describe<Balance>() -> u32 { inspect::<Ledger<Balance>>() }
         machine main() -> u32 { describe::<u32>() }",
    );
    let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
    let (application, _) = program
        .expression_table
        .static_machine_applications()
        .find(|(_, application)| {
            program
                .machine_by_own_or_state_symbol(application.lexical_owner)
                .is_some_and(|owner| owner.name.as_str() == "describe")
        })
        .expect("the generic helper retains its static application");
    let [subject] = program
        .expression_table
        .static_machine_application_arguments(application)
    else {
        panic!("one selected application");
    };
    let reference = subject.type_reference;
    let TypeReferenceNode::Generic {
        base_symbol,
        arguments,
        ..
    } = program.type_reference_table.type_reference(reference)
    else {
        panic!("a selected Ledger application");
    };
    assert_eq!(program.symbols.name(*base_symbol), "Ledger");
    let [actual] = program
        .type_reference_table
        .type_reference_handles(*arguments)
    else {
        panic!("one actual Ledger argument")
    };
    let parameter = program.type_reference_table.type_symbol(*actual);
    assert_eq!(program.symbols.name(parameter), "Balance");
    let view = program
        .data_application_definition(reference)
        .expect("the open selection retains its applied fields");
    let Some([DataMember::Field(field)]) = program.data_members(view).as_array() else {
        panic!("one field")
    };
    assert_eq!(
        program
            .type_reference_table
            .type_symbol(field.type_reference),
        parameter
    );
    assert!(!program.data_application_is_closed(reference));
}
