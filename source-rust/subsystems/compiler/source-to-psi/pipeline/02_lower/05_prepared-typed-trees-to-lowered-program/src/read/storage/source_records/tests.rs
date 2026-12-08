use super::correspondence::correspondence;
use super::*;
use crate::body::{RecordField, ValueType};
use crate::source_state::SourceTypeApplication;
use crate::source_state::data::DataDefinition;
use arena::{Handle, HandleSpan};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};

fn machine() -> MachineId {
    MachineId::new(1).unwrap()
}
fn symbol(raw: u32) -> SymbolHandle {
    SymbolHandle::from_parts(raw, 1)
}

fn application_fixture() -> (
    crate::source_state::TypedTrees,
    DataDefinition,
    TypeReferenceHandle,
    TypeReferenceHandle,
) {
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut declarations = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Storage")),
            (SymbolKind::Module, SymbolNameRef::Static("other")),
        ],
    ));
    let owner = declarations.next().unwrap();
    let other_module = declarations.next().unwrap();
    let other_owner = SymbolTableBuilder::child_handles(builder.insert_children(
        other_module,
        [(SymbolKind::Data, SymbolNameRef::Static("Storage"))],
    ))
    .next()
    .unwrap();
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };
    let data = DataDefinition {
        symbol: owner,
        name: "Storage".into(),
        ..Default::default()
    };
    let reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: data.symbol,
        name: data.name.clone(),
    });
    let other_reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: other_owner,
        name: data.name.clone(),
    });
    typed.push_data_definition(data.clone());
    typed.push_data_definition(DataDefinition {
        symbol: other_owner,
        ..data.clone()
    });
    (typed, data, reference, other_reference)
}

#[test]
fn an_application_retains_its_source_reference_and_proven_empty_bindings() {
    let (typed, data, reference, _) = application_fixture();
    let application = source_application(&typed, &data, reference, machine()).unwrap();
    assert_eq!(application.reference, reference);
    assert!(application.substitutions.is_empty());
}

#[test]
fn missing_wrong_owner_and_unbound_applications_do_not_gain_identities() {
    let (typed, mut data, reference, other) = application_fixture();
    assert!(source_application(&typed, &data, TypeReferenceHandle::invalid(), machine()).is_err());
    let wrong_owner = source_application(&typed, &data, other, machine()).unwrap_err();
    assert_eq!(wrong_owner.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        wrong_owner.detail,
        "record application selects another retained declaration"
    );
    data.type_parameters = HandleSpan::from_parts(Handle::from_parts(1, 1), 1);
    let unbound = source_application(&typed, &data, reference, machine()).unwrap_err();
    assert_eq!(unbound.reason, RefusalReason::Unsupported);
    assert_eq!(
        unbound.detail,
        "type record application with unresolved type binders"
    );
}

fn record_fixture() -> (RecordType, RecordSource) {
    let (_, data, reference, _) = application_fixture();
    let scalar = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    ));
    let declaration = RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: "source-owned-storage".into(),
        shape: crate::StorageShape::Record(vec![
            RecordField {
                id: StructuralFieldId::new(3).unwrap(),
                identity: "first".into(),
                value_type: scalar,
                byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
            },
            RecordField {
                id: StructuralFieldId::new(7).unwrap(),
                identity: "second".into(),
                value_type: scalar,
                byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
            },
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    };
    let source = RecordSource {
        constant_input_owner: None,
        declaration: data.symbol,
        cleanup: None,
        application: Some(SourceTypeApplication {
            reference,
            substitutions: Vec::new(),
            scope: Default::default(),
        }),
        region_owner: SymbolHandle::invalid(),
        fields: vec![symbol(4), symbol(9)],
        cases: Vec::new(),
        erased: Vec::new(),
    };
    (declaration, source)
}

#[test]
fn natural_storage_retains_exact_field_ids_and_source_schema() {
    let (declaration, source) = record_fixture();
    let output = correspondence(
        StructuralTypeId::new(2).unwrap(),
        &declaration,
        &source,
        machine(),
    )
    .unwrap();
    assert_eq!(output.declaration, source.declaration);
    assert_eq!(output.schema, source.declaration);
    assert_eq!(output.storage_identity, declaration.identity);
    assert_eq!(
        output
            .fields
            .iter()
            .map(|f| (f.field.get(), f.declaration, f.schema))
            .collect::<Vec<_>>(),
        vec![(3, symbol(4), symbol(4)), (7, symbol(9), symbol(9))]
    );
}

#[test]
fn export_keeps_an_unnamed_declaration_and_refuses_truncated_field_rosters() {
    let (declaration, mut source) = record_fixture();
    let application = source.application.take();
    let unnamed = correspondence(
        StructuralTypeId::new(2).unwrap(),
        &declaration,
        &source,
        machine(),
    )
    .unwrap();
    assert_eq!(unnamed.declaration, source.declaration);
    assert_eq!(unnamed.application, None);
    source.application = application;
    source.fields.pop();
    assert_eq!(
        correspondence(
            StructuralTypeId::new(2).unwrap(),
            &declaration,
            &source,
            machine()
        )
        .unwrap_err()
        .reason,
        RefusalReason::ForeignIdentity
    );
}
/// Deliberately supplied rows challenge the receiving owner here. The
/// parsed-source controls cover the real producer rather than this fixture.
struct AppliedFixture {
    typed: crate::source_state::TypedTrees,
    template: DataDefinition,
    parameter: SymbolHandle,
    u32_type: TypeReferenceHandle,
    u64_type: TypeReferenceHandle,
}

impl AppliedFixture {
    fn new(bounds: crate::source_state::data::DataProperties) -> Self {
        use crate::source_inputs::SourceMap;
        use crate::source_state::data::{DataField, DataMember, DataVariant, TypeParameter};
        use crate::source_symbols::SymbolTableBuilder;
        use semantic_vocabulary::PackageKeyIdentity;
        use source_admission::SourceOrigin;
        use source_text::{SourceSpan, Span};
        use std::{path::PathBuf, sync::Arc};
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
        let text = "Container T None Some value";
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                PathBuf::from("application.omg"),
                text.into(),
                PathBuf::from("package"),
                PackageKeyIdentity::from_digest([42; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let token = |name: &str| {
            let start = text.find(name).unwrap();
            SymbolNameRef::Source(SourceSpan::new(
                source,
                Span::new(start, start + name.len()),
            ))
        };
        let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut builtins = SymbolTableBuilder::child_handles(
            builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([(SymbolKind::Data, token("Container"))]),
            ),
        )
        .collect::<Vec<_>>();
        let owner = builtins.pop().unwrap();
        let children = SymbolTableBuilder::child_handles(builder.insert_children(
            owner,
            [
                (SymbolKind::TypeParameter, token("T")),
                (SymbolKind::Variant, token("None")),
                (SymbolKind::Variant, token("Some")),
            ],
        ))
        .collect::<Vec<_>>();
        let field = SymbolTableBuilder::child_handles(
            builder.insert_children(children[2], [(SymbolKind::Field, token("value"))]),
        )
        .next()
        .unwrap();
        let mut typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let reference = |typed: &mut crate::source_state::TypedTrees, symbol, name: &str| {
            typed.type_reference_table.insert(TypeReferenceNode::Named {
                symbol,
                name: name.into(),
            })
        };
        let u32_type = reference(
            &mut typed,
            builtins[BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(
                32,
            ))
            .ordinal()],
            "u32",
        );
        let u64_type = reference(&mut typed, builtins[BuiltinTypeAtom::U64.ordinal()], "u64");
        let formal = reference(&mut typed, children[0], "T");
        let parameters = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: children[0],
            name: "T".into(),
            bounds,
            ..Default::default()
        }]);
        let payload = typed.data_payload_fields.insert_many([DataField {
            symbol: field,
            identity: Some(0),
            name: "value".into(),
            type_reference: formal,
            ..Default::default()
        }]);
        let members = typed.data_members.insert_many([
            DataMember::Variant(DataVariant {
                symbol: children[1],
                name: "None".into(),
                identity: Some(0),
                ..Default::default()
            }),
            DataMember::Variant(DataVariant {
                symbol: children[2],
                name: "Some".into(),
                identity: Some(1),
                payload,
                ..Default::default()
            }),
        ]);
        let template = DataDefinition {
            symbol: owner,
            name: "Container".into(),
            type_parameters: parameters,
            members,
            ..Default::default()
        };
        typed.push_data_definition(template.clone());
        Self {
            typed,
            template,
            parameter: children[0],
            u32_type,
            u64_type,
        }
    }

    fn apply(
        &mut self,
        argument: TypeReferenceHandle,
        field_type: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        use crate::source_state::data::DataMember;
        let arguments = self
            .typed
            .type_reference_table
            .insert_type_reference_handles([argument]);
        let reference = self
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: self.template.symbol,
                base_name: "Container".into(),
                lifetime_arguments: Vec::new(),
                arguments,
            });
        let mut members = self.typed.data_members(&self.template).to_vec();
        let DataMember::Variant(case) = &mut members[1] else {
            panic!("Some case");
        };
        let mut payload = self.typed.data_payload_fields(case).to_vec();
        payload[0].type_reference = field_type;
        case.payload = self.typed.data_payload_fields.insert_many(payload);
        let mut selected = self.template.clone();
        selected.type_parameters = HandleSpan::empty();
        selected.generic_instance = Some(reference);
        selected.members = self.typed.data_members.insert_many(members);
        self.typed
            .retain_data_application_definition(reference, selected, true);
        reference
    }
}

#[test]
fn const_applications_share_identity_after_literal_evaluation() {
    use crate::source_state::{data::TypeParameterKind, expression::ExpressionNode};

    let mut fixture = AppliedFixture::new(Default::default());
    fixture.typed.data_type_parameters.mutate_handle(
        fixture.template.type_parameters.start(),
        |parameter| {
            parameter.kind = TypeParameterKind::Const {
                type_reference: fixture.u64_type,
            };
        },
    );
    let crate::source_state::data::DataMember::Variant(case) =
        &fixture.typed.data_members(&fixture.template)[1]
    else {
        panic!("Some case")
    };
    let payload = case.payload.start();
    fixture
        .typed
        .data_payload_fields
        .get_mut(payload)
        .type_reference = fixture.u64_type;
    let literal = fixture
        .typed
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: SymbolHandle::invalid(),
            name: "4".into(),
        });
    let expression = fixture
        .typed
        .expression_table
        .insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(4),
        ));
    let evaluated = fixture
        .typed
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(expression));
    let different = fixture
        .typed
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: SymbolHandle::invalid(),
            name: "5".into(),
        });
    let first = fixture.apply(literal, fixture.u64_type);
    let second = fixture.apply(evaluated, fixture.u64_type);
    let third = fixture.apply(different, fixture.u64_type);
    let application = |reference| {
        source_application(
            &fixture.typed,
            fixture.typed.closed_data_definition(reference).unwrap(),
            reference,
            machine(),
        )
        .unwrap()
    };
    let first_application = application(first);
    let second_application = application(second);
    assert!(same_application(
        &fixture.typed,
        &first_application,
        &second_application
    ));
    assert!(!same_application(
        &fixture.typed,
        &first_application,
        &application(third)
    ));
    let mut program = Program::new(&fixture.typed, false);
    assert_eq!(
        program.record_at(machine(), first).unwrap(),
        program.record_at(machine(), second).unwrap()
    );
    assert_ne!(
        program.record_at(machine(), first).unwrap(),
        program.record_at(machine(), third).unwrap()
    );
}

#[test]
fn nested_record_application_keeps_the_region_owner_at_each_borrow() {
    use crate::source_state::type_identity::LifetimeParameterIdentity;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    let mut fixture = AppliedFixture::new(Default::default());
    let typed = &mut fixture.typed;
    let root = typed.symbols.get(fixture.template.symbol).parent;
    let mut owners = SymbolTableBuilder::child_handles(typed.symbols.append_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Left")),
            (SymbolKind::Data, SymbolNameRef::Static("Right")),
        ],
    ));
    let left = owners.next().unwrap();
    let right = owners.next().unwrap();
    let mut borrow = |owner| {
        typed.push_data_definition(DataDefinition {
            symbol: owner,
            name: typed.symbols.name(owner).into(),
            lifetime_parameters: vec!["value".into()],
            ..Default::default()
        });
        let reference = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: fixture.u32_type,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some("value".into()),
            });
        typed
            .type_reference_table
            .retain_operand_lifetime_owner(reference, owner)
            .unwrap();
        reference
    };
    let first = borrow(left);
    let second = borrow(right);
    fixture
        .typed
        .type_reference_table
        .retain_operand_lifetimes(first, [LifetimeParameterIdentity::default()])
        .unwrap();
    let nested = fixture.apply(first, first);
    let pair = fixture.apply(nested, nested);
    let expected = vec![RetainedRegion::Named(LifetimeParameterIdentity {
        declaration: left,
        ordinal: 0,
    })];
    assert_eq!(
        retained_regions(&fixture.typed, &Default::default(), pair),
        Some(expected)
    );
    let wrong = fixture.apply(first, second);
    let data = fixture.typed.data_application_definition(wrong).unwrap();
    let mut program = Program::new(&fixture.typed, false);
    let semantic = program.semantic_reference(wrong, machine()).unwrap();
    let refusal = program
        .source_record_application(data, wrong, semantic, machine())
        .unwrap_err();
    assert!(
        refusal.detail.contains("substituted member roster"),
        "{refusal:?}"
    );
    // Identical names in different declarations cannot replace each
    // other's binder, even when one is supplied as a resolved witness.
    fixture
        .typed
        .type_reference_table
        .retain_operand_lifetimes(
            first,
            [LifetimeParameterIdentity {
                declaration: right,
                ordinal: 0,
            }],
        )
        .unwrap();
    assert!(retained_regions(&fixture.typed, &Default::default(), first).is_none());
}

#[test]
fn complete_applications_separate_arguments_and_allow_finite_nesting() {
    let mut fixture = AppliedFixture::new(Default::default());
    let first = fixture.apply(fixture.u32_type, fixture.u32_type);
    let second = fixture.apply(fixture.u64_type, fixture.u64_type);
    let nested = fixture.apply(second, second);
    let alias = fixture.apply(fixture.u64_type, fixture.u64_type);
    let mut program = Program::new(&fixture.typed, false);
    let ValueType::Record(first_record, _, _) = program.record_at(machine(), first).unwrap() else {
        panic!("record");
    };
    let ValueType::Record(second_record, _, _) = program.record_at(machine(), second).unwrap()
    else {
        panic!("record");
    };
    let ValueType::Record(nested_record, _, _) = program.record_at(machine(), nested).unwrap()
    else {
        panic!("record");
    };
    assert_ne!(first_record, second_record);
    assert_ne!(nested_record, second_record);
    assert_eq!(
        program.record_at(machine(), alias).unwrap(),
        ValueType::record(second_record)
    );
    let source = program.record_sources.get(second_record).unwrap();
    assert_eq!(source.application.as_ref().unwrap().reference, second);
    assert_eq!(
        source.application.as_ref().unwrap().substitutions,
        [(fixture.parameter, fixture.u64_type)]
    );
    assert_eq!(
        program.records.get(nested_record).unwrap().cases()[1].fields[0].value_type,
        ValueType::record(second_record)
    );
    assert_eq!(
        program
            .source_record_correspondence(machine())
            .unwrap()
            .len(),
        3
    );
}

#[test]
fn a_closed_marker_cannot_authorize_the_wrong_substituted_payload() {
    let mut fixture = AppliedFixture::new(Default::default());
    let wrong = fixture.apply(fixture.u64_type, fixture.u32_type);
    let mut program = Program::new(&fixture.typed, false);
    let refusal = program.record_at(machine(), wrong).unwrap_err();
    assert!(
        refusal.detail.contains("substituted member roster"),
        "{refusal:?}"
    );
    let valid = fixture.apply(fixture.u64_type, fixture.u64_type);
    let original = fixture.typed.closed_data_definition(valid).unwrap().clone();
    let mut forged = original.clone();
    let mut members = fixture.typed.data_members(&forged).to_vec();
    let crate::source_state::data::DataMember::Variant(some) = &mut members[1] else {
        panic!("the retained Some case");
    };
    let replacement = crate::source_symbols::SymbolTableBuilder::child_handles(
        fixture.typed.symbols.append_children(
            some.symbol,
            [(
                symbols::SymbolKind::Field,
                symbols::SymbolNameRef::Static("value"),
            )],
        ),
    )
    .next()
    .unwrap();
    let mut fields = fixture.typed.data_payload_fields(some).to_vec();
    assert_ne!(fields[0].symbol, replacement);
    fields[0].symbol = replacement;
    some.payload = fixture.typed.data_payload_fields.insert_many(fields);
    forged.members = fixture.typed.data_members.insert_many(members);
    fixture
        .typed
        .retain_data_application_definition(valid, forged, true);
    let mut program = Program::new(&fixture.typed, false);
    let refusal = program.record_at(machine(), valid).unwrap_err();
    assert!(
        refusal.detail.contains("substituted member roster"),
        "{refusal:?}"
    );
    let mut false_copy = original;
    false_copy.properties.multiplicity = language_core::Multiplicity::Unrestricted;
    fixture
        .typed
        .retain_data_application_definition(valid, false_copy, true);
    let mut program = Program::new(&fixture.typed, false);
    let refusal = program.record_at(machine(), valid).unwrap_err();
    assert!(
        refusal.detail.contains("storage obligations"),
        "{refusal:?}"
    );
    let unretained_named =
        fixture
            .typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: fixture.u64_type,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some("missing".into()),
            });
    let unretained_application = fixture.apply(unretained_named, unretained_named);
    let mut program = Program::new(&fixture.typed, false);
    let refusal = program
        .record_at(machine(), unretained_application)
        .unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert!(
        refusal
            .detail
            .contains("reference regions are not retained"),
        "{refusal:?}"
    );
    let borrowed = fixture
        .typed
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: fixture.u64_type,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    let reference_application = fixture.apply(borrowed, borrowed);
    let mut program = Program::new(&fixture.typed, false);
    program.elision = crate::read::regions::Elision::Members(SymbolHandle::invalid());
    let refusal = program
        .record_at(machine(), reference_application)
        .unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation,
        "{refusal:?}"
    );
    assert!(
        refusal
            .detail
            .contains("data field that elides a view's lifetime"),
        "{refusal:?}"
    );
    let formal = fixture
        .typed
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol: fixture.parameter,
            name: "T".into(),
        });
    let open = fixture.apply(formal, formal);
    let mut program = Program::new(&fixture.typed, false);
    // An ambient interpretation of T cannot close the source tuple.
    program.scope.push((
        fixture.parameter,
        ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
    ));
    let refusal = program.record_at(machine(), open).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert!(
        refusal
            .detail
            .contains("unresolved argument `T` for parameter `T` of `Container`"),
        "{refusal:?}"
    );
}

#[test]
fn a_closed_record_checks_the_stored_multiplicity_of_its_argument() {
    use language_core::Multiplicity;
    for (bound, accepted) in [
        (Multiplicity::Unrestricted, true),
        (Multiplicity::Linear, false),
    ] {
        let mut fixture = AppliedFixture::new(crate::source_state::data::DataProperties {
            multiplicity: bound,
        });
        let constrained = fixture.apply(fixture.u64_type, fixture.u64_type);
        let mut program = Program::new(&fixture.typed, false);
        let result = program.record_at(machine(), constrained);
        if accepted {
            result.unwrap();
        } else {
            assert!(
                result
                    .unwrap_err()
                    .detail
                    .contains("binder requires `[linear]`")
            );
        }
    }
}

#[test]
fn an_application_cannot_replace_its_declared_predicate() {
    use crate::source_state::{domain::ProofFact, expression::ExpressionNode};
    let mut fixture = AppliedFixture::new(Default::default());
    let reference = fixture.apply(fixture.u64_type, fixture.u64_type);
    let expression = fixture
        .typed
        .expression_table
        .insert(ExpressionNode::Boolean(false));
    let mut forged = fixture
        .typed
        .data_application_definition(reference)
        .unwrap()
        .clone();
    forged.requires_facts = fixture
        .typed
        .proof_facts
        .insert_many([ProofFact::Expression(expression)]);
    fixture
        .typed
        .retain_data_application_definition(reference, forged, true);
    let mut program = Program::new(&fixture.typed, false);
    let refusal = program.record_at(machine(), reference).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refusal.detail,
        "record application changed its declaration's storage obligations"
    );
}

#[test]
fn sampler_and_record_operations_classify_handoff_defects_and_arity_violations() {
    use crate::source_state::SourceTypeScope;
    use crate::source_state::machine::Machine;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::state::State;
    use crate::source_state::static_operand_binding::Stop;
    use crate::source_state::trait_definition::{AppliedTraitScope, Conformance, TraitDefinition};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let mut children = SymbolTableBuilder::child_handles(builder.insert_children(
        root,
        [
            (SymbolKind::Machine, SymbolNameRef::Static("good_sampler")),
            (SymbolKind::Machine, SymbolNameRef::Static("empty_sampler")),
            (SymbolKind::Trait, SymbolNameRef::Static("Ops")),
            (SymbolKind::Conformance, SymbolNameRef::Static("GoodOps")),
            (SymbolKind::Conformance, SymbolNameRef::Static("BrokenOps")),
        ],
    ));
    let good_sampler = children.next().unwrap();
    let empty_sampler = children.next().unwrap();
    let ops_trait = children.next().unwrap();
    let good_ops = children.next().unwrap();
    let broken_ops = children.next().unwrap();
    let good_entry = SymbolTableBuilder::child_handles(builder.insert_children(
        good_sampler,
        [(SymbolKind::State, SymbolNameRef::Static("good_sampler"))],
    ))
    .next()
    .unwrap();
    let mut typed = crate::source_state::TypedTrees {
        symbols: builder.finish(),
        ..Default::default()
    };

    let u32_atom =
        symbols::BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
    let u32_symbol = typed
        .symbols
        .builtin_atom_symbol(u32_atom)
        .unwrap_or(SymbolHandle::invalid());
    let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u32_symbol,
        name: "u32".into(),
    });
    let mut good_machine = Machine {
        symbol: good_sampler,
        name: "good_sampler".into(),
        ..Default::default()
    };
    typed.push_machine_state(
        &mut good_machine,
        State {
            symbol: good_entry,
            name: "good_sampler".into(),
            return_type: u32_ref,
            ..Default::default()
        },
    );
    typed.push_machine(good_machine);
    typed.push_machine(Machine {
        symbol: empty_sampler,
        name: "empty_sampler".into(),
        ..Default::default()
    });

    let required_signature = StateSignature {
        return_type: u32_ref,
        ..Default::default()
    };
    let good_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: good_sampler,
        name: "good_sampler".into(),
    });
    let empty_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: empty_sampler,
        name: "empty_sampler".into(),
    });
    let scope = SourceTypeScope::default();
    // Positive control: a machine with a matching entry state succeeds.
    assert_eq!(
        selected_sampler(&typed, &required_signature, good_ref, &scope).ok(),
        Some(good_sampler)
    );
    // Negative (ForeignIdentity / Malformed): a machine declaration with no entry state.
    assert!(matches!(
        selected_sampler(&typed, &required_signature, empty_ref, &scope),
        Err(SelectedMachine::Malformed(
            "record machine argument without its entry"
        ))
    ));

    let trait_def = TraitDefinition {
        symbol: ops_trait,
        name: "Ops".into(),
        ..Default::default()
    };
    typed.push_trait_definition(trait_def.clone());
    typed.push_conformance(Conformance {
        symbol: good_ops,
        trait_symbol: ops_trait,
        ..Default::default()
    });
    typed.push_conformance(Conformance {
        symbol: broken_ops,
        trait_symbol: SymbolHandle::invalid(),
        ..Default::default()
    });

    let good_ops_generic = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: good_ops,
            base_name: "GoodOps".into(),
            lifetime_arguments: Vec::new(),
            arguments: HandleSpan::empty(),
        });
    let wrong_arity_ops = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: good_ops,
            base_name: "GoodOps".into(),
            lifetime_arguments: vec!["a".into()],
            arguments: HandleSpan::empty(),
        });
    let broken_ops_generic = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: broken_ops,
            base_name: "BrokenOps".into(),
            lifetime_arguments: Vec::new(),
            arguments: HandleSpan::empty(),
        });
    let slice_ref = typed.type_reference_table.insert(TypeReferenceNode::Slice {
        element_type: u32_ref,
    });
    let ops_trait_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: ops_trait,
        name: "Ops".into(),
    });
    let non_conformance_generic = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: ops_trait,
            base_name: "Ops".into(),
            lifetime_arguments: Vec::new(),
            arguments: HandleSpan::empty(),
        });
    let trait_decl = typed.trait_definition_by_symbol(ops_trait).unwrap();
    let required_ops = AppliedTraitScope::new(
        &typed,
        trait_decl,
        crate::source_state::trait_definition::TraitApplicationArguments {
            lexical_owner: ops_trait,
            enclosing_data_applications: &[],
            arguments: &[],
            lifetimes: &[],
        },
    )
    .unwrap();
    let app = |reference| SourceTypeApplication {
        reference,
        substitutions: Vec::new(),
        scope: Default::default(),
    };

    // Positive control: a conformance with matching static arity and schema succeeds.
    assert!(
        check_record_operations(&typed, required_ops.clone(), &scope, &app(good_ops_generic))
            .is_ok()
    );

    // Negative (Violation / Rejected): wrong number of static/lifetime arguments.
    assert!(matches!(
        check_record_operations(&typed, required_ops.clone(), &scope, &app(wrong_arity_ops)),
        Err(Stop::Rejected(reason)) if reason == "record operation argument has wrong number of static arguments"
    ));

    // Negative (ForeignIdentity / Defect): conformance missing its declaring trait schema.
    assert!(matches!(
        check_record_operations(
            &typed,
            required_ops.clone(),
            &scope,
            &app(broken_ops_generic)
        ),
        Err(Stop::Defect(
            "record operation argument lost its complete schema application"
        ))
    ));

    // Negative (Violation / Rejected): non-machine symbol passed as a static machine argument.
    assert!(matches!(
        selected_sampler(&typed, &required_signature, ops_trait_ref, &scope),
        Err(SelectedMachine::Rejected(
            "a static machine argument must name a machine"
        ))
    ));
    // Negative (ForeignIdentity / Malformed): unresolved symbol or missing type reference.
    assert!(matches!(
        selected_sampler(&typed, &required_signature, u32_ref, &scope),
        Err(SelectedMachine::Malformed(
            "record machine argument lost its symbol"
        ))
    ));
    assert!(matches!(
        selected_sampler(
            &typed,
            &required_signature,
            TypeReferenceHandle::invalid(),
            &scope,
        ),
        Err(SelectedMachine::Malformed(_))
    ));
    // Negative (Violation / Rejected): slice type passed for a static record/conformance operand.
    assert!(matches!(
        check_record_operations(&typed, required_ops.clone(), &scope, &app(slice_ref)),
        Err(Stop::Rejected(reason)) if reason == "a static record operand must name a conformance"
    ));
    // Negative (Violation / Rejected): generic non-conformance passed for a conformance operand.
    assert!(matches!(
        check_record_operations(&typed, required_ops, &scope, &app(non_conformance_generic)),
        Err(Stop::Rejected(reason)) if reason == "a static record operand must name a conformance"
    ));
}

#[test]
fn source_application_refuses_unserved_parameter_and_operand_cases_cleanly() {
    use crate::source_state::data::{
        MachineParameterContract, QuotientDefinition, TypeParameter, TypeParameterKind,
    };
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::trait_definition::{Conformance, TraitDefinition};
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use numerics::integer_carrier::FixedInteger;
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    let apply_with_param = |mut typed: crate::source_state::TypedTrees,
                            template_symbol: SymbolHandle,
                            parameter: Option<TypeParameter>,
                            bounds: Vec<crate::source_state::machine::GenericConformanceBound>,
                            argument: Option<TypeReferenceHandle>,
                            quotient: Option<Box<QuotientDefinition>>| {
        let param_span = match parameter {
            Some(param) => typed.data_type_parameters.insert_many([param]),
            None => HandleSpan::empty(),
        };
        let template = DataDefinition {
            symbol: template_symbol,
            name: "Box".into(),
            type_parameters: param_span,
            conformance_bounds: bounds,
            quotient,
            ..Default::default()
        };
        typed.push_data_definition(template.clone());
        let args = match argument {
            Some(arg) => typed
                .type_reference_table
                .insert_type_reference_handles([arg]),
            None => HandleSpan::empty(),
        };
        let app_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: template_symbol,
                base_name: "Box".into(),
                lifetime_arguments: Vec::new(),
                arguments: args,
            });
        let applied = DataDefinition {
            symbol: template_symbol,
            name: "Box".into(),
            generic_instance: Some(app_ref),
            ..Default::default()
        };
        typed.retain_data_application_definition(app_ref, applied.clone(), true);
        source_application(&typed, &applied, app_ref, machine()).unwrap_err()
    };

    // 1. Quotient template (applications.rs:227).
    {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let box_sym = SymbolTableBuilder::child_handles(
            builder.insert_children(root, [(SymbolKind::Data, SymbolNameRef::Static("Box"))]),
        )
        .next()
        .unwrap();
        let typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let refusal = apply_with_param(
            typed,
            box_sym,
            None,
            Vec::new(),
            None,
            Some(Box::new(QuotientDefinition {
                carrier: TypeReferenceHandle::invalid(),
                relation: Vec::new(),
                relation_symbol: SymbolHandle::invalid(),
                relation_arguments: HandleSpan::empty(),
                equivalence: None,
            })),
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record application with unlowered quotient premises"
        );
    }

    // 2. Machine parameter with non-closed machine argument (applications.rs:359)
    //    and static record schema parameter with unbound supplying binder (applications.rs:408).
    {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut kids = SymbolTableBuilder::child_handles(builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("Box")),
                (SymbolKind::Machine, SymbolNameRef::Static("sampler")),
                (SymbolKind::Trait, SymbolNameRef::Static("Ops")),
                (SymbolKind::Data, SymbolNameRef::Static("Carrier")),
                (SymbolKind::Conformance, SymbolNameRef::Static("GoodOps")),
            ]),
        ));
        let handles: Vec<_> = kids.by_ref().collect();
        let box_sym = handles[handles.len() - 5];
        let sampler_sym = handles[handles.len() - 4];
        let ops_trait = handles[handles.len() - 3];
        let carrier_sym = handles[handles.len() - 2];
        let good_ops_sym = handles[handles.len() - 1];
        let u32_sym = handles[BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)).ordinal()];
        let f64_sym = handles[BuiltinTypeAtom::F64.ordinal()];
        let bool_sym = handles[BuiltinTypeAtom::Bool.ordinal()];
        let mut box_kids = SymbolTableBuilder::child_handles(builder.insert_children(
            box_sym,
            [
                (
                    SymbolKind::MachineParameter,
                    SymbolNameRef::Static("sampler"),
                ),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("OPS")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("P")),
                (SymbolKind::ConformanceParameter, SymbolNameRef::Static("I")),
            ],
        ));
        let sampler_param_sym = box_kids.next().unwrap();
        let ops_param_sym = box_kids.next().unwrap();
        let proof_param_sym = box_kids.next().unwrap();
        let impl_param_sym = box_kids.next().unwrap();
        let mut carrier_kids = SymbolTableBuilder::child_handles(builder.insert_children(
            carrier_sym,
            [(SymbolKind::TypeParameter, SymbolNameRef::Static("FW_OPS"))],
        ));
        let fw_ops_sym = carrier_kids.next().unwrap();
        let mut base_typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_ref = base_typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: u32_sym,
                name: "u32".into(),
            });
        let f64_ref = base_typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: f64_sym,
                name: "f64".into(),
            });
        let bool_ref = base_typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: bool_sym,
                name: "bool".into(),
            });
        let ops_trait_ref = base_typed
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: ops_trait,
                name: "Ops".into(),
            });
        base_typed.push_trait_definition(TraitDefinition {
            symbol: ops_trait,
            name: "Ops".into(),
            ..Default::default()
        });
        base_typed.push_conformance(Conformance {
            symbol: good_ops_sym,
            trait_symbol: ops_trait,
            ..Default::default()
        });
        let fw_span = base_typed.data_type_parameters.insert_many([TypeParameter {
            symbol: fw_ops_sym,
            name: "FW_OPS".into(),
            kind: TypeParameterKind::Const {
                type_reference: ops_trait_ref,
            },
            ..Default::default()
        }]);
        base_typed.push_data_definition(DataDefinition {
            symbol: carrier_sym,
            name: "Carrier".into(),
            type_parameters: fw_span,
            ..Default::default()
        });
        let arr_expr = base_typed
            .expression_table
            .insert(ExpressionNode::ArrayLiteral(HandleSpan::empty()));
        let arr_arg = base_typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(arr_expr));

        // 2a: machine parameter with generic machine reference -> SelectedMachine::Unserved (line 359).
        let mut typed = base_typed.clone();
        let generic_machine = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: sampler_sym,
                base_name: "sampler".into(),
                lifetime_arguments: Vec::new(),
                arguments: HandleSpan::empty(),
            });
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: sampler_param_sym,
                name: "sampler".into(),
                kind: TypeParameterKind::Machine {
                    contract: MachineParameterContract::Structural(Box::new(StateSignature {
                        return_type: u32_ref,
                        ..Default::default()
                    })),
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(generic_machine),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert!(
            refusal
                .detail
                .contains("record machine argument that names no closed machine"),
            "{refusal:?}"
        );

        // 2b: static record schema parameter with unbound TypeParameter operand -> Stop::Unserved (line 408).
        let mut typed = base_typed.clone();
        let fw_ops_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: fw_ops_sym,
            name: "FW_OPS".into(),
        });
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: ops_param_sym,
                name: "OPS".into(),
                kind: TypeParameterKind::Const {
                    type_reference: ops_trait_ref,
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(fw_ops_ref),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "record operation argument has an unresolved supplying binder"
        );

        // 2c: integer const parameter with unlowered array-literal const expression (line 467).
        let typed = base_typed.clone();
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: ops_param_sym,
                name: "N".into(),
                kind: TypeParameterKind::Const {
                    type_reference: u32_ref,
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(arr_arg),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record const argument does not inhabit its declared carrier"
        );

        // 2d: unsupported canonical const carrier f64 (line 479).
        let typed = base_typed.clone();
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: ops_param_sym,
                name: "F".into(),
                kind: TypeParameterKind::Const {
                    type_reference: f64_ref,
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(arr_arg),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record const argument with an unsupported canonical carrier"
        );

        // 2e: canonical boolean const carrier with non-canonical const expression (line 538).
        let typed = base_typed.clone();
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: ops_param_sym,
                name: "B".into(),
                kind: TypeParameterKind::Const {
                    type_reference: bool_ref,
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(arr_arg),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record const argument has no canonical value"
        );

        // 2f: Implementation parameter bounded by an applied trait (line 556).
        let typed = base_typed.clone();
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: impl_param_sym,
                name: "I".into(),
                kind: TypeParameterKind::Implementation,
                ..Default::default()
            }),
            vec![crate::source_state::machine::GenericConformanceBound {
                binder: impl_param_sym,
                binder_name: "I".into(),
                trait_symbol: ops_trait,
                trait_name: "Ops".into(),
                lifetime_arguments: Vec::new(),
                arguments: vec![u32_ref],
            }],
            Some(u32_ref),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record application implementation parameter bounded by an applied trait"
        );

        // 2g: Implementation parameter supplied with Generic Conformance -> Unsupported (line 580).
        let mut typed = base_typed.clone();
        let good_ops_generic = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: good_ops_sym,
                base_name: "GoodOps".into(),
                lifetime_arguments: Vec::new(),
                arguments: HandleSpan::empty(),
            });
        let bound = vec![crate::source_state::machine::GenericConformanceBound {
            binder: impl_param_sym,
            binder_name: "I".into(),
            trait_symbol: ops_trait,
            trait_name: "Ops".into(),
            lifetime_arguments: Vec::new(),
            arguments: Vec::new(),
        }];
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: impl_param_sym,
                name: "I".into(),
                kind: TypeParameterKind::Implementation,
                ..Default::default()
            }),
            bound.clone(),
            Some(good_ops_generic),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record application implementation argument is an applied conformance"
        );

        // 2h: Reclassified Generic non-conformance for Implementation parameter -> Violation (line 585).
        let mut typed = base_typed.clone();
        let carrier_generic = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: carrier_sym,
                base_name: "Carrier".into(),
                lifetime_arguments: Vec::new(),
                arguments: HandleSpan::empty(),
            });
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: impl_param_sym,
                name: "I".into(),
                kind: TypeParameterKind::Implementation,
                ..Default::default()
            }),
            bound,
            Some(carrier_generic),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Violation);
        assert_eq!(
            refusal.detail,
            "record implementation argument must name a conformance"
        );

        // 2i: Proof type parameter (line 626).
        let typed = base_typed;
        let refusal = apply_with_param(
            typed,
            box_sym,
            Some(TypeParameter {
                symbol: proof_param_sym,
                name: "P".into(),
                kind: TypeParameterKind::Proof {
                    contract: Box::default(),
                },
                ..Default::default()
            }),
            Vec::new(),
            Some(u32_ref),
            None,
        );
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert_eq!(
            refusal.detail,
            "type record application with unsupported parameter kinds"
        );
    }
}
