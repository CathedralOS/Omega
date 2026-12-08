use super::*;
use crate::source_state::TypedTrees;
use crate::source_symbols::SymbolTableBuilder;
use semantic_vocabulary::ScalarType;
use symbols::{SymbolKind, SymbolNameRef};
use terminal_check_tables::RefusalReason;
use terminal_check_tables::program::Unpositioned;

#[test]
fn malformed_extent_carrier_refuses_as_foreign_identity() {
    let mut symbols = SymbolTableBuilder::new();
    let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("nonzero machine id");

    let empty_record = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "EmptyExtent".to_owned(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        crate::read::places::RecordSource {
            constant_input_owner: None,
            declaration: SymbolHandle::invalid(),
            cleanup: None,
            application: None,
            region_owner: SymbolHandle::invalid(),
            fields: Vec::new(),
            cases: Vec::new(),
            erased: Vec::new(),
        },
    );
    let refused = program
        .extent_geometry_fields(id, empty_record)
        .expect_err("extent missing base/length fields must refuse as ForeignIdentity");
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
}

#[test]
fn build_field_access_reports_foreign_identity_for_missing_geometry_and_overflow() {
    let mut symbols = SymbolTableBuilder::new();
    let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("nonzero machine id");

    let empty_source = || crate::read::places::RecordSource {
        constant_input_owner: None,
        declaration: SymbolHandle::invalid(),
        cleanup: None,
        application: None,
        region_owner: SymbolHandle::invalid(),
        fields: Vec::new(),
        cases: Vec::new(),
        erased: Vec::new(),
    };
    let struct_id = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "Nested".to_owned(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        empty_source(),
    );
    let stable = ObservationDemand::Stable {
        read: true,
        take: false,
        write: false,
        swap: false,
    };
    let missing_geometry = program
        .build_field_access(
            id,
            ValueType::record(struct_id),
            None,
            stable,
            AccessExposure::Exported,
        )
        .expect_err("structural field without schema geometry must refuse as ForeignIdentity");
    assert_eq!(missing_geometry.reason, RefusalReason::ForeignIdentity);

    let u64_scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let u64_record = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "u64".to_owned(),
            shape: StorageShape::PrimitiveScalar {
                scalar_type: u64_scalar,
                qualification: Qualification::NONE,
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        empty_source(),
    );
    let huge_array = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Unrestricted,
            cleanup: None,
            identity: "HugeArray".to_owned(),
            shape: StorageShape::FixedArray {
                element: u64_record,
                qualification: Qualification::NONE,
                length: terminal_psi::ArrayExtent::Literal(u64::MAX),
            },
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        empty_source(),
    );
    let overflow = program
        .build_field_access(
            id,
            ValueType::record(huge_array),
            None,
            stable,
            AccessExposure::Exported,
        )
        .expect_err("overflowing array byte length must refuse as ForeignIdentity");
    assert_eq!(overflow.reason, RefusalReason::ForeignIdentity);
}

#[test]
fn accessor_primitive_wrong_arity_rejects_as_violation() {
    let mut symbols = SymbolTableBuilder::new();
    let _root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("nonzero machine id");
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let u32_scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    );
    let wrong_arity = program
        .accessor_primitive_call(
            id,
            &[],
            crate::source_state::AccessorPrimitive::Read,
            ValueType::plain(u32_scalar),
            &[],
            source,
        )
        .expect_err("wrong argument count on placed accessor primitive must reject");
    assert_eq!(wrong_arity.reason, RefusalReason::Violation);
}

#[test]
fn require_mutable_access_view_place_resolves_captures_and_rejects_non_assignable() {
    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let locals = symbols.insert_children(
        root,
        [
            (SymbolKind::Local, SymbolNameRef::Static("mut_view")),
            (SymbolKind::Local, SymbolNameRef::Static("imm_view")),
        ],
    );
    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let marker =
        typed
            .expression_table
            .insert(crate::source_state::expression::ExpressionNode::Boolean(
                true,
            ));
    let mut_capture = typed.expression_table.insert_match_subject(marker);
    let imm_capture = typed.expression_table.insert_match_subject(marker);
    let missing_capture = typed.expression_table.insert_match_subject(marker);

    let mut program = Program::new(&typed, false);
    let id = MachineId::new(1).expect("nonzero machine id");
    let source = SourceOrigin::Unpositioned(Unpositioned::SpanAbsent);
    let view_record = program.push_record_row(
        RecordType {
            multiplicity: StructuralMultiplicity::Affine,
            cleanup: None,
            identity: "PlacedView".to_owned(),
            shape: StorageShape::Record(Vec::new()),
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        },
        crate::read::places::RecordSource::default(),
    );
    let view_ty = ValueType::record(view_record);
    let slots = [
        crate::read::Slot {
            symbol: locals.handle_at(0),
            value_type: view_ty,
            assignable: true,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: Regions::NONE,
        },
        crate::read::Slot {
            symbol: locals.handle_at(1),
            value_type: view_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: Regions::NONE,
        },
    ];
    let make_expr = |kind| Expression {
        call_context: None,
        kind,
        result: Some(view_ty),
        source,
    };
    program
        .captures
        .push((mut_capture, make_expr(ExpressionKind::Slot(0))));
    program
        .captures
        .push((imm_capture, make_expr(ExpressionKind::Slot(1))));

    // Positive: writing through a captured mutable access view succeeds.
    program
        .require_mutable_access_view_place(
            id,
            &slots,
            &make_expr(ExpressionKind::SavedSubject(mut_capture)),
            ReferenceAccess::Mutable,
            source,
        )
        .expect("captured mutable access view must allow writes");

    // Negative (Violation): writing through a captured immutable access view rejects.
    let immutable = program
        .require_mutable_access_view_place(
            id,
            &slots,
            &make_expr(ExpressionKind::SavedSubject(imm_capture)),
            ReferenceAccess::Mutable,
            source,
        )
        .expect_err("captured immutable access view must reject");
    assert_eq!(immutable.reason, RefusalReason::Violation);

    // Negative (Violation): writing through a non-slot rvalue rejects.
    let rvalue = program
        .require_mutable_access_view_place(
            id,
            &slots,
            &make_expr(ExpressionKind::Zero),
            ReferenceAccess::Mutable,
            source,
        )
        .expect_err("non-local temporary access view must reject as Violation");
    assert_eq!(rvalue.reason, RefusalReason::Violation);

    // Negative (ForeignIdentity): unresolved match capture refuses as ForeignIdentity.
    let missing = program
        .require_mutable_access_view_place(
            id,
            &slots,
            &make_expr(ExpressionKind::SavedSubject(missing_capture)),
            ReferenceAccess::Mutable,
            source,
        )
        .expect_err("missing match capture must refuse as ForeignIdentity");
    assert_eq!(missing.reason, RefusalReason::ForeignIdentity);
}

#[test]
fn build_native_run_placements_separates_malformed_from_unsupported() {
    let mut module = TerminalModule::declarations();
    let identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let missing_schema = StructuralTypeId::new(99).expect("nonzero id");
    assert!(matches!(
        build_native_run_placements(&module, &identities, missing_schema),
        Err(NativeRunError::Malformed(_))
    ));

    let elem_id = StructuralTypeId::new(1).expect("nonzero id");
    let array_id = StructuralTypeId::new(2).expect("nonzero id");
    let record_id = StructuralTypeId::new(3).expect("nonzero id");
    let u8_scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .unwrap(),
    );
    let mut ids = terminal_psi::TerminalIdentityTableBuilder::default();
    let elem_ident = ids.intern("u8");
    let arr_ident = ids.intern("DynArr");
    let rec_ident = ids.intern("DynRec");
    let field_ident = ids.intern("bytes");
    let decl = |id, identity, shape| terminal_psi::StructuralTypeDeclaration {
        declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    module.types.structural_types.push(decl(
        elem_id,
        elem_ident,
        StructuralTypeShape::PrimitiveScalar(u8_scalar),
    ));
    module.types.structural_types.push(decl(
        array_id,
        arr_ident,
        StructuralTypeShape::FixedArray {
            element: elem_id,
            length: ArrayExtent::Application(
                semantic_vocabulary::ScalarApplicationId::new(1).unwrap(),
            ),
        },
    ));
    module.types.structural_types.push(decl(
        record_id,
        rec_ident,
        StructuralTypeShape::Record {
            fields: vec![terminal_psi::StructuralFieldDeclaration {
                declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
                inline_carrier: None,
                id: StructuralFieldId::new(1).unwrap(),
                identity: field_ident,
                relevance: language_core::BindingRelevance::Relevant,
                field_type: terminal_psi::StructuralFieldType::Structural(array_id),
                storage: None,
            }],
            storage: StructuralRecordStorage::Packed,
        },
    ));
    assert!(matches!(
        build_native_run_placements(&module, &ids, record_id),
        Err(NativeRunError::Unsupported(_))
    ));
}
#[test]
fn access_view_and_field_refusal_paths_report_unsupported_cleanly() {
    use crate::body::{RecordType, StorageShape};
    use crate::read::places::RecordSource;
    use crate::source_state::data::DataDefinition;
    use crate::source_state::domain::{
        AccessPlanJudgment, CheckedDomainAccessPlan, CheckedIssuance, DomainAccessPolicy,
        DomainDefinition,
    };
    use crate::source_state::expression::{ExpressionNode, StaticMachineArgument};
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_state::{
        PlanLaidGeometry, PlanLaidLayout, PlanLaidRealizations, PlanLaidTargetLayout,
        SourceTypeApplication,
    };
    use access_admission::AccessPlan;
    use arena::HandleSpan;
    use language_core::{DataSupplyMode, DomainPredicatePresence};
    use numerics::integer_carrier::FixedInteger;
    use schema_reflection::{
        DeclarationDescription, SchemaNode, SchemaNodeHandle, SchemaQueryAuthority, SchemaShape,
        SemanticSchemaGraph,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, SemanticDomainId};
    use symbols::BuiltinTypeAtom;
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::values::RigidType;
    use terminal_psi::{ArrayExtent, StructuralMultiplicity};

    let layout_source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/memory/layout.omg"
    ));
    let layout_pos = layout_source
        .find("LayoutStorage")
        .expect("bundled core layout.omg declares LayoutStorage");
    let fixed_pos = layout_source
        .find("FixedLayout")
        .expect("bundled core layout.omg declares FixedLayout");
    let mut sources = crate::source_inputs::SourceMap::default();
    let layout_src_id = sources
        .add_checked_instance(
            "core/memory/layout.omg".into(),
            layout_source,
            "core".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;

    let mut symbols = SymbolTableBuilder::with_sources(Some(std::sync::Arc::new(sources)));
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let top = symbols.insert_children(
        root,
        crate::source_symbols::builtin_type_symbols()
            .into_iter()
            .chain([
                (
                    SymbolKind::Data,
                    SymbolNameRef::OwnedSource {
                        value: "LayoutStorage",
                        source_span: source_text::SourceSpan::new(
                            layout_src_id,
                            source_text::Span::new(layout_pos, layout_pos + "LayoutStorage".len()),
                        ),
                    },
                ),
                (
                    SymbolKind::Trait,
                    SymbolNameRef::OwnedSource {
                        value: "FixedLayout",
                        source_span: source_text::SourceSpan::new(
                            layout_src_id,
                            source_text::Span::new(fixed_pos, fixed_pos + "FixedLayout".len()),
                        ),
                    },
                ),
                (SymbolKind::Data, SymbolNameRef::Static("Payload")),
                (SymbolKind::Conformance, SymbolNameRef::Static("Pack")),
                (SymbolKind::Domain, SymbolNameRef::Static("ObsA")),
                (SymbolKind::Domain, SymbolNameRef::Static("ObsB")),
            ]),
    );
    let declared = u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap();
    let u64_sym = top.handle_at(
        u32::try_from(BuiltinTypeAtom::Integer(FixedInteger::unsigned(64)).ordinal()).unwrap(),
    );
    let layout_storage_sym = top.handle_at(declared);
    let fixed_layout_sym = top.handle_at(declared + 1);
    let payload_sym = top.handle_at(declared + 2);
    let pack_sym = top.handle_at(declared + 3);
    let obs_a_sym = top.handle_at(declared + 4);
    let obs_b_sym = top.handle_at(declared + 5);
    let param_handles = symbols.insert_children(
        layout_storage_sym,
        [
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("Policy")),
        ],
    );
    let t_sym = param_handles.handle_at(0);
    let param_sym = param_handles.handle_at(1);

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: t_sym,
        name: "T".into(),
    });
    let u64_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: u64_sym,
        name: "u64".into(),
    });
    let pack_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
        symbol: pack_sym,
        name: "Pack".into(),
    });
    let storage_args_span = typed
        .type_reference_table
        .insert_type_reference_handles([u64_ref, pack_ref]);
    let layout_app_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: layout_storage_sym,
            base_name: "LayoutStorage".into(),
            lifetime_arguments: Vec::new(),
            arguments: storage_args_span,
        });
    let storage_params = typed.data_type_parameters.insert_many([
        crate::source_state::data::TypeParameter {
            symbol: t_sym,
            name: "T".into(),
            kind: crate::source_state::data::TypeParameterKind::Type,
            ..Default::default()
        },
        crate::source_state::data::TypeParameter {
            symbol: param_sym,
            name: "Policy".into(),
            kind: crate::source_state::data::TypeParameterKind::Implementation,
            ..Default::default()
        },
    ]);
    typed.push_data_definition(DataDefinition {
        symbol: layout_storage_sym,
        name: "LayoutStorage".into(),
        supply_mode: DataSupplyMode::BoundaryOpaque,
        type_parameters: storage_params,
        conformance_bounds: vec![crate::source_state::machine::GenericConformanceBound {
            binder: param_sym,
            binder_name: "Policy".into(),
            trait_symbol: fixed_layout_sym,
            trait_name: "FixedLayout".into(),
            lifetime_arguments: Vec::new(),
            arguments: vec![t_ref],
        }],
        ..Default::default()
    });
    let obs_demand = ObservationDemand::External {
        read: ExternalRead::Read,
        write: false,
    };
    let atom = BuiltinTypeAtom::U64;
    let schema_decl = DeclarationDescription {
        owner_identity: application_identity::type_identity::compiler_type_name(&atom.identity()),
        identity_is_hermetic: true,
        name: atom.symbol_name().into_owned(),
        shape: SchemaShape::Primitive(atom),
        supply: String::new(),
        multiplicity: "Copy".into(),
        type_parameters: Vec::new(),
        lifetime_parameters: Vec::new(),
        application_identity: Some(application_identity::type_identity::compiler_type_identity(
            &atom.identity(),
        )),
        parameter_references: Vec::new(),
        members: Vec::new(),
        retired_identities: Vec::new(),
    };
    let obs_schema = SemanticSchemaGraph::from_nodes(
        vec![SchemaNode::Invalid, SchemaNode::Declaration(schema_decl)],
        SchemaNodeHandle::from_index(1),
        SchemaQueryAuthority::ForeignScope {
            requester_identity: "access-views-test".into(),
        },
        Vec::new(),
    )
    .expect("valid schema graph");
    let obs_plan = AccessPlan {
        schema: obs_schema,
        issuance: None,
        readers: Vec::new(),
        writers: Vec::new(),
        observations: vec![(
            SchemaNodeHandle::from_index(1),
            Some((obs_demand, AccessExposure::Exported)),
        )],
        reach: Default::default(),
    };
    for (idx, (domain_sym, name)) in [(obs_a_sym, "ObsA"), (obs_b_sym, "ObsB")]
        .into_iter()
        .enumerate()
    {
        typed.push_domain_definition(DomainDefinition {
            symbol: domain_sym,
            name: name.into(),
            subject_name: "Storage".into(),
            subject_symbol: layout_storage_sym,
            type_parameters: HandleSpan::empty(),
            target_type: layout_app_ref,
            index_arguments: Vec::new(),
            is_public: true,
            cleanup_selection: None,
            alias: None,
            classification: None,
            predicate_presence: DomainPredicatePresence::Absent,
            facts: HandleSpan::empty(),
            operators: HandleSpan::empty(),
            semantic_id: SemanticDomainId(u32::try_from(idx + 1).unwrap()),
            semantic_roles: Default::default(),
            content_projections: Vec::new(),
            access_policy: Some(DomainAccessPolicy {
                selection: StaticMachineArgument::default(),
                source_span: Default::default(),
                plan: AccessPlanJudgment::Checked(CheckedDomainAccessPlan {
                    plan_machine: SymbolHandle::invalid(),
                    normalized: obs_plan.clone(),
                    issuance: CheckedIssuance::Unrestricted,
                }),
            }),
        });
    }
    let lit_expr = typed.expression_table.insert(ExpressionNode::Boolean(true));

    let empty_source = || RecordSource {
        constant_input_owner: None,
        declaration: SymbolHandle::invalid(),
        cleanup: None,
        application: None,
        region_owner: SymbolHandle::invalid(),
        fields: Vec::new(),
        cases: Vec::new(),
        erased: Vec::new(),
    };
    fn make_program<'t>(
        typed_ref: &'t TypedTrees,
        layout_app_ref: TypeReferenceHandle,
        layout_storage_sym: SymbolHandle,
    ) -> (Program<'t>, StructuralTypeId) {
        let mut program = Program::new(typed_ref, false);
        let layout_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "LayoutStorage<u64, Pack>".to_owned(),
                shape: StorageShape::Opaque,
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            RecordSource {
                application: Some(SourceTypeApplication {
                    reference: layout_app_ref,
                    substitutions: Vec::new(),
                    scope: Default::default(),
                }),
                declaration: layout_storage_sym,
                constant_input_owner: None,
                cleanup: None,
                region_owner: SymbolHandle::invalid(),
                fields: Vec::new(),
                cases: Vec::new(),
                erased: Vec::new(),
            },
        );
        (program, layout_record)
    }

    let id = MachineId::new(1).expect("nonzero machine id");
    let dom_a = crate::body::DomainInstance {
        declaration: obs_a_sym,
        identity: SemanticDomainId(1),
    };
    let dom_b = crate::body::DomainInstance {
        declaration: obs_b_sym,
        identity: SemanticDomainId(2),
    };
    let storage_args = typed
        .layout_storage_arguments(layout_app_ref)
        .expect("LayoutStorage fixture is recognized");

    // 1. try_placed_access_view with multiple observation-backed policies (line 275).
    {
        let (mut program, layout_record) = make_program(&typed, layout_app_ref, layout_storage_sym);
        let two_domains = crate::body::DomainSet::EMPTY
            .with(dom_a)
            .unwrap()
            .with(dom_b)
            .unwrap();
        let qual = Qualification {
            policy: None,
            domains: two_domains,
        };
        let refusal = program
            .try_placed_access_view(id, ValueType::record(layout_record), qual, Regions::NONE)
            .expect_err("combining two observation-backed access policies refuses");
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert!(
            refusal
                .detail
                .contains("combines multiple observation-backed access policies"),
            "{refusal:?}"
        );

        // 2. build_placed_access_view without an evaluated FixedLayout plan (line 330).
        let refusal = program
            .build_placed_access_view(id, layout_record, storage_args, dom_a)
            .expect_err("missing FixedLayout plan refuses");
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert!(
            refusal
                .detail
                .contains("needs an evaluated FixedLayout plan"),
            "{refusal:?}"
        );

        // 3. unwrap_access_field_shape on non-resident opaque field (line 794)
        //    and rigid type parameter (line 801).
        let opaque_refusal = program
            .unwrap_access_field_shape(id, ValueType::record(layout_record))
            .expect_err("opaque placed field refuses");
        assert_eq!(opaque_refusal.reason, RefusalReason::Unsupported);
        assert!(
            opaque_refusal
                .detail
                .contains("placed field requires fixed resident storage"),
            "{opaque_refusal:?}"
        );

        let rigid_refusal = program
            .unwrap_access_field_shape(id, ValueType::Rigid(RigidType(0)))
            .expect_err("rigid placed field refuses");
        assert_eq!(rigid_refusal.reason, RefusalReason::Unsupported);
        assert!(
            rigid_refusal
                .detail
                .contains("placed access field has a rigid type parameter"),
            "{rigid_refusal:?}"
        );

        // 4. build_field_access: structural non-stable (line 883) and atomic array (line 923).
        let struct_id = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "Nested".to_owned(),
                shape: StorageShape::Record(Vec::new()),
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let ext_struct = program
            .build_field_access(
                id,
                ValueType::record(struct_id),
                Some((8, 4)),
                obs_demand,
                AccessExposure::Exported,
            )
            .expect_err("external structural access refuses");
        assert_eq!(ext_struct.reason, RefusalReason::Unsupported);
        assert!(
            ext_struct
                .detail
                .contains("placed structural value requires stable storage"),
            "{ext_struct:?}"
        );

        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_record = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "u64".to_owned(),
                shape: StorageShape::PrimitiveScalar {
                    scalar_type: u64_scalar,
                    qualification: Qualification::NONE,
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let fixed_array = program.push_record_row(
            RecordType {
                multiplicity: StructuralMultiplicity::Unrestricted,
                cleanup: None,
                identity: "[u64; 2]".to_owned(),
                shape: StorageShape::FixedArray {
                    element: u64_record,
                    qualification: Qualification::NONE,
                    length: ArrayExtent::Literal(2),
                },
                requires: Vec::new(),
                authored_layout: None,
                has_erased_lifetimes: false,
                erased: Vec::new(),
            },
            empty_source(),
        );
        let atomic_arr = program
            .build_field_access(
                id,
                ValueType::record(fixed_array),
                None,
                ObservationDemand::Atomic(Default::default()),
                AccessExposure::Exported,
            )
            .expect_err("atomic array observation refuses");
        assert_eq!(atomic_arr.reason, RefusalReason::Unsupported);
        assert!(
            atomic_arr
                .detail
                .contains("placed atomic region observation is not supported yet"),
            "{atomic_arr:?}"
        );

        // 5. accessor_primitive_call without direct field borrow argument (line 1312).
        let prim_refusal = program
            .accessor_primitive_call(
                id,
                &[],
                crate::source_state::AccessorPrimitive::Read,
                ValueType::Scalar(u64_scalar, Qualification::NONE),
                &[lit_expr],
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            )
            .expect_err("non-borrow primitive argument refuses");
        assert_eq!(prim_refusal.reason, RefusalReason::Unsupported);
        assert!(
            prim_refusal.detail.contains(
                "call placed accessor primitive requires a direct borrow of a placed field"
            ),
            "{prim_refusal:?}"
        );
    }

    // 6. build_placed_access_view with target-dependent differing geometry (line 343).
    {
        let geom_with_size = |size| PlanLaidGeometry {
            validated_layout: crate::source_state::FixedStoragePlan::Record(
                layout_plans::LayoutPlanReport {
                    schema_report_fingerprint: 0,
                    entries: Vec::new(),
                    offsets: None,
                    size: Some(size),
                    align: 4,
                },
            ),
            private_callback_demands: Vec::new(),
        };
        let span = typed.plan_laid_target_layouts.insert_many([
            PlanLaidTargetLayout {
                target: "linux_x86_64".into(),
                geometry: geom_with_size(4),
                ..Default::default()
            },
            PlanLaidTargetLayout {
                target: "linux_arm64".into(),
                geometry: geom_with_size(8),
                ..Default::default()
            },
        ]);
        typed.plan_laid_layouts.push(PlanLaidLayout {
            application: layout_app_ref,
            semantic_type: u64_ref,
            target_inputs: Vec::new(),
            data_name: "Payload".to_string(),
            data_symbol: payload_sym,
            field_symbols: Vec::new(),
            schema_symbol: payload_sym,
            schema_field_symbols: Vec::new(),
            policy_symbol: pack_sym,
            policy_plan_machine_symbol: SymbolHandle::invalid(),
            schema_argument: None,
            realizations: PlanLaidRealizations::TargetInputs(span),
        });
        let (mut program, layout_record) = make_program(&typed, layout_app_ref, layout_storage_sym);
        let refusal = program
            .build_placed_access_view(id, layout_record, storage_args, dom_a)
            .expect_err("target-dependent geometry without selected target refuses");
        assert_eq!(refusal.reason, RefusalReason::Unsupported);
        assert!(
            refusal
                .detail
                .contains("needs target-resolved FixedLayout geometry"),
            "{refusal:?}"
        );
    }
}
