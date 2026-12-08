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
