use super::*;
use crate::source_state::TypedTrees;
use crate::source_state::types::TypeReferenceHandle;
use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

#[test]
fn subject_reader_classifies_handoff_defects_and_context_violations() {
    let typed = TypedTrees::default();
    let entry = MachineId::new(1).expect("1 is nonzero");
    let mut program = Program::new(&typed, false);

    assert_eq!(
        program
            .owner(
                entry,
                SymbolHandle::invalid(),
                &[],
                DependencyScope::Product
            )
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .build_entry_context(entry, DependencyScope::Build, &[SymbolHandle::invalid()])
            .unwrap_err()
            .reason,
        Violation
    );
    assert_eq!(
        program
            .selected_declarations(entry, &[SymbolHandle::invalid()])
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .supplied_slots(
                entry,
                &[crate::Supply {
                    slot: SymbolHandle::invalid(),
                    provider: SymbolHandle::invalid(),
                }],
            )
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
    assert_eq!(
        program
            .template_type(
                entry,
                SymbolHandle::invalid(),
                arena::RootRows::from_slice(&[]),
                TypeReferenceHandle::invalid(),
                0,
            )
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
}

#[test]
fn template_type_supports_all_value_atoms_and_classifies_invalid_forms() {
    use crate::source_state::data::{DataProperties, TypeParameter, TypeParameterKind};
    use crate::source_state::machine::GenericConformanceBound;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    let mut symbols = SymbolTableBuilder::new();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let builtins = builtin_type_symbols();
    let base = builtins.len();
    let extras = symbols.insert_children(
        root,
        builtins.into_iter().chain([
            (SymbolKind::Data, SymbolNameRef::Static("Holder")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("V")),
            (SymbolKind::TypeParameter, SymbolNameRef::Static("Impl")),
            (SymbolKind::Machine, SymbolNameRef::Static("NotAType")),
            (SymbolKind::BuiltinType, SymbolNameRef::Static("u")),
        ]),
    );
    let holder_sym = extras.handle_at(base as u32);
    let t_sym = extras.handle_at(base as u32 + 1);
    let n_sym = extras.handle_at(base as u32 + 2);
    let v_sym = extras.handle_at(base as u32 + 3);
    let impl_sym = extras.handle_at(base as u32 + 4);
    let not_a_type_sym = extras.handle_at(base as u32 + 5);
    let u_family_sym = extras.handle_at(base as u32 + 6);

    let mut typed = TypedTrees {
        symbols: symbols.finish(),
        ..Default::default()
    };
    let named = |table: &mut crate::source_state::types::TypeReferenceTable,
                 sym: SymbolHandle,
                 label: &'static str| {
        table.insert(TypeReferenceNode::Named {
            symbol: sym,
            name: Identifier::generated(label),
        })
    };
    let u64_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(64),
        ))
        .unwrap();
    let addr_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Address)
        .unwrap();
    let unbounded_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::UnboundedInteger(
            numerics::integer_carrier::IntegerSign::Unsigned,
        ))
        .unwrap();
    let atomic_u32_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::AtomicU32)
        .unwrap();
    let atomic_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Atomic)
        .unwrap();
    let slice_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Slice)
        .unwrap();
    let int_sym = typed
        .symbols
        .builtin_atom_symbol(BuiltinTypeAtom::Int)
        .unwrap();

    let u64_ref = named(&mut typed.type_reference_table, u64_sym, "u64");
    let addr_ref = named(&mut typed.type_reference_table, addr_sym, "address");
    let unbounded_ref = named(&mut typed.type_reference_table, unbounded_sym, "u");
    let atomic_u32_ref = named(&mut typed.type_reference_table, atomic_u32_sym, "AtomicU32");
    let bare_atomic_ref = named(&mut typed.type_reference_table, atomic_sym, "Atomic");
    let bare_slice_ref = named(&mut typed.type_reference_table, slice_sym, "Slice");
    let int_atom_ref = named(&mut typed.type_reference_table, int_sym, "Int");
    let t_ref = named(&mut typed.type_reference_table, t_sym, "T");
    let v_ref = named(&mut typed.type_reference_table, v_sym, "V");
    let not_a_type_ref = named(&mut typed.type_reference_table, not_a_type_sym, "NotAType");
    let invalid_named_ref = named(
        &mut typed.type_reference_table,
        SymbolHandle::invalid(),
        "Missing",
    );
    let unit_ref = typed.type_reference_table.insert(TypeReferenceNode::Unit);
    let mut atomic_t_args = arena::HandleSpan::empty();
    typed
        .type_reference_table
        .push_type_reference_handle(&mut atomic_t_args, t_ref);
    let atomic_t_ref = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: atomic_sym,
            base_name: Identifier::generated("Atomic"),
            lifetime_arguments: Vec::new(),
            arguments: atomic_t_args,
        });
    let mut width_u64_args = arena::HandleSpan::empty();
    typed
        .type_reference_table
        .push_type_reference_handle(&mut width_u64_args, u64_ref);
    let width_type_arg = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: u_family_sym,
            base_name: Identifier::generated("u"),
            lifetime_arguments: Vec::new(),
            arguments: width_u64_args,
        });
    let mut width_unit_args = arena::HandleSpan::empty();
    typed
        .type_reference_table
        .push_type_reference_handle(&mut width_unit_args, unit_ref);
    let width_unit_arg = typed
        .type_reference_table
        .insert(TypeReferenceNode::Generic {
            base_symbol: u_family_sym,
            base_name: Identifier::generated("u"),
            lifetime_arguments: Vec::new(),
            arguments: width_unit_args,
        });

    let params_span = typed.data_type_parameters.insert_many([
        TypeParameter {
            symbol: t_sym,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        },
        TypeParameter {
            symbol: n_sym,
            name: Identifier::generated("N"),
            kind: TypeParameterKind::Const {
                type_reference: u64_ref,
            },
            bounds: DataProperties::default(),
        },
        TypeParameter {
            symbol: v_sym,
            name: Identifier::generated("V"),
            kind: TypeParameterKind::Value {
                type_reference: u64_ref,
            },
            bounds: DataProperties::default(),
        },
        TypeParameter {
            symbol: impl_sym,
            name: Identifier::generated("Impl"),
            kind: TypeParameterKind::Implementation,
            bounds: DataProperties {
                multiplicity: language_core::Multiplicity::Unrestricted,
            },
        },
    ]);
    let params = typed.data_type_parameters.span_or_empty(params_span);

    let entry = MachineId::new(1).expect("1 is nonzero");
    let mut program = Program::new(&typed, false);

    // Positive twins: Address, UnboundedInteger, AtomicU32, and Atomic<T> form cleanly.
    for valid in [addr_ref, unbounded_ref, atomic_u32_ref, atomic_t_ref] {
        assert!(
            program
                .template_type(entry, holder_sym, params, valid, 0)
                .is_ok(),
            "expected valid template type for {valid:?}"
        );
    }

    // Language-rule violations reject as Violation rather than Unsupported.
    for bad in [
        bare_atomic_ref,
        bare_slice_ref,
        not_a_type_ref,
        unit_ref,
        width_type_arg,
        width_unit_arg,
    ] {
        assert_eq!(
            program
                .template_type(entry, holder_sym, params, bad, 0)
                .unwrap_err()
                .reason,
            Violation,
            "expected Violation for {bad:?}"
        );
    }
    assert_eq!(
        program
            .template_type(entry, holder_sym, params, addr_ref, 65)
            .unwrap_err()
            .reason,
        Violation
    );

    // Broken handoffs reject as ForeignIdentity.
    for defect in [int_atom_ref, invalid_named_ref] {
        assert_eq!(
            program
                .template_type(entry, holder_sym, params, defect, 0)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    // Static const argument rejects runtime value parameter and Unit as Violation.
    let const_formal = TypeParameterKind::Const {
        type_reference: u64_ref,
    };
    assert_eq!(
        program
            .template_static_argument(entry, holder_sym, params, &const_formal, v_ref)
            .unwrap_err()
            .reason,
        Violation
    );
    assert_eq!(
        program
            .template_static_argument(entry, holder_sym, params, &const_formal, unit_ref)
            .unwrap_err()
            .reason,
        Violation
    );
    assert_eq!(
        program
            .template_static_argument(
                entry,
                holder_sym,
                params,
                &TypeParameterKind::Type,
                unit_ref,
            )
            .unwrap_err()
            .reason,
        ForeignIdentity
    );

    // Implementation parameter with [copy] multiplicity rejects as Violation;
    // stray bound with no matching implementation parameter rejects as ForeignIdentity.
    assert_eq!(
        program
            .check_conformance_bounds(entry, holder_sym, params, &[], Unserved::Type)
            .unwrap_err()
            .reason,
        Violation
    );
    let stray = [GenericConformanceBound {
        binder: t_sym,
        binder_name: Identifier::generated("T"),
        trait_symbol: SymbolHandle::invalid(),
        trait_name: Identifier::generated("Missing"),
        arguments: Vec::new(),
        lifetime_arguments: Vec::new(),
    }];
    assert_eq!(
        program
            .check_conformance_bounds(
                entry,
                holder_sym,
                arena::RootRows::from_slice(&[]),
                &stray,
                Unserved::Type,
            )
            .unwrap_err()
            .reason,
        ForeignIdentity
    );
}
