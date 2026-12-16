use super::{
    FixedArrayLength, PolicyShellIndex, SliceViewIndex, TypeConstraintNode, TypeOperandOrigin,
    TypeReferenceNode, TypeReferenceTable,
};
use crate::source_state::name::Identifier;
use crate::source_symbols::SymbolTableBuilder;
use language_core::ReferenceAccess;
use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

#[test]
fn a_type_continuation_shares_retained_rows_and_keeps_metadata_coordinates() {
    let mut original = TypeReferenceTable::new();
    let unit = original.insert(TypeReferenceNode::Unit);
    let mut selected = original.clone();
    assert!(std::ptr::eq(
        original.type_reference(unit),
        selected.type_reference(unit)
    ));
    let added = selected.insert(TypeReferenceNode::Slice { element_type: unit });
    let owner = SymbolHandle::from_arena_index(7);
    selected
        .retain_operand_lifetime_owner(added, owner)
        .unwrap();
    assert_eq!(selected.operand_lifetime_owner(added), owner);
    assert_eq!(
        selected.operand_lifetime_owner(unit),
        SymbolHandle::invalid()
    );
    assert!(!original.contains_type_reference(added));
    assert!(std::ptr::eq(
        original.type_reference(unit),
        selected.type_reference(unit)
    ));
    let mut second = selected.clone();
    let third = second.fresh_occurrence(added);
    assert_eq!(third.arena_index(), 3);
    assert_eq!(second.operand_lifetime_owner(third), owner);
    assert!(std::ptr::eq(
        selected.type_reference(added),
        second.type_reference(added)
    ));
    let handles = second
        .references()
        .map(|(handle, _)| handle)
        .collect::<Vec<_>>();
    assert_eq!(handles, [unit, added, third]);
    assert_eq!(second.references_from(2).count(), 2);
    second.substitute_node(added, TypeReferenceNode::Unit);
    assert!(matches!(
        original.type_reference(unit),
        TypeReferenceNode::Unit
    ));
    assert!(matches!(
        selected.type_reference(added),
        TypeReferenceNode::Slice { .. }
    ));
    assert!(matches!(
        second.type_reference(added),
        TypeReferenceNode::Unit
    ));
    let stale = arena::Handle::from_parts(added.arena_index(), added.generation() + 1);
    assert!(!second.contains_type_reference(stale));
    assert_eq!(
        second.retain_operand_lifetime_owner(stale, owner),
        Err("substituted operand has no registered type row")
    );
}

/*
    A builtin integer atom denotes its carrier and nothing else, so
    its properties come from sign and width, including widths with
    no native scalar representation yet.
*/
#[test]
fn a_builtin_integer_atom_is_its_sign_and_width() {
    use super::PrimitiveType;
    use numeric_literals::LandedIntegerType;
    use numerics::integer_carrier::FixedInteger;

    for (name, carrier, bytes) in [
        ("i8", FixedInteger::signed(8), 1),
        ("i16", FixedInteger::signed(16), 2),
        ("i32", FixedInteger::signed(32), 4),
        ("i64", FixedInteger::signed(64), 8),
        ("u8", FixedInteger::unsigned(8), 1),
        ("u16", FixedInteger::unsigned(16), 2),
        ("u32", FixedInteger::unsigned(32), 4),
        ("u64", FixedInteger::unsigned(64), 8),
    ] {
        let primitive =
            PrimitiveType::from_builtin_atom(symbols::BuiltinTypeAtom::Integer(carrier)).unwrap();
        assert_eq!(primitive, PrimitiveType::Integer(carrier));
        assert_eq!(primitive.name(), name);
        assert_eq!(primitive.fixed_integer(), Some(carrier));
        assert_eq!(primitive.is_signed_integer(), carrier.is_signed());
        assert_eq!(primitive.is_unsigned_integer(), !carrier.is_signed());
        assert_eq!(primitive.scalar_byte_size(), Some(bytes));
        assert_eq!(primitive.integer_bounds(), carrier.bounds_i128());
        assert_eq!(
            primitive.landed_landing(),
            Some(LandedIntegerType::Fixed(carrier))
        );
        assert_eq!(
            PrimitiveType::from_builtin_atom(symbols::BuiltinTypeAtom::Integer(carrier)),
            Some(primitive)
        );
        assert_eq!(
            super::builtin_type_atom(LandedIntegerType::Fixed(carrier)),
            symbols::BuiltinTypeAtom::Integer(carrier)
        );
    }

    /* The address has the unsigned 64-bit range and is not an integer. */
    let address = PrimitiveType::from_builtin_atom(symbols::BuiltinTypeAtom::Address).unwrap();
    assert_eq!(address.fixed_integer(), None);
    assert!(!address.is_integer() && !address.is_unsigned_integer());
    assert_eq!(
        address.integer_bounds(),
        PrimitiveType::U64.integer_bounds()
    );
    assert_eq!(address.landed_landing(), Some(LandedIntegerType::Addr));
    assert_eq!(address.computational_integer(), None);

    /* Every width is a name; `u1` is an integer, never `bool`. */
    for (name, carrier) in [
        ("u13", FixedInteger::unsigned(13)),
        ("i1", FixedInteger::signed(1)),
        ("u1", FixedInteger::unsigned(1)),
        ("u128", FixedInteger::unsigned(128)),
        ("i257", FixedInteger::signed(257)),
    ] {
        let primitive =
            PrimitiveType::from_builtin_atom(symbols::BuiltinTypeAtom::Integer(carrier)).unwrap();
        assert_eq!(primitive, PrimitiveType::Integer(carrier), "{name}");
        assert_ne!(primitive, PrimitiveType::Bool, "{name}");
    }
    /* A width with no native scalar has no byte size to hand out. */
    let odd = PrimitiveType::Integer(FixedInteger::unsigned(13));
    assert_eq!(odd.scalar_byte_size(), None);
    assert_eq!(odd.name(), "u13");
    assert_eq!(odd.integer_bounds(), Some((0, 8191)));
}

#[test]
fn scalar_identity_survives_names_qualifications_and_atomic_wrappers() {
    use super::PrimitiveType;
    use crate::source_symbols::builtin_type_symbols;
    use numerics::integer_carrier::FixedInteger;
    use symbols::{BuiltinTypeAtom, SymbolHandle};

    let mut builder = SymbolTableBuilder::new();
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let children = builder.insert_children(
        root,
        builtin_type_symbols().into_iter().chain([
            (SymbolKind::Data, SymbolNameRef::Static("u32")),
            (
                SymbolKind::Data,
                SymbolNameRef::Static("AtomicU32#AccessField<forged>"),
            ),
        ]),
    );
    let impostors = children
        .handles()
        .skip(symbols::BUILTIN_TYPE_COUNT)
        .collect::<Vec<_>>();
    let mut symbols = builder.finish();
    symbols.install_integer_types([FixedInteger::unsigned(13), FixedInteger::signed(257)]);
    let mut table = TypeReferenceTable::new();
    for atom in [
        BuiltinTypeAtom::Bool,
        BuiltinTypeAtom::F32,
        BuiltinTypeAtom::Address,
        BuiltinTypeAtom::Integer(FixedInteger::unsigned(13)),
        BuiltinTypeAtom::Integer(FixedInteger::signed(257)),
        BuiltinTypeAtom::AtomicBool,
        BuiltinTypeAtom::AtomicU32,
        BuiltinTypeAtom::AtomicU64,
        BuiltinTypeAtom::AtomicU128,
    ] {
        let symbol = symbols.builtin_atom_symbol(atom).unwrap();
        if atom.is_atomic() {
            assert_eq!(PrimitiveType::from_builtin_atom(atom), None);
        }
        let base = table.insert(TypeReferenceNode::Named {
            symbol,
            name: Identifier::generated("display::not_the_carrier"),
        });
        let constraints = table.insert_constraints([TypeConstraintNode::ArithmeticDomain(
            numerics::arithmetic::ArithmeticDomain::Wrapping,
        )]);
        let qualified = table.insert(TypeReferenceNode::Constrained {
            base_type: base,
            constraints,
        });
        assert_eq!(
            table.primitive_type(base, &symbols),
            PrimitiveType::from_builtin_atom(atom)
        );
        assert_eq!(
            table.primitive_type(qualified, &symbols),
            PrimitiveType::from_builtin_atom(atom)
        );
        assert_eq!(table.type_symbol(base), symbol);
        assert_eq!(table.type_symbol(qualified), symbol);
        assert_eq!(
            table.arithmetic_domain(qualified),
            numerics::arithmetic::ArithmeticDomain::Wrapping
        );
        let reference = table.insert(TypeReferenceNode::Reference {
            referee: qualified,
            access: ReferenceAccess::Shared,
            lifetime: None,
        });
        assert_eq!(table.primitive_type(reference, &symbols), None);
        assert_eq!(table.type_symbol(reference), symbol);
    }
    for symbol in impostors.iter().copied().chain([SymbolHandle::invalid()]) {
        for name in ["u32", "AtomicU32", "AtomicU32#AccessField<u32>"] {
            let reference = table.insert(TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated(name),
            });
            assert_eq!(table.primitive_type(reference, &symbols), None, "{name}");
            assert_eq!(table.type_symbol(reference), symbol);
        }
    }
    let mut program = crate::source_state::TypedTrees {
        symbols,
        ..Default::default()
    };
    program.type_reference_table = table;
    for symbol in impostors {
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated("u32"),
            });
        assert_eq!(
            program.type_multiplicity(reference),
            language_core::Multiplicity::Affine
        );
    }
}

#[test]
fn type_operand_origin_survives_copy_and_whole_substitution() {
    let mut source = TypeReferenceTable::new();
    let reference = source.insert(TypeReferenceNode::Unit);
    let origin = TypeOperandOrigin::MachineParameter {
        instance: symbols::SymbolHandle::from_parts(1, 1),
        parameter: symbols::SymbolHandle::from_parts(2, 1),
    };
    source.set_operand_origin(reference, origin.clone());
    let source_tables = crate::source_state::TypedTreeTables {
        type_reference_table: source,
        ..Default::default()
    };
    let mut copied_tables = crate::source_state::TypedTreeTables::default();
    let copied = copied_tables.copy_type_reference_from(&source_tables, reference);
    let mut target = copied_tables.type_reference_table;
    assert_eq!(target.operand_origin(copied), origin);
    let receiving = target.insert(TypeReferenceNode::Unit);
    target.substitute_from(receiving, copied).unwrap();
    assert_eq!(target.operand_origin(receiving), origin);
    let lexical = target.insert(TypeReferenceNode::Unit);
    target.substitute_from(receiving, lexical).unwrap();
    assert_eq!(target.operand_origin(receiving), TypeOperandOrigin::Lexical);
}

#[test]
fn type_operand_origin_changes_retained_input_and_origin_storage_stamp() {
    let mut table = TypeReferenceTable::new();
    let reference = table.insert(TypeReferenceNode::Unit);
    let before = table.clone();
    table.set_operand_origin(
        reference,
        TypeOperandOrigin::MachineParameter {
            instance: symbols::SymbolHandle::from_parts(1, 1),
            parameter: symbols::SymbolHandle::from_parts(2, 1),
        },
    );
    assert_ne!(table, before);
    assert_ne!(
        table.operand_origin(reference),
        before.operand_origin(reference)
    );
    assert_eq!(
        table.type_reference(reference),
        before.type_reference(reference)
    );
}

#[test]
fn arithmetic_rows_preserve_first_match_and_follow_mutation() {
    use numerics::arithmetic::ArithmeticDomain::{Saturating, Trapping, Wrapping};
    let mut builder = SymbolTableBuilder::default();
    let carrier = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("u64"));
    let replacement = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("u32"));
    let mut table = TypeReferenceTable::new();
    macro_rules! found {
        ($carrier:expr => $domain:expr => $expected:expr) => {
            assert_eq!(
                table.find_arithmetic_result_type_reference($carrier, $domain),
                $expected
            );
        };
    }
    let base_type = table.insert(TypeReferenceNode::Named {
        symbol: carrier,
        name: Identifier::from("u64"),
    });
    found!(carrier => Wrapping => None);
    let constraints = table.insert_constraints([TypeConstraintNode::ArithmeticDomain(Wrapping)]);
    let first = table.insert(TypeReferenceNode::Constrained {
        base_type,
        constraints,
    });
    let duplicate = table.insert(TypeReferenceNode::Constrained {
        base_type,
        constraints,
    });
    let before_lookup = table.clone();
    let before_rendering = format!("{table:?}");
    found!(carrier => Wrapping => Some(first));
    assert_eq!(table, before_lookup);
    assert_eq!(format!("{table:?}"), before_rendering);

    table.substitute_node(first, TypeReferenceNode::Unit);
    found!(carrier => Wrapping => Some(duplicate));
    table.set_constraint_at_offset(
        constraints,
        0,
        TypeConstraintNode::ArithmeticDomain(Saturating),
    );
    found!(carrier => Wrapping => None);
    found!(carrier => Saturating => Some(duplicate));
    table.constraints_mut(constraints)[0] = TypeConstraintNode::ArithmeticDomain(Trapping);
    found!(carrier => Saturating => None);
    found!(carrier => Trapping => Some(duplicate));

    table.substitute_node(
        base_type,
        TypeReferenceNode::Named {
            symbol: replacement,
            name: Identifier::from("u32"),
        },
    );
    found!(carrier => Trapping => None);
    found!(replacement => Trapping => Some(duplicate));
    let extra = table.insert_constraints([
        TypeConstraintNode::ArithmeticDomain(Trapping),
        TypeConstraintNode::Domain(crate::source_state::types::DomainConstraint {
            name: Identifier::from("Extra"),
            ..Default::default()
        }),
    ]);
    table.set_constraint_span(duplicate, extra);
    found!(replacement => Trapping => None);
}

#[test]
fn slice_view_index_agrees_with_a_row_scan_through_appends_and_rewrites() {
    let mut builder = SymbolTableBuilder::default();
    let carrier = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("u8"));
    let mut table = TypeReferenceTable::new();
    let element = table.insert(TypeReferenceNode::Named {
        symbol: carrier,
        name: Identifier::from("u8"),
    });
    let other = table.insert(TypeReferenceNode::Unit);
    let scan = |table: &TypeReferenceTable, element| {
        let mut present = [false; 2];
        for (_, access, candidate) in table.slice_view_references() {
            match access {
                _ if candidate != element => {}
                ReferenceAccess::Shared => present[0] = true,
                ReferenceAccess::Mutable => present[1] = true,
                ReferenceAccess::WriteOnly => {}
            }
        }
        present
    };
    macro_rules! agree {
    ($($element:expr => $expected:expr),+) => {
        $(
            assert_eq!(table.slice_view_accesses($element), $expected);
            assert_eq!(scan(&table, $element), $expected);
        )+
    };
}
    agree!(element => [false, false], other => [false, false]);
    let slice = table.insert(TypeReferenceNode::Slice {
        element_type: element,
    });
    table.insert(TypeReferenceNode::Reference {
        referee: slice,
        access: ReferenceAccess::Shared,
        lifetime: None,
    });
    agree!(element => [true, false], other => [false, false]);
    let mutable = table.insert(TypeReferenceNode::Reference {
        referee: slice,
        access: ReferenceAccess::Mutable,
        lifetime: None,
    });
    table.insert(TypeReferenceNode::Reference {
        referee: slice,
        access: ReferenceAccess::WriteOnly,
        lifetime: None,
    });
    agree!(element => [true, true]);

    table.substitute_node(mutable, TypeReferenceNode::Unit);
    agree!(element => [true, false]);
    table.substitute_node(
        slice,
        TypeReferenceNode::Slice {
            element_type: other,
        },
    );
    agree!(element => [false, false], other => [true, false]);

    let mut without_index = table.clone();
    without_index.slice_views = SliceViewIndex::default();
    assert_eq!(table, without_index);
    assert_eq!(format!("{table:?}"), format!("{without_index:?}"));
}

#[test]
fn policy_shell_index_agrees_with_a_row_scan_through_appends_and_rewrites() {
    use numerics::arithmetic::ArithmeticDomain::{self, Saturating, Trapping, Wrapping};
    let mut table = TypeReferenceTable::new();
    let target = table.insert(TypeReferenceNode::Unit);
    let other = table.insert(TypeReferenceNode::Unit);
    let scan = |table: &TypeReferenceTable, target, domain| {
        table.type_references.iter().find_map(|(handle, node)| {
            let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = node
            else {
                return None;
            };
            (*base_type == target
                && matches!(table.constraint_span(*constraints)?,
                [TypeConstraintNode::ArithmeticDomain(retained)] if *retained == domain))
            .then_some(handle)
        })
    };
    macro_rules! agree {
    ($($target:expr, $domain:expr => $expected:expr);+) => {
        $(
            assert_eq!(table.find_policy_qualified_type_reference($target, $domain), $expected);
            assert_eq!(scan(&table, $target, $domain), $expected);
        )+
    };
}
    let shell = |table: &mut TypeReferenceTable, base_type, domain: ArithmeticDomain| {
        let constraints = table.insert_constraints([TypeConstraintNode::ArithmeticDomain(domain)]);
        let handle = table.insert(TypeReferenceNode::Constrained {
            base_type,
            constraints,
        });
        (handle, constraints)
    };
    agree!(target, Wrapping => None; other, Wrapping => None);
    let (first, first_constraints) = shell(&mut table, target, Wrapping);
    agree!(target, Wrapping => Some(first); target, Saturating => None);
    let (repeat, _) = shell(&mut table, target, Wrapping);
    let (saturating, _) = shell(&mut table, target, Saturating);
    let (on_other, _) = shell(&mut table, other, Wrapping);
    agree!(
        target, Wrapping => Some(first);
        target, Saturating => Some(saturating);
        other, Wrapping => Some(on_other)
    );

    table.set_constraint_at_offset(
        first_constraints,
        0,
        TypeConstraintNode::ArithmeticDomain(Trapping),
    );
    agree!(target, Wrapping => Some(repeat); target, Trapping => Some(first));
    table.substitute_node(on_other, TypeReferenceNode::Unit);
    agree!(other, Wrapping => None; target, Trapping => Some(first));

    let mut without_index = table.clone();
    without_index.policy_shells = PolicyShellIndex::default();
    assert_eq!(table, without_index);
    assert_eq!(format!("{table:?}"), format!("{without_index:?}"));
}

#[test]
fn collection_result_views_are_added_once_per_element() {
    let mut builder = SymbolTableBuilder::default();
    let carrier = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("u8"));
    let symbols = builder.finish();
    let mut table = TypeReferenceTable::new();
    let element = table.insert(TypeReferenceNode::Named {
        symbol: carrier,
        name: Identifier::from("u8"),
    });
    let array = table.insert(TypeReferenceNode::FixedArray {
        element_type: element,
        length: FixedArrayLength::Literal(4),
    });
    table.retain_collection_result_types(&symbols, array);
    assert_eq!(table.slice_view_accesses(element), [true, true]);
    let rows = table.type_reference_count();
    table.retain_collection_result_types(&symbols, array);
    assert_eq!(table.type_reference_count(), rows);
}

#[test]
fn instantiation_rebuilds_only_rows_that_name_a_binder() {
    let mut builder = SymbolTableBuilder::default();
    let binder = builder.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("T"));
    let item = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("Item"));
    let other = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("Other"));
    let mut table = TypeReferenceTable::new();
    let formal = table.insert(TypeReferenceNode::Named {
        symbol: binder,
        name: Identifier::from("T"),
    });
    let authored = TypeReferenceNode::Reference {
        referee: formal,
        access: ReferenceAccess::Shared,
        lifetime: None,
    };
    let borrowed = table.insert(authored.clone());
    let unrelated = table.insert(TypeReferenceNode::Named {
        symbol: other,
        name: Identifier::from("Other"),
    });
    let actual = table.insert(TypeReferenceNode::Named {
        symbol: item,
        name: Identifier::from("Item"),
    });
    let substitutions = [(binder, actual)];

    let instantiated = table
        .instantiate(borrowed, &substitutions, &Default::default())
        .expect("a reference to the binder instantiates");
    assert_ne!(instantiated, borrowed);
    assert_eq!(
        table.type_reference(instantiated),
        &TypeReferenceNode::Reference {
            referee: actual,
            access: ReferenceAccess::Shared,
            lifetime: None,
        }
    );
    assert_eq!(table.type_reference(borrowed), &authored);
    assert_eq!(
        table.instantiate(unrelated, &substitutions, &Default::default()),
        Ok(unrelated)
    );
    assert_eq!(
        table.instantiate(formal, &substitutions, &Default::default()),
        Ok(actual)
    );
}

#[test]
fn instantiation_forwards_the_selected_array_extent_binder() {
    let mut builder = SymbolTableBuilder::default();
    let binder = builder.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("N"));
    let forwarded = builder.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("M"));
    let element = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("Item"));
    let mut table = TypeReferenceTable::new();
    let element = table.insert(TypeReferenceNode::Named {
        symbol: element,
        name: Identifier::from("Item"),
    });
    let argument = table.insert(TypeReferenceNode::Named {
        symbol: forwarded,
        name: Identifier::from("M"),
    });
    let authored = TypeReferenceNode::FixedArray {
        element_type: element,
        length: FixedArrayLength::ConstParameter {
            symbol: binder,
            name: Identifier::from("N"),
        },
    };
    let array = table.insert(authored.clone());
    let applied = table
        .instantiate(array, &[(binder, argument)], &Default::default())
        .unwrap();
    assert_eq!(
        table.type_reference(applied),
        &TypeReferenceNode::FixedArray {
            element_type: element,
            length: FixedArrayLength::ConstParameter {
                symbol: forwarded,
                name: Identifier::from("M"),
            },
        }
    );
    assert_eq!(table.type_reference(array), &authored);
}

#[test]
fn instantiation_applies_the_substitution_to_domain_arguments() {
    let mut builder = SymbolTableBuilder::default();
    let binder = builder.insert_root(SymbolKind::TypeParameter, SymbolNameRef::Static("T"));
    let item = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("Item"));
    let carrier = builder.insert_root(SymbolKind::Data, SymbolNameRef::Static("Carrier"));
    let mut table = TypeReferenceTable::new();
    let mut named = |symbol, name: &'static str| {
        table.insert(TypeReferenceNode::Named {
            symbol,
            name: Identifier::from(name),
        })
    };
    let formal = named(binder, "T");
    let actual = named(item, "Item");
    let carrier = named(carrier, "Carrier");
    let constrained = |table: &mut TypeReferenceTable, argument| {
        let constraints = table.insert_constraints([
            TypeConstraintNode::Domain(crate::source_state::types::DomainConstraint {
                name: Identifier::from("Plain"),
                ..Default::default()
            }),
            TypeConstraintNode::Domain(crate::source_state::types::DomainConstraint {
                name: Identifier::from("Live"),
                arguments: vec![argument, carrier],
                ..Default::default()
            }),
        ]);
        let reference = table.insert(TypeReferenceNode::Constrained {
            base_type: carrier,
            constraints,
        });
        (reference, constraints)
    };
    let substitutions = [(binder, actual)];

    let (open, authored) = constrained(&mut table, formal);
    let applied = table
        .instantiate(open, &substitutions, &Default::default())
        .expect("a domain argument naming the binder instantiates");
    assert_ne!(applied, open);
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = table.type_reference(applied).clone()
    else {
        panic!("the applied type keeps its constraint")
    };
    assert_eq!(base_type, carrier);
    let domain_arguments = |table: &TypeReferenceTable, span| {
        let [
            TypeConstraintNode::Domain(_),
            TypeConstraintNode::Domain(domain),
        ] = table.constraints(span)
        else {
            panic!("both constraints stay in their authored order")
        };
        domain.arguments.clone()
    };
    assert_eq!(domain_arguments(&table, constraints), [actual, carrier]);
    // The template keeps the arguments it was written with.
    assert_eq!(domain_arguments(&table, authored), [formal, carrier]);

    // A constraint that names no binder is the same row afterwards.
    let (closed, _) = constrained(&mut table, actual);
    assert_eq!(
        table.instantiate(closed, &substitutions, &Default::default()),
        Ok(closed)
    );

    // A negative extent inside a domain argument refuses the application.
    let negative_extent = table.insert(TypeReferenceNode::Named {
        symbol: SymbolHandle::invalid(),
        name: Identifier::from("-1"),
    });
    let array = table.insert(TypeReferenceNode::FixedArray {
        element_type: actual,
        length: FixedArrayLength::ConstParameter {
            symbol: binder,
            name: Identifier::from("T"),
        },
    });
    let (unsubstitutable, _) = constrained(&mut table, array);
    assert_eq!(
        table.instantiate(
            unsubstitutable,
            &[(binder, negative_extent)],
            &Default::default()
        ),
        Err("an applied array length is not a closed nonnegative integer")
    );
}
