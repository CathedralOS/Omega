use super::*;
use crate::source_state::type_aliases::TypeAliasApplication;

fn application(
    table: &mut TypeReferenceTable,
    declaration: SymbolHandle,
    argument: TypeReferenceHandle,
) -> TypeReferenceHandle {
    let arguments = table.insert_type_reference_handles([argument]);
    table.insert(TypeReferenceNode::Generic {
        base_symbol: declaration,
        base_name: Identifier::generated("Alias"),
        lifetime_arguments: Vec::new(),
        arguments,
    })
}

fn retain(
    table: &mut TypeReferenceTable,
    instance: TypeReferenceHandle,
    application: TypeReferenceHandle,
    declaration: SymbolHandle,
) {
    let TypeReferenceNode::Generic {
        arguments,
        lifetime_arguments,
        ..
    } = table.type_reference(application)
    else {
        panic!("application");
    };
    let (arguments, lifetime_arguments) = (*arguments, lifetime_arguments.clone());
    table.retain_type_alias_application(TypeAliasApplication {
        instance,
        application,
        declaration,
        arguments,
        lifetime_arguments,
        ..Default::default()
    });
}

#[test]
fn alias_obligations_survive_copy_actual_substitution_and_complete_applied_views() {
    let parameter = SymbolHandle::from_parts(1, 3);
    let receiving_alias = SymbolHandle::from_parts(11, 2);
    let supplied_alias = SymbolHandle::from_parts(12, 4);
    let mut source = TypeReferenceTable::new();
    let input = source.insert(TypeReferenceNode::Named {
        symbol: parameter,
        name: Identifier::generated("T"),
    });
    let written = source.fresh_occurrence(input);
    let original_application = application(&mut source, receiving_alias, input);
    retain(&mut source, written, original_application, receiving_alias);
    let mut program = crate::source_state::TypedTrees::default();
    let tables = &mut *program;
    tables.type_reference_table = source.clone();
    let operand = program.static_operand_from_type_reference(written).unwrap();
    assert_eq!(operand.type_reference, written);
    assert!(operand.path.is_empty());
    let source_tables = crate::source_state::TypedTreeTables {
        type_reference_table: source.clone(),
        ..Default::default()
    };
    let mut copied_tables = crate::source_state::TypedTreeTables::default();
    let copied = copied_tables.copy_type_reference_from(&source_tables, written);
    let mut target = copied_tables.type_reference_table;
    let copied_obligation = target
        .type_alias_applications(copied)
        .next()
        .unwrap()
        .clone();
    assert_eq!(copied_obligation.declaration, receiving_alias);
    let TypeReferenceNode::Generic { arguments, .. } =
        target.type_reference(copied_obligation.application)
    else {
        panic!("copied application");
    };
    assert_eq!(*arguments, copied_obligation.arguments);
    assert!(
        matches!(target.type_reference(target.type_reference_handles(*arguments)[0]), TypeReferenceNode::Named { symbol, .. } if *symbol == parameter)
    );

    let supplied_value = target.insert(TypeReferenceNode::Unit);
    let actual = target.fresh_occurrence(supplied_value);
    let supplied_application = application(&mut target, supplied_alias, supplied_value);
    retain(&mut target, actual, supplied_application, supplied_alias);
    target.substitute_from(copied, actual).unwrap();
    assert_eq!(
        target
            .type_alias_applications(copied)
            .map(|row| row.declaration)
            .collect::<Vec<_>>(),
        [receiving_alias, supplied_alias]
    );
    target.substitute_shared_children(0, parameter, actual);
    let receiving = target
        .type_alias_applications(copied)
        .find(|row| row.declaration == receiving_alias)
        .unwrap();
    assert_eq!(target.type_reference_handles(receiving.arguments), [actual]);

    let applied = target.fresh_occurrence(actual);
    let applied_application = application(&mut target, receiving_alias, actual);
    retain(&mut target, applied, applied_application, receiving_alias);
    let expected = target
        .type_alias_applications(applied)
        .cloned()
        .collect::<Vec<_>>();
    target.substitute_applied_from(copied, applied).unwrap();
    let actual_rows = target
        .type_alias_applications(copied)
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(actual_rows.len(), expected.len());
    for (actual, mut expected) in actual_rows.into_iter().zip(expected) {
        expected.instance = copied;
        assert_eq!(actual, expected);
    }
}

/// The rows a full scan of the arena finds for `instance`, in slot
/// order: what `type_alias_applications` answered before its index.
fn scanned(table: &TypeReferenceTable, instance: TypeReferenceHandle) -> Vec<TypeAliasApplication> {
    table
        .type_alias_applications
        .iter()
        .filter(|(_, row)| row.instance == instance)
        .map(|(_, row)| row.clone())
        .collect()
}

fn assert_index_matches_scan(table: &TypeReferenceTable, instances: &[TypeReferenceHandle]) {
    for instance in instances {
        assert_eq!(
            table
                .type_alias_applications(*instance)
                .cloned()
                .collect::<Vec<_>>(),
            scanned(table, *instance)
        );
    }
}

#[test]
fn indexed_alias_applications_answer_like_a_full_scan_through_every_mutation() {
    let parameter = SymbolHandle::from_parts(1, 3);
    let aliases = [
        SymbolHandle::from_parts(11, 2),
        SymbolHandle::from_parts(12, 4),
    ];
    let mut table = TypeReferenceTable::new();
    let input = table.insert(TypeReferenceNode::Named {
        symbol: parameter,
        name: Identifier::generated("T"),
    });
    let instances = (0..6)
        .map(|_| table.fresh_occurrence(input))
        .collect::<Vec<_>>();
    // Interleave instances so one instance's rows are not adjacent in
    // slot order, and ask between retains so the index is current
    // when each new row arrives.
    for round in 0..3 {
        for (position, instance) in instances.iter().enumerate().rev() {
            let declaration = aliases[(round + position) % aliases.len()];
            let applied = application(&mut table, declaration, input);
            retain(&mut table, *instance, applied, declaration);
            assert_index_matches_scan(&table, &instances);
        }
    }
    // An equal row is not retained twice.
    let first = table
        .type_alias_applications(instances[0])
        .next()
        .unwrap()
        .clone();
    let before = scanned(&table, instances[0]).len();
    table.retain_type_alias_application(first);
    assert_eq!(scanned(&table, instances[0]).len(), before);
    assert_index_matches_scan(&table, &instances);

    // A fresh occurrence copies its source's rows onto itself.
    let copied = table.fresh_occurrence(instances[1]);
    let mut all = instances.clone();
    all.push(copied);
    assert_eq!(
        scanned(&table, copied).len(),
        scanned(&table, instances[1]).len()
    );
    assert_index_matches_scan(&table, &all);

    // Complete applied views rewrite and free rows in place.
    table
        .substitute_applied_from(instances[2], instances[3])
        .unwrap();
    assert_index_matches_scan(&table, &all);
    let unit = table.insert(TypeReferenceNode::Unit);
    table.substitute_applied_from(instances[4], unit).unwrap();
    assert!(scanned(&table, instances[4]).is_empty());
    assert_index_matches_scan(&table, &all);

    // A clone answers alike, and so does a table whose index was
    // dropped, as after reading it back from record storage.
    let cloned = table.clone();
    assert_index_matches_scan(&cloned, &all);
    let mut reread = table.clone();
    reread.alias_applications_by_instance = AliasApplicationIndex::default();
    assert_index_matches_scan(&reread, &all);
    let applied = application(&mut reread, aliases[0], input);
    retain(&mut reread, instances[5], applied, aliases[0]);
    assert_index_matches_scan(&reread, &all);
}
