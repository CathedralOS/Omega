use super::*;

#[test]
fn invocation_lifetimes_preserve_shared_captures_and_bind_only_new_occurrences() {
    let mut table = TypeReferenceTable::new();
    let signature = SymbolHandle::from_parts(8, 1);
    let parameters = [
        Identifier::generated("input"),
        Identifier::generated("output"),
    ];
    let captured = LifetimeParameterIdentity {
        declaration: SymbolHandle::from_parts(7, 1),
        ordinal: 3,
    };
    let unbound = LifetimeParameterIdentity::default();
    let original = table.insert(TypeReferenceNode::Generic {
        base_symbol: SymbolHandle::from_parts(9, 1),
        base_name: Identifier::generated("Views"),
        lifetime_arguments: ["input", "unknown", "output", "input", "other"]
            .map(Identifier::generated)
            .into(),
        arguments: HandleSpan::empty(),
    });
    let retained = [captured, unbound, unbound, unbound, unbound];
    table.retain_operand_lifetimes(original, retained).unwrap();
    let first_reference = table.type_reference_count();
    let nested = table.fresh_occurrence(original);
    let borrowed = table.insert(TypeReferenceNode::Reference {
        referee: nested,
        access: ReferenceAccess::Shared,
        lifetime: Some(Identifier::generated("input")),
    });
    let input = LifetimeParameterIdentity {
        declaration: signature,
        ordinal: 0,
    };
    let output = LifetimeParameterIdentity {
        declaration: signature,
        ordinal: 1,
    };
    table.bind_operand_lifetimes_from(first_reference, signature, &parameters);
    assert_eq!(table.operand_lifetimes(original), retained);
    assert_eq!(
        table.operand_lifetimes(nested),
        [captured, unbound, output, input, unbound]
    );
    assert_eq!(table.operand_lifetimes(borrowed), [input]);
    assert!(table.has_resolved_operand_lifetimes(borrowed));
    assert!(!table.has_resolved_operand_lifetimes(nested));

    let rows = table.operand_lifetimes.len();
    table.bind_operand_lifetimes_from(first_reference, signature, &parameters);
    assert_eq!(table.operand_lifetimes.len(), rows);
}

#[test]
fn invocation_lifetimes_skip_invalid_declarations_and_unmatched_tags() {
    let mut table = TypeReferenceTable::new();
    let referee = table.insert(TypeReferenceNode::Unit);
    let borrowed = table.insert(TypeReferenceNode::Reference {
        referee,
        access: ReferenceAccess::Shared,
        lifetime: Some(Identifier::generated("input")),
    });
    table.bind_operand_lifetimes_from(
        0,
        SymbolHandle::invalid(),
        &[Identifier::generated("input")],
    );
    table.bind_operand_lifetimes_from(
        0,
        SymbolHandle::from_parts(7, 1),
        &[Identifier::generated("output")],
    );
    assert!(table.operand_lifetimes(borrowed).is_empty());
    assert!(table.operand_lifetimes.is_empty());
}
