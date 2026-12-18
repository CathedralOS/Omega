use super::*;
use build_providers::plans::{ProviderBinding, ServiceMethod};

#[test]
fn exact_native_rows_cannot_replace_the_declared_method_under_the_same_abi() {
    // These are method/ABI coordinates, not an admitted native artifact.
    // Two same-named declarations may share completion but not identity.
    let mut plan = ProviderPlan::default();
    let selected = plan.identities.intern("Boundary::invoke<Selected>");
    let declared = plan.identities.intern("Boundary::invoke(first overload)");
    let other = plan.identities.intern("Boundary::invoke(second overload)");
    let surface = std::sync::Arc::make_mut(&mut plan.schema.declaration);
    surface.methods = [
        "Boundary::invoke(first overload)",
        "Boundary::invoke(second overload)",
    ]
    .map(|identity| ServiceMethod {
        name: "invoke".into(),
        requirement_identity: surface.identities.intern(identity),
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        ..Default::default()
    })
    .to_vec();
    let abi = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "Boundary::invoke(first overload)".into(),
        declaring_application: "Boundary".into(),
        operands: Vec::new(),
    };
    abi.validate().unwrap();
    let mut row = ProviderPlanRow {
        method: "invoke".into(),
        requirement_identity: selected,
        declared_requirement_identity: declared,
        calling_signature: Some(abi.id()),
        requirement_lifetime_partition: Vec::new(),
        admitted_same_stack_bytes: 0,
        binding: ProviderBinding::Syscall { number: 60 },
    };
    assert_eq!(
        require_exact_native_declaration_abi(&plan, &row, &abi),
        Ok(())
    );
    row.declared_requirement_identity = other;
    assert!(plan.schema.declaration.methods.iter().any(|method| {
        plan.schema.identity_text(method.requirement_identity) == plan.identities.text(other)
    }));
    assert_eq!(
        row.calling_signature,
        Some(abi.id()),
        "the retained ABI is unchanged"
    );
    assert_eq!(
        require_exact_native_declaration_abi(&plan, &row, &abi),
        Err("declared method")
    );
    row.declared_requirement_identity = declared;
    let other_abi = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "Boundary::invoke(second overload)".into(),
        ..abi.clone()
    };
    assert_eq!(
        require_exact_native_declaration_abi(&plan, &row, &other_abi),
        Err("signature")
    );
    row.requirement_identity = row.declared_requirement_identity;
    row.calling_signature = None;
    assert_eq!(
        require_exact_native_declaration_abi(&plan, &row, &other_abi),
        Ok(()),
        "ordinary and synthetic direct rows retain their separate custody route"
    );
}

#[test]
fn boundary_identity_index_uses_direct_and_sorted_modes_and_refuses_errors() {
    let mut builder = terminal_psi::TerminalIdentityTable::default().into_builder();
    let req1 = builder.intern("Host::alpha");
    let req2 = builder.intern("Host::beta");
    let req3 = builder.intern("Host::gamma");
    let table = builder.build();

    let b1 = BoundaryMachineId::new(1).unwrap();
    let b2 = BoundaryMachineId::new(2).unwrap();
    let b3 = BoundaryMachineId::new(3).unwrap();
    let b4 = BoundaryMachineId::new(4).unwrap();

    // Strictly ascending input takes zero-alloc Direct mode.
    let sorted_rows = [(b1, req1), (b2, req2), (b3, req3)];
    let direct =
        BoundaryIdentityIndex::build(&sorted_rows, &table, |row| row.0, |row| row.1).unwrap();
    assert!(matches!(direct, BoundaryIdentityIndex::Direct { .. }));
    assert_eq!(direct.get(b1), Some("Host::alpha"));
    assert_eq!(direct.get(b3), Some("Host::gamma"));
    assert_eq!(direct.get(b4), None);

    // Unsorted unique input falls back to Sorted mode with identical lookups.
    let unsorted_rows = [(b3, req3), (b1, req1), (b2, req2)];
    let sorted =
        BoundaryIdentityIndex::build(&unsorted_rows, &table, |row| row.0, |row| row.1).unwrap();
    assert!(matches!(sorted, BoundaryIdentityIndex::Sorted(_)));
    assert_eq!(sorted.get(b1), Some("Host::alpha"));
    assert_eq!(sorted.get(b2), Some("Host::beta"));
    assert_eq!(sorted.get(b4), None);

    // Duplicate boundary ID fails closed.
    let dup_rows = [(b2, req2), (b1, req1), (b2, req3)];
    assert!(BoundaryIdentityIndex::build(&dup_rows, &table, |row| row.0, |row| row.1).is_err());

    // Unresolved identity index fails closed.
    let absent_rows = [(b1, req1)];
    let empty_table = terminal_psi::TerminalIdentityTable::default();
    assert!(
        BoundaryIdentityIndex::build(&absent_rows, &empty_table, |row| row.0, |row| row.1).is_err()
    );
}
