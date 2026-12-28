// Unit tests verifying exact declaration ABI matching, `BoundaryIdentityIndex`,
// and `InstalledCallingIndex` uniqueness across direct and sorted modes.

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

    let boundary_machine_1 = BoundaryMachineId::new(1).unwrap();
    let boundary_machine_2 = BoundaryMachineId::new(2).unwrap();
    let boundary_machine_3 = BoundaryMachineId::new(3).unwrap();
    let boundary_machine_4 = BoundaryMachineId::new(4).unwrap();

    // Strictly ascending input takes zero-alloc Direct mode.
    let sorted_rows = [
        (boundary_machine_1, req1),
        (boundary_machine_2, req2),
        (boundary_machine_3, req3),
    ];
    let direct =
        BoundaryIdentityIndex::build(&sorted_rows, &table, |row| row.0, |row| row.1).unwrap();
    assert!(matches!(direct, BoundaryIdentityIndex::Direct { .. }));
    assert_eq!(direct.get(boundary_machine_1), Some("Host::alpha"));
    assert_eq!(direct.get(boundary_machine_3), Some("Host::gamma"));
    assert_eq!(direct.get(boundary_machine_4), None);

    // Unsorted unique input falls back to Sorted mode with identical lookups.
    let unsorted_rows = [
        (boundary_machine_3, req3),
        (boundary_machine_1, req1),
        (boundary_machine_2, req2),
    ];
    let sorted =
        BoundaryIdentityIndex::build(&unsorted_rows, &table, |row| row.0, |row| row.1).unwrap();
    assert!(matches!(sorted, BoundaryIdentityIndex::Sorted(_)));
    assert_eq!(sorted.get(boundary_machine_1), Some("Host::alpha"));
    assert_eq!(sorted.get(boundary_machine_2), Some("Host::beta"));
    assert_eq!(sorted.get(boundary_machine_4), None);

    // Duplicate boundary ID fails closed.
    let dup_rows = [
        (boundary_machine_2, req2),
        (boundary_machine_1, req1),
        (boundary_machine_2, req3),
    ];
    assert!(BoundaryIdentityIndex::build(&dup_rows, &table, |row| row.0, |row| row.1).is_err());

    // Unresolved identity index fails closed.
    let absent_rows = [(boundary_machine_1, req1)];
    let empty_table = terminal_psi::TerminalIdentityTable::default();
    assert!(
        BoundaryIdentityIndex::build(&absent_rows, &empty_table, |row| row.0, |row| row.1).is_err()
    );
}

#[test]
fn installed_calling_index_direct_and_indexed_modes_enforce_uniqueness() {
    let make_abi = |name: &str| {
        let abi = semantic_vocabulary::CallingAbiIdentity {
            requirement_identity: name.into(),
            declaring_application: "Boundary".into(),
            operands: Vec::new(),
        };
        abi.validate().unwrap();
        abi
    };
    // 12 unsorted rows (> 8 threshold) with one duplicated ABI at "dup".
    let mut rows: Vec<(u32, semantic_vocabulary::CallingAbiIdentity)> = (0u32..10)
        .rev()
        .map(|idx| (idx, make_abi(&format!("Boundary::op_{idx}"))))
        .collect();
    rows.push((100, make_abi("Boundary::dup")));
    rows.push((101, make_abi("Boundary::dup")));

    let direct = InstalledCallingIndex::build(&rows, 1, |row| &row.1);
    assert!(matches!(direct, InstalledCallingIndex::Direct { .. }));
    let indexed = InstalledCallingIndex::build(&rows, 2, |row| &row.1);
    assert!(matches!(indexed, InstalledCallingIndex::Indexed { .. }));

    let target = make_abi("Boundary::op_4");
    let missing = make_abi("Boundary::absent");
    let dup = make_abi("Boundary::dup");
    for index in [&direct, &indexed] {
        assert_eq!(index.unique(&target).map(|row| row.0), Some(4));
        assert!(index.unique(&missing).is_none());
        assert!(index.unique(&dup).is_none());
    }
}
