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
