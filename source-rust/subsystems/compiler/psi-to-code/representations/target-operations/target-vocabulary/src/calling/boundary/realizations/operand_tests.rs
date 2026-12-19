// Unit tests for `ForeignCallOperands` dispatch-slot indexing and private-callback skipping.

use super::ForeignCallOperands;
use calling_conventions::{ValuePlacement, ValueShape};

#[test]
fn the_table_keeps_its_position_among_semantic_and_private_arguments() {
    let placement = |width| ValuePlacement {
        shape: ValueShape::integer(width, 1),
        locations: Vec::new(),
    };
    let parameters = [placement(1), placement(2), placement(4), placement(8)];
    let dispatch = placement(8);
    let placements = ForeignCallOperands {
        dispatch: Some((2, dispatch.clone())),
        parameters: &parameters,
    };
    assert_eq!(
        placements.iter().collect::<Vec<_>>(),
        [
            &parameters[0],
            &parameters[1],
            &dispatch,
            &parameters[2],
            &parameters[3]
        ]
    );
    assert_eq!(placements.native_ordinal(2), None);
    assert_eq!(placements.native_ordinal(3), Some(2));
    assert_eq!(placements.semantic_positions(&[0, 1, 4]), Some(vec![2, 3]));
    assert!(placements.semantic_positions(&[2]).is_none());
    assert!(placements.semantic_positions(&[0, 0]).is_none());
    assert!(placements.semantic_positions(&[5]).is_none());

    let passed = ForeignCallOperands {
        dispatch: None,
        parameters: &parameters,
    };
    assert_eq!(passed.semantic_positions(&[]), Some(vec![0, 1, 2, 3]));
    assert_eq!(passed.semantic_positions(&[0, 1]), Some(vec![2, 3]));
    assert_eq!(passed.semantic_positions(&[0, 3]), Some(vec![1, 2]));
    assert_eq!(passed.semantic_positions(&[0, 1, 2, 3]), Some(Vec::new()));
    assert!(passed.semantic_positions(&[2, 1]).is_none());
    assert_eq!(passed.native_ordinal(2), Some(2));
}

#[test]
fn floating_control_preservation_elides_canonical_crt_memory_imports_only() {
    use super::{NativeBindingStack, NormalizedForeignCallBinding, NormalizedForeignCallMechanism};
    use calling_conventions::{CallSignature, CallingPolicy};

    let entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::native_for_target(target::TargetProfile::MacosArm64.native_target()),
        &CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
            ],
            result: Some(ValueShape::integer(8, 8)),
        },
    )
    .unwrap()
    .plan()
    .clone();

    let binding_for = |install_name: &[u8], symbol: &[u8]| NormalizedForeignCallBinding {
        boundary_entry_plan: entry_plan.clone(),
        mechanism: NormalizedForeignCallMechanism::BuildImport {
            locator: target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::MachODylibSymbol {
                    install_name: install_name.to_vec(),
                    symbol: symbol.to_vec(),
                },
                target::TargetProfile::MacosArm64,
            )
            .unwrap(),
            stack: NativeBindingStack::Hosted,
            receipt: [1; 32],
            requirement_identity: "test".into(),
        },
    };

    assert!(
        !binding_for(b"/usr/lib/libSystem.B.dylib", b"_memcpy")
            .requires_floating_control_preservation()
    );
    assert!(
        binding_for(b"/usr/lib/libSystem.B.dylib", b"_write")
            .requires_floating_control_preservation()
    );
    assert!(
        binding_for(b"/usr/local/lib/libcustom.dylib", b"_memcpy")
            .requires_floating_control_preservation()
    );
}
