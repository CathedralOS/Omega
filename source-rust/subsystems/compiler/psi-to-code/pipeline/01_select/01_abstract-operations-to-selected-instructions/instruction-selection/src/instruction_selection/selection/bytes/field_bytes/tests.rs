// Unit tests verifying structural access attenuation and widening rejection in `field_bytes::root_type`.

use super::root_type;
use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometry};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use legalized_operations::{LegalizedCallUnitParameter, LegalizedStructuralContract};
use semantic_vocabulary::{BlockId, MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralArgument, StructuralMultiplicity};

#[test]
fn field_storage_access_retains_write_only_attenuation_and_rejects_widening() {
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow, WriteOnlyBorrow};
    let place = PlaceId::new(1).unwrap();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let shape = ValueShape::integer(8, 8);
    let call_plan = evaluate_call_plan(
        CallingPolicy::native_for_target(target::NativeTarget::linux_x64()),
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap();
    let geometry = NativeGeometry::new(&[], target::NativeTarget::linux_x64()).unwrap();
    for (available, requested, expected) in [
        (Owned, MutableBorrow, true),
        (Owned, WriteOnlyBorrow, true),
        (MutableBorrow, WriteOnlyBorrow, true),
        (MutableBorrow, SharedBorrow, true),
        (WriteOnlyBorrow, WriteOnlyBorrow, true),
        (WriteOnlyBorrow, SharedBorrow, false),
        (WriteOnlyBorrow, MutableBorrow, false),
        (SharedBorrow, WriteOnlyBorrow, false),
        (MutableBorrow, Owned, false),
    ] {
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: Vec::new().into(),
                parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                    semantic: terminal_psi::StructuralParameterDeclaration {
                        place,
                        position: 0,
                        structural_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: available,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    },
                    target: target_vocabulary::TargetStructuralParameter {
                        place,
                        structural_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: available,
                        projected_qualifications: Vec::new().into(),
                        shape,
                        placement: call_plan.parameters[0].clone(),
                    },
                }]),
                structural_places: std::sync::Arc::from([]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            entry_block: BlockId::new(1).unwrap(),
            blocks: Vec::new(),
        };
        let source = StructuralArgument {
            place,
            access: requested,
            path: Vec::new().into(),
        };
        assert_eq!(
            root_type(
                &NativeFunction::new(
                    &crate::test_support::fixture_slab(function.clone()),
                    &geometry
                ),
                &source
            ),
            expected.then_some(structural_type),
            "{available:?} -> {requested:?}"
        );
    }
}
