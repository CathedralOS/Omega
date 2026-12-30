// Tests that `operation_place_inputs` retains byte-sequence observations and `TransformContent` parent places.

use super::*;
use abstract_operations::AbstractResult;
use semantic_vocabulary::{OperationId, ScalarType, ValueId};
use terminal_psi::{StructuralAccess, StructuralArgument};

fn argument(number: u64) -> StructuralArgument {
    StructuralArgument {
        place: PlaceId::new(number).unwrap(),
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    }
}

#[test]
fn operation_inputs_retain_all_byte_observations() {
    let result = AbstractResult {
        value: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    };
    let left = terminal_psi::control_flow::ByteSequenceOperand::Whole {
        source: argument(2),
        length: ValueId::new(3).unwrap(),
    };
    let right = terminal_psi::control_flow::ByteSequenceOperand::Whole {
        source: argument(4),
        length: ValueId::new(5).unwrap(),
    };
    let predicate = O::ByteSequencePredicate {
        psi_operation: OperationId::new(1).unwrap(),
        result,
        operand: left.clone(),
        predicate: terminal_psi::ByteSequencePredicate::AsciiOnly,
    };
    assert_eq!(operation_place_inputs(&predicate), vec![argument(2).place]);
    let equal = O::ByteSequenceEqual {
        psi_operation: OperationId::new(2).unwrap(),
        result,
        left,
        right,
    };
    assert_eq!(
        operation_place_inputs(&equal),
        vec![argument(2).place, argument(4).place]
    );
}

#[test]
fn operation_inputs_keep_content_parents_even_when_descriptor_query_selects_source() {
    let result = terminal_psi::StructuralOperationResult {
        place: PlaceId::new(6).unwrap(),
        structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };
    let transform = O::TransformContent {
        psi_operation: OperationId::new(1).unwrap(),
        result,
        source: argument(2),
        parents: vec![argument(3), argument(4)],
        derivations: Vec::new(),
    };
    assert_eq!(
        operation_place_inputs(&transform),
        vec![argument(2).place, argument(3).place, argument(4).place]
    );
}
