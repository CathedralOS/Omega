// Unit tests for `structural_scalar_fields::opened_store_contract`: verifies callback field contract changes require a matching checked package receipt.

use super::*;
use semantic_vocabulary::CallableContractId;

#[test]
fn only_the_checked_store_can_change_the_declared_callback_contract() {
    let public = CallableContractId::new(1).unwrap();
    let opened = CallableContractId::new(2).unwrap();
    let crossed = CallableContractId::new(3).unwrap();
    let field = StructuralFieldType::Scalar(ScalarType::Callable(public));
    let receipt = StructuralFieldType::Scalar(ScalarType::Callable(opened));

    assert_eq!(
        opened_store_contract(&field, None, ScalarType::Callable(public)),
        Ok(None)
    );
    assert!(opened_store_contract(&field, None, ScalarType::Callable(opened)).is_err());
    assert_eq!(
        opened_store_contract(&field, Some(&receipt), ScalarType::Callable(opened)),
        Ok(Some(opened))
    );
    assert!(opened_store_contract(&field, Some(&receipt), ScalarType::Callable(crossed)).is_err());
    assert!(
        opened_store_contract(
            &StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE
            )),
            Some(&receipt),
            ScalarType::Callable(opened)
        )
        .is_err()
    );
}
