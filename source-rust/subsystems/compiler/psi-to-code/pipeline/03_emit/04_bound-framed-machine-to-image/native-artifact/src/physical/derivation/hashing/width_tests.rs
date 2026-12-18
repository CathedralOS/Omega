// Unit tests verifying that `hash_scalar_type` preserves fixed-width legacy digest bytes and distinguishes parameterized widths by owner and value.

use super::*;
use semantic_vocabulary::{IntegerType, MachineId, ValueId, WidthParameter};

fn scalar_identity(integer: IntegerType) -> [u8; 32] {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(b"native-scalar-test");
    hash_scalar_type(&mut digest, ScalarType::Integer(integer));
    digest.finish()
}

#[test]
fn native_scalar_hash_preserves_legacy_bytes_and_rigid_width_scope() {
    let fixed = IntegerType::new(IntegerSign::Unsigned, 13).unwrap();
    let mut legacy = crate::digest_encoder::DomainDigestEncoder::new(b"native-scalar-test");
    legacy.raw(&[2, 2, 13, 0, 1]);
    assert_eq!(scalar_identity(fixed), legacy.finish());
    let parameter = |owner, value| {
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(owner).unwrap(),
                value: ValueId::new(value).unwrap(),
            },
        )
    };
    assert_ne!(
        scalar_identity(parameter(1, 2)),
        scalar_identity(parameter(2, 2))
    );
    assert_ne!(
        scalar_identity(parameter(1, 2)),
        scalar_identity(parameter(1, 3))
    );
    assert_ne!(scalar_identity(parameter(1, 2)), scalar_identity(fixed));
}
