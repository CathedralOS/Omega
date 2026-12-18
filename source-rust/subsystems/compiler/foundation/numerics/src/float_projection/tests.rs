// Support test module for `numerics::float_projection`: verifies format-exact
// projection rules, closed source identities, sign preservation, and NaN payload erasure.

use super::{FLOAT_PROJECTION_CATALOG_VERSION, FloatMeaning, FloatProjectionOperation};

#[test]
fn projection_rows_are_format_exact() {
    assert_eq!(
        FloatProjectionOperation::Meaning32
            .contract_identity()
            .format,
        32
    );
    assert_eq!(
        FloatProjectionOperation::Meaning64
            .contract_identity()
            .format,
        64
    );
    assert!(
        FloatProjectionOperation::Meaning32
            .project_f64(1.0)
            .is_none()
    );
    assert!(
        FloatProjectionOperation::Meaning64
            .project_f32(1.0)
            .is_none()
    );
}

#[test]
fn source_identities_are_exact_and_closed() {
    for operation in [
        FloatProjectionOperation::Meaning32,
        FloatProjectionOperation::Meaning64,
    ] {
        assert_eq!(
            FloatProjectionOperation::from_source_identity(
                operation.source_namespace(),
                operation.source_name(),
            ),
            Some(operation),
        );
    }
    assert_eq!(
        FloatProjectionOperation::from_source_identity("Other", "meaning32"),
        None,
    );
    assert_eq!(
        FloatProjectionOperation::from_source_identity("Float", "meaning"),
        None,
    );
    assert_ne!(
        FloatProjectionOperation::Meaning32.contract_identity(),
        FloatProjectionOperation::Meaning64.contract_identity(),
    );
    assert_eq!(
        FloatProjectionOperation::Meaning32
            .contract_identity()
            .catalog_version,
        FLOAT_PROJECTION_CATALOG_VERSION,
    );
    let binary32 = FloatProjectionOperation::Meaning32.contract_identity();
    assert_eq!(
        (binary32.format, binary32.operation, binary32.declaration),
        (32, 1, 1),
    );
    let binary64 = FloatProjectionOperation::Meaning64.contract_identity();
    assert_eq!(
        (binary64.format, binary64.operation, binary64.declaration),
        (64, 2, 2),
    );
}

#[test]
fn projections_preserve_signs_but_erase_nan_payloads() {
    let projection = FloatProjectionOperation::Meaning32;
    assert_ne!(projection.project_f32(0.0), projection.project_f32(-0.0));
    assert_ne!(
        projection.project_f32(f32::INFINITY),
        projection.project_f32(f32::NEG_INFINITY)
    );
    assert_eq!(
        projection.project_f32(f32::from_bits(0x7fc0_0001)),
        projection.project_f32(f32::from_bits(0x7fff_ffff))
    );
}

#[test]
fn finite_nonzero_projection_is_exact_and_format_specific() {
    let binary32 = FloatProjectionOperation::Meaning32
        .project_f32(0.1)
        .expect("binary32 projection");
    let binary64 = FloatProjectionOperation::Meaning64
        .project_f64(0.1)
        .expect("binary64 projection");
    assert!(matches!(binary32, FloatMeaning::FiniteNonZero(_)));
    assert!(matches!(binary64, FloatMeaning::FiniteNonZero(_)));
    assert_ne!(binary32, binary64, "each landed format projects exactly");
}
