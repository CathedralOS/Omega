// Tests `NumericIntrinsic` boundary wire round-trips, signature validation, canonical padding refusal, and truncation checks.

use super::entry_tests::{identity_table, plain_boundary_machine, unit_machine};
use super::module_wire::encode_raw;
use crate::{decode_module, encode_module, semantic_fingerprint};
use numerics::intrinsics::NumericIntrinsic;
use numerics::intrinsics::NumericResult;
use numerics::intrinsics::NumericType;
use semantic_vocabulary::{MachineId, QualifiedScalarType, ScalarQualificationSetId, ScalarType};
use terminal_psi::*;

pub(crate) fn module(meaning: NumericIntrinsic) -> TerminalModule {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(unit_machine(machine));
    module.identities = identity_table(3);
    let signature = meaning.signature().unwrap();
    let result = match signature.result {
        NumericResult::Primitive(primitive) => ScalarType::from_numeric_type(primitive).unwrap(),
        NumericResult::Boolean => ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        NumericResult::FloatClass => panic!("this helper creates scalar boundaries"),
    };
    let mut boundary = plain_boundary_machine(1, 3);
    boundary.numeric_intrinsic = Some(meaning);
    boundary.parameter_order = vec![BoundaryParameterKind::Scalar; signature.operand_count];
    boundary.scalar_parameters =
        vec![ScalarType::from_numeric_type(signature.operand).unwrap(); signature.operand_count];
    boundary.result = BoundaryMachineResult::Scalar(QualifiedScalarType {
        scalar_type: result,
        qualifications: ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    });
    module.interfaces.boundary_machines.push(boundary);
    module
}

#[test]
fn numeric_meaning_survives_portable_round_trip_and_changes_program_identity() {
    let meaning = numerics::intrinsics::FloatBuiltin::from_name("is_nan")
        .unwrap()
        .intrinsic(numerics::intrinsics::FloatFormat::F64);
    let module = module(meaning);
    let bytes = encode_module(&module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, module);
    assert_eq!(
        decoded.interfaces.boundary_machines[0].numeric_intrinsic,
        Some(meaning)
    );
    assert_eq!(encode_module(&decoded).unwrap(), bytes);
    let mut changed = module.clone();
    changed.interfaces.boundary_machines[0].numeric_intrinsic = None;
    assert_ne!(
        semantic_fingerprint(&module).unwrap(),
        semantic_fingerprint(&changed).unwrap()
    );
}

#[test]
fn numeric_boundary_refuses_substituted_parameters_results_and_evidence_roles() {
    let meaning = NumericIntrinsic::Negation(numeric_literals::FloatFormat::F32);
    for mutation in 0..4 {
        let mut module = module(meaning);
        let boundary = &mut module.interfaces.boundary_machines[0];
        match mutation {
            0 => {
                boundary.scalar_parameters[0] =
                    ScalarType::from_numeric_type(NumericType::F64).unwrap()
            }
            1 => boundary.result = BoundaryMachineResult::Unit,
            2 => boundary.role = BoundaryDeclarationRole::ContractEvidence,
            3 => {
                boundary
                    .scalar_parameters
                    .push(ScalarType::from_numeric_type(NumericType::F32).unwrap());
                boundary.parameter_order.push(BoundaryParameterKind::Scalar);
            }
            _ => unreachable!(),
        }
        let error = terminal_psi::validate_numeric_intrinsic_signature(
            &module.interfaces.boundary_machines[0],
            &module.types.structural_types,
        )
        .unwrap_err();
        assert!(error.contains("numeric intrinsic"), "{error}");
        let bytes = encode_raw(&module).unwrap();
        let error = decode_module(&bytes).unwrap_err().to_string();
        assert!(error.contains("numeric intrinsic"), "{error}");
    }
}

#[test]
fn integer_width_numeric_meanings_round_trip_without_carrier_substitution() {
    use numerics::intrinsics::PrimitiveIntegerComparisonOperation;
    use numerics::{arithmetic::ArithmeticDomain, integer_carrier::FixedInteger};
    for meaning in [
        NumericIntrinsic::IntegerComparison {
            operation: PrimitiveIntegerComparisonOperation::Less,
            integer_type: NumericType::Integer(FixedInteger::unsigned(13)),
        },
        NumericIntrinsic::Conversion {
            source: NumericType::Integer(FixedInteger::signed(13)),
            target: NumericType::F32,
            domain: ArithmeticDomain::Exact,
        },
    ] {
        let original = module(meaning);
        let bytes = encode_module(&original).unwrap();
        assert_eq!(decode_module(&bytes).unwrap(), original);
        let mut substituted = original.clone();
        substituted.interfaces.boundary_machines[0].scalar_parameters[0] =
            ScalarType::from_numeric_type(NumericType::Integer(FixedInteger::unsigned(16)))
                .unwrap();
        assert!(decode_module(&encode_raw(&substituted).unwrap()).is_err());
    }
}

#[test]
fn numeric_meaning_wire_rejects_noncanonical_padding_unknown_rows_and_truncation() {
    let meaning = NumericIntrinsic::Negation(numeric_literals::FloatFormat::F32);
    let boundary = &module(meaning).interfaces.boundary_machines[0];
    let mut writer = super::wire::Writer::default();
    <super::structural_signature_wire::BoundaryMachine as super::wire_fields::Field<_>>::write(
        &mut writer,
        boundary,
    )
    .unwrap();
    let bytes = writer.finish();
    for length in 0..bytes.len() {
        assert!(
            <super::structural_signature_wire::BoundaryMachine as super::wire_fields::Field<
                _,
            >>::read(&mut super::wire::Reader::new(&bytes[..length]))
            .is_err()
        );
    }
    for header in [
        [0, 255, 0, 0],
        [0, 0, 2, 0],
        [1, 255, 0, 0],
        [2, 0, 8, 0],
        [3, 0, 0, 1],
        [4, 8, 0, 1],
        [255, 0, 0, 0],
    ] {
        let mut bytes = [0; NumericIntrinsic::ENCODED_SIZE];
        bytes[..4].copy_from_slice(&header);
        assert!(
            NumericIntrinsic::from_canonical_encoding(bytes).is_none(),
            "{bytes:?}"
        );
    }
}
