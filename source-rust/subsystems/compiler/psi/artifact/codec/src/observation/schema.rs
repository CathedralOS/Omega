//! Observation schemas use the declaration wire format for the carrier.
//! The comparison tag specifies exact integer values or IEEE interchange bits.
use psi_declaration_encoding::{
    access::mode::encode_structural_access, results::encode_multiplicity, terms::scalar_types,
    wire::Writer,
};
use semantic_vocabulary::{IntegerType, ScalarType, StructuralDomainId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralPathQualification};

const EXACT: u8 = 1;

pub(super) fn arguments(
    out: &mut Writer,
    order: &[terminal_psi::BoundaryParameterKind],
    mut scalars: impl Iterator<Item = ScalarType>,
    structures: &[terminal_psi::StructuralParameterDeclaration],
) -> Result<(), String> {
    use terminal_psi::BoundaryParameterKind::{Scalar, Structural};

    const MISMATCH: &str = "observation parameter order differs from its declared inputs";
    let mut structures = structures.iter();
    super::count(out, order.len())?;
    for kind in order {
        match kind {
            Scalar => {
                out.u8(1);
                scalar(out, scalars.next().ok_or(MISMATCH)?)?;
            }
            Structural => {
                out.u8(2);
                let parameter = structures.next().ok_or(MISMATCH)?;
                if !parameter.additional_input_qualifications.is_empty() {
                    return Err(
                        "observation of additional input qualifications is unsupported".into(),
                    );
                }
                structural(
                    out,
                    parameter.structural_type,
                    parameter.multiplicity,
                    parameter.access,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                )?;
            }
        }
    }
    if scalars.next().is_some() || structures.next().is_some() {
        return Err(MISMATCH.into());
    }
    Ok(())
}

pub(super) fn scalar(out: &mut Writer, ty: ScalarType) -> Result<(), String> {
    match ty {
        ScalarType::Integer(integer) => require_fixed(integer)?,
        ScalarType::Boolean | ScalarType::IeeeFloat(_) => (),
        ScalarType::Callable(_) => {
            return Err("callable values have no scalar observation schema".into());
        }
    }
    out.u8(EXACT);
    scalar_types::encode_scalar_type(out, ty).map_err(|e| e.to_string())?;
    Ok(())
}

fn require_fixed(ty: IntegerType) -> Result<(), String> {
    if ty.is_address() || ty.bits().is_none() {
        return Err("integer observations require a closed fixed-width carrier".into());
    }
    Ok(())
}

pub(super) fn integer(out: &mut Writer, ty: IntegerType) -> Result<(), String> {
    require_fixed(ty)?;
    scalar_types::encode_integer_type(out, ty).map_err(|e| e.to_string())?;
    Ok(())
}

pub(super) fn structural(
    out: &mut Writer,
    ty: StructuralTypeId,
    multiplicity: StructuralMultiplicity,
    access: StructuralAccess,
    qualifications: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
) -> Result<(), String> {
    if !projected.is_empty() {
        return Err("observation of projected structural qualifications is unsupported".into());
    }
    if qualifications.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("structural observation qualifications must be in canonical order".into());
    }
    out.u8(EXACT);
    out.id(ty);
    encode_multiplicity(out, multiplicity);
    encode_structural_access(out, access);
    out.len("observation qualifications", qualifications.len())
        .map_err(|e| e.to_string())?;
    for domain in qualifications {
        out.id(*domain);
    }
    out.u32(0);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{CallableContractId, IeeeFloatFormat, IntegerSign};

    #[test]
    fn scalar_comparison_carries_exact_type_and_rejects_addresses_and_callables() {
        let mut schemas = Writer::default();
        for ty in [
            ScalarType::Boolean,
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 13).unwrap()),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ] {
            scalar(&mut schemas, ty).unwrap();
        }
        assert_eq!(schemas.finish(), [1, 1, 1, 2, 1, 13, 0, 1, 3, 2]);

        for unsupported in [
            ScalarType::Integer(IntegerType::address(64).unwrap()),
            ScalarType::Callable(CallableContractId::new(1).unwrap()),
        ] {
            assert!(scalar(&mut Writer::default(), unsupported).is_err());
        }
    }

    #[test]
    fn argument_rows_follow_the_declared_interleaving_and_require_every_carrier() {
        use terminal_psi::{
            BoundaryParameterKind::{Scalar, Structural},
            StructuralParameterDeclaration,
        };
        let parameter = StructuralParameterDeclaration {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: StructuralTypeId::new(9).unwrap(),
            multiplicity: StructuralMultiplicity::Linear,
            access: StructuralAccess::Owned,
            qualifications: vec![],
            projected_qualifications: vec![],
            additional_input_qualifications: vec![],
        };
        let encode = |order: &[_]| {
            let mut out = Writer::default();
            arguments(
                &mut out,
                order,
                [ScalarType::Boolean].into_iter(),
                std::slice::from_ref(&parameter),
            )?;
            Ok::<_, String>(out.finish())
        };
        let scalar_first = encode(&[Scalar, Structural]).unwrap();
        let structure_first = encode(&[Structural, Scalar]).unwrap();
        assert_eq!(&scalar_first[..7], &[2, 0, 0, 0, 1, 1, 1]);
        assert_eq!(&structure_first[..5], &[2, 0, 0, 0, 2]);
        assert_eq!(
            &scalar_first[7..],
            &structure_first[4..structure_first.len() - 3]
        );
        assert_eq!(
            &scalar_first[4..7],
            &structure_first[structure_first.len() - 3..]
        );
        assert!(encode(&[Scalar]).is_err());
        assert!(encode(&[Structural, Structural]).is_err());
    }

    #[test]
    fn root_comparison_retains_every_required_structural_domain() {
        let ty = StructuralTypeId::new(9).unwrap();
        let domain = StructuralDomainId::new(2).unwrap();
        let encode = |domains: &[StructuralDomainId]| {
            let mut out = Writer::default();
            structural(
                &mut out,
                ty,
                StructuralMultiplicity::Linear,
                StructuralAccess::Owned,
                domains,
                &[],
            )?;
            Ok::<_, String>(out.finish())
        };
        let mut expected = vec![EXACT];
        expected.extend_from_slice(&ty.get().to_le_bytes());
        expected.extend_from_slice(&[3, 1]);
        expected.extend_from_slice(&1u32.to_le_bytes());
        expected.extend_from_slice(&domain.get().to_le_bytes());
        expected.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(encode(&[domain]).unwrap(), expected);
        assert!(encode(&[domain, domain]).is_err());
    }
}
