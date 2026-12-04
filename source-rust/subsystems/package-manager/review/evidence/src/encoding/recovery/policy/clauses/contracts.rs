// Recovery of contract meaning and proposition interfaces without discharges.

use super::Error;
use super::expressions::expression;
use super::identity::{nominal, type_identity};
use super::reader::Reader;
use super::signatures::data_properties;
use crate::record::{
    PackageReviewCallableContract, PackageReviewContractFact, PackageReviewContractKind,
    PackageReviewEvidenceInterface, PackageReviewEvidenceRequirement,
    PackageReviewPropositionApplication, PackageReviewPropositionBinder,
    PackageReviewPropositionBinderArgument, PackageReviewPropositionBinderArgumentKind,
    PackageReviewPropositionBinderKind, PackageReviewPropositionBinderValue,
    PackageReviewPropositionParameterApplication, PackageReviewResultCaseIdentity,
};

pub(in crate::encoding::recovery) fn callable_contract(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewCallableContract, Error> {
    let (kind, result_case) = super::tag!(reader => {
        0 => (PackageReviewContractKind::Requires, None),
        1 => (PackageReviewContractKind::Ensures, None),
        2 => (
            PackageReviewContractKind::Ensures,
            Some(PackageReviewResultCaseIdentity {
                result_data: nominal(reader)?,
                result_case: nominal(reader)?,
            }),
        ),
    });
    let binding = reader.option(|reader| reader.string())?;
    if reader.option(|reader| reader.u32())?.is_some()
        || (kind == PackageReviewContractKind::Requires && binding.is_some())
    {
        return Err(Error::RetiredVocabulary);
    }
    Ok(PackageReviewCallableContract {
        kind,
        result_case,
        binding,
        fact: contract_fact(reader)?,
    })
}

pub(in crate::encoding::recovery) fn contract_fact(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewContractFact, Error> {
    Ok(super::tag!(reader => {
        0 => PackageReviewContractFact::Expression(expression(reader)?),
        1 => PackageReviewContractFact::Membership {
            value: expression(reader)?,
            domain: nominal(reader)?,
            application: reader.string()?,
        },
        2 => PackageReviewContractFact::Proposition(proposition_application(reader)?),
        3 => PackageReviewContractFact::PropositionParameter(
            PackageReviewPropositionParameterApplication {
                binder_ordinal: reader.u32()?,
                arguments: reader.sequence(1, expression)?,
            },
        ),
        4 => return Err(Error::RetiredVocabulary),
    }))
}

pub(in crate::encoding::recovery) fn proposition_application(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewPropositionApplication, Error> {
    let application = PackageReviewPropositionApplication {
        declaration: nominal(reader)?,
        binders: reader.sequence(3, proposition_binder)?,
        parameter_types: reader.sequence(8, type_identity)?,
        binder_arguments: reader.sequence(2, binder_argument)?,
        arguments: reader.sequence(1, expression)?,
    };
    super::tag!(reader => {
        0 => (),
        1 => return Err(Error::RetiredVocabulary),
    });
    Ok(application)
}

pub(in crate::encoding::recovery) fn binder_argument(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewPropositionBinderArgument, Error> {
    let kind = super::tag!(reader => {
        0 => PackageReviewPropositionBinderArgumentKind::Type,
        1 => PackageReviewPropositionBinderArgumentKind::Const,
        2 => PackageReviewPropositionBinderArgumentKind::Machine,
    });
    let value = super::tag!(reader => {
        0 => PackageReviewPropositionBinderValue::Type(type_identity(reader)?),
        1 => PackageReviewPropositionBinderValue::GenericBinder(reader.u32()?),
        2 => PackageReviewPropositionBinderValue::Integer(reader.string()?),
        3 => return Err(Error::RetiredVocabulary),
        4 => PackageReviewPropositionBinderValue::Machine(nominal(reader)?),
    });
    Ok(PackageReviewPropositionBinderArgument { kind, value })
}

pub(in crate::encoding::recovery) fn proposition_binder(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewPropositionBinder, Error> {
    let kind = super::tag!(reader => {
        0 => PackageReviewPropositionBinderKind::Type,
        1 => PackageReviewPropositionBinderKind::Const(type_identity(reader)?),
        2 => PackageReviewPropositionBinderKind::Machine,
    });
    Ok(PackageReviewPropositionBinder {
        kind,
        bounds: data_properties(reader)?,
    })
}

pub(in crate::encoding::recovery) fn evidence_interface(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewEvidenceInterface, Error> {
    Ok(PackageReviewEvidenceInterface {
        trait_identity: nominal(reader)?,
        lifetime_arguments: reader.sequence(4, |reader| reader.u32())?,
        arguments: reader.sequence(8, type_identity)?,
        requirements: reader.sequence(1, |reader| {
            Ok(PackageReviewEvidenceRequirement {
                declaring_trait: nominal(reader)?,
                declaring_trait_lifetime_arguments: reader.sequence(4, |reader| reader.u32())?,
                declaring_trait_arguments: reader.sequence(8, type_identity)?,
                requirement: nominal(reader)?,
            })
        })?,
    })
}

#[cfg(test)]
mod codec_tests {
    use super::super::PackagePolicyRecoveryLimits;
    use super::*;
    use crate::record::PackageReviewContractExpression;

    #[test]
    fn membership_contract_keeps_its_exact_application() {
        use crate::encoding::encode::{encode_contract_fact, encoder::Encoder};
        use crate::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};
        let owner = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let mut previous = None;
        for application in ["exact-domain<u32>", "exact-domain<u64>"] {
            let fact = PackageReviewContractFact::Membership {
                value: PackageReviewContractExpression::Result,
                domain: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(owner),
                    path: "Stamped".into(),
                },
                application: application.into(),
            };
            let mut encoder = Encoder::bounded(4096);
            encode_contract_fact(&mut encoder, &fact).unwrap();
            let bytes = encoder.finish().unwrap();
            if let Some(previous) = previous {
                assert_ne!(bytes, previous);
            }
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(contract_fact(&mut reader).unwrap(), fact);
            reader.finish().unwrap();
            let truncated = &bytes[..bytes.len() - application.len() - 8];
            let mut reader =
                Reader::new(truncated, PackagePolicyRecoveryLimits::default()).unwrap();
            assert!(
                contract_fact(&mut reader).is_err(),
                "an older row without the application must refuse"
            );
            previous = Some(bytes);
        }
    }

    #[test]
    fn saved_witness_propositions_and_projection_lanes_are_retired() {
        use crate::encoding::encode::{encode_contract_fact, encoder::Encoder};
        use crate::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};
        let fact = PackageReviewContractFact::Proposition(PackageReviewPropositionApplication {
            declaration: PackageReviewNominalIdentity {
                owner: PackageReviewNominalOwner::Package(
                    semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap(),
                ),
                path: "Predicate".into(),
            },
            binders: Vec::new(),
            parameter_types: Vec::new(),
            binder_arguments: Vec::new(),
            arguments: Vec::new(),
        });
        let mut encoder = Encoder::bounded(4096);
        encode_contract_fact(&mut encoder, &fact).unwrap();
        let mut bytes = encoder.finish().unwrap();
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(contract_fact(&mut reader).unwrap(), fact);
        reader.finish().unwrap();
        assert_eq!(bytes.last(), Some(&0));
        *bytes.last_mut().unwrap() = 1;
        let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(contract_fact(&mut reader), Err(Error::RetiredVocabulary));

        // Machine argument kind followed by the retired evidence projection tag.
        let mut reader = Reader::new(&[2, 3], PackagePolicyRecoveryLimits::default()).unwrap();
        assert_eq!(binder_argument(&mut reader), Err(Error::RetiredVocabulary));
        // Requires, absent selector, and a present witness lane at position zero.
        let mut reader = Reader::new(
            &[0, 0, 1, 0, 0, 0, 0],
            PackagePolicyRecoveryLimits::default(),
        )
        .unwrap();
        assert_eq!(
            callable_contract(&mut reader),
            Err(Error::RetiredVocabulary)
        );
    }

    #[test]
    fn a_saved_contract_cannot_assert_a_retired_carry_permission() {
        for tag in 0..4 {
            let bytes = [4, 3, tag];
            let mut reader = Reader::new(&bytes, PackagePolicyRecoveryLimits::default()).unwrap();
            assert_eq!(contract_fact(&mut reader), Err(Error::RetiredVocabulary));
        }
    }
}
