// Bounded recovery for package keys, nominal identities, operator coordinates, signature parameters, and target contexts.

use super::{Error, reader::Reader};
use crate::record::{
    PackageReviewNominalIdentity, PackageReviewNominalOwner, PackageReviewOperatorCoordinate,
    PackageReviewSignatureParameter, PackageReviewToolchainSourceIdentity,
    PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;

pub(in crate::encoding::recovery) fn package(
    reader: &mut Reader<'_>,
) -> Result<PackageKeyIdentity, Error> {
    PackageKeyIdentity::from_digest(reader.digest()?).ok_or(Error::InvalidIdentity)
}

pub(in crate::encoding::recovery) fn nominal(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewNominalIdentity, Error> {
    let owner = owner(reader)?;
    Ok(PackageReviewNominalIdentity {
        owner,
        path: reader.string()?,
    })
}

pub(in crate::encoding::recovery) fn service(
    reader: &mut Reader<'_>,
) -> Result<crate::record::PackageReviewServiceIdentity, Error> {
    let tag = reader.byte()?;
    if tag == 2 {
        if !reader.applied_services {
            return Err(Error::InvalidIdentity);
        }
        return Ok(crate::record::PackageReviewServiceIdentity {
            declaration: nominal(reader)?,
            application: Some(type_identity(reader)?),
        });
    }
    Ok(PackageReviewNominalIdentity {
        owner: nominal_owner(tag, reader)?,
        path: reader.string()?,
    }
    .into())
}

pub(in crate::encoding::recovery) fn provider_receiver(
    reader: &mut Reader<'_>,
) -> Result<
    (
        PackageReviewNominalIdentity,
        Option<PackageReviewTypeIdentity>,
    ),
    Error,
> {
    let tag = reader.byte()?;
    if tag == 2 {
        if !reader.applied_providers {
            return Err(Error::InvalidIdentity);
        }
        return Ok((nominal(reader)?, Some(type_identity(reader)?)));
    }
    Ok((
        PackageReviewNominalIdentity {
            owner: nominal_owner(tag, reader)?,
            path: reader.string()?,
        },
        None,
    ))
}

pub(in crate::encoding::recovery) fn owner(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewNominalOwner, Error> {
    let tag = reader.byte()?;
    nominal_owner(tag, reader)
}

fn nominal_owner(tag: u8, reader: &mut Reader<'_>) -> Result<PackageReviewNominalOwner, Error> {
    Ok(match tag {
        0 => PackageReviewNominalOwner::Package(package(reader)?),
        1 => PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: reader.digest()?,
        }),
        _ => return Err(Error::InvalidIdentity),
    })
}

pub(in crate::encoding::recovery) fn type_identity(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewTypeIdentity, Error> {
    Ok(PackageReviewTypeIdentity {
        canonical: reader.string()?,
    })
}

pub(in crate::encoding::recovery) fn operator_coordinate(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewOperatorCoordinate, Error> {
    Ok(PackageReviewOperatorCoordinate {
        identity: nominal(reader)?,
        parameter_dispatch: reader.string()?,
        result_dispatch: reader.string()?,
    })
}

pub(in crate::encoding::recovery) fn signature_parameter(
    reader: &mut Reader<'_>,
) -> Result<PackageReviewSignatureParameter, Error> {
    Ok(PackageReviewSignatureParameter {
        name: reader.string()?,
        type_identity: type_identity(reader)?,
        is_const: reader.boolean()?,
        is_mutable: reader.boolean()?,
    })
}

pub(in crate::encoding::recovery) fn target_context(
    reader: &mut Reader<'_>,
) -> Result<crate::record::PackagePolicyTargetContext, Error> {
    super::tag!(reader => {
        0 => Ok(crate::record::PackagePolicyTargetContext::TargetIndependent),
        1 => {
            let target = reader.string()?;
            if target.is_empty() {
                return Err(Error::InvalidIdentity);
            }
            Ok(crate::record::PackagePolicyTargetContext::TargetMember { target })
        }
    })
}
