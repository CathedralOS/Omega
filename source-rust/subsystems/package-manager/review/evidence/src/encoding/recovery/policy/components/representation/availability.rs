// Bounded recovery of opaque representation producer-availability rows.

use super::{Error, Reader, nominal};
use crate::encoding::recovery::policy::public_api::conformance_shape;
use crate::record::PackagePolicyRepresentationAvailability;

pub(in crate::encoding::recovery) fn availability(
    reader: &mut Reader<'_>,
) -> Result<PackagePolicyRepresentationAvailability, Error> {
    Ok(PackagePolicyRepresentationAvailability {
        opaque: nominal(reader)?,
        conformance: conformance_shape(reader)?,
        carrier: nominal(reader)?,
    })
}
