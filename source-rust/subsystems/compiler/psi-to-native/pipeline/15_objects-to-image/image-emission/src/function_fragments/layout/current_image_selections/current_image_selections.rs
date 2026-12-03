//! Resolve placed descriptor and layout references against their carried
//! physical origins. The object producer cannot reopen instruction graphs.
use super::Error;
use machine_code::{PlacedImageAddress, image_origins::ImageAddressOrigins};
use semantic_vocabulary::ScalarType;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CurrentImageSelections(ImageAddressOrigins);

impl CurrentImageSelections {
    pub(super) fn prepare_for(
        addresses: &[PlacedImageAddress],
        origins: &Result<ImageAddressOrigins, &'static str>,
    ) -> Result<Option<Self>, Error> {
        if !addresses
            .iter()
            .any(|address| ImageAddressOrigins::indexes(address.reference))
        {
            return Ok(None);
        }
        origins
            .clone()
            .map(|origins| Some(Self(origins)))
            .map_err(Error::Mismatch)
    }
    pub(super) fn require(
        &self,
        address: &PlacedImageAddress,
        result: Option<ScalarType>,
    ) -> Result<(), Error> {
        self.0.require(address, result).map_err(Error::Mismatch)
    }
}

#[cfg(test)]
mod tests;
