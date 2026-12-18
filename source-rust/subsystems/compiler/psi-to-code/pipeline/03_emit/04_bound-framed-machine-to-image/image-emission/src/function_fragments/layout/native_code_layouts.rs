// Validate that `NativeCodeLayoutPool` starts immediately after any
// code-descriptor prefix in `.data` and that every `NativeCodeLayout` address
// matches `CurrentImageSelections`.

use super::Error;
pub(crate) use published_object::NativeCodeLayoutPool;
use selected_instructions::SelectedImageAddressReference;

pub(super) fn validate_selections(
    artifact: &crate::ObjectArtifact,
    selections: Option<&super::current_image_selections::CurrentImageSelections>,
) -> Result<(), Error> {
    let mut addresses = artifact.image_data.addresses.iter().filter(|row| {
        matches!(
            row.reference,
            SelectedImageAddressReference::NativeCodeLayout { .. }
        )
    });
    // Native code layout tables are packed directly after code descriptor
    // tables in `.data`, so `prefix` is both the required `data_start` when a
    // layout pool exists and the exact `.data` length when it does not.
    let prefix = artifact.code_descriptor_pool.as_ref().map_or(0, |pool| {
        pool.descriptors
            .last()
            .map_or(0, |row| row.data_offset + row.byte_count)
    });
    let Some(pool) = &artifact.native_code_layout_pool else {
        if artifact.data_bytes.len() != prefix || addresses.next().is_some() {
            return Err(Error::Mismatch(
                "native metadata or initialized-data owner is absent",
            ));
        }
        return Ok(());
    };
    if pool.data_start != prefix || !pool.addresses.iter().eq(addresses) {
        return Err(Error::Mismatch(
            "native metadata selection or prefix differs from admitted source",
        ));
    }
    if !pool.addresses.is_empty() {
        let selections = selections.ok_or(Error::Mismatch(
            "native metadata has no current selection index",
        ))?;
        for address in &pool.addresses {
            selections.require(address, None)?;
        }
    }
    Ok(())
}
