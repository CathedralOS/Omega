use super::Error;
pub(crate) use published_object::NativeCodeLayoutPool;
use selected_instructions::SelectedImageAddressReference;

pub(super) fn validate_selections(
    artifact: &crate::ObjectArtifact,
    selections: Option<&super::current_image_selections::CurrentImageSelections>,
) -> Result<(), Error> {
    let addresses = artifact
        .image_data
        .addresses
        .iter()
        .filter(|row| {
            matches!(
                row.reference,
                SelectedImageAddressReference::NativeCodeLayout { .. }
            )
        })
        .copied()
        .collect::<Vec<_>>();
    let prefix = artifact.code_descriptor_pool.as_ref().map_or(0, |pool| {
        pool.descriptors
            .last()
            .map_or(0, |row| row.data_offset + row.byte_count)
    });
    let Some(pool) = &artifact.native_code_layout_pool else {
        if !addresses.is_empty() || artifact.data_bytes.len() != prefix {
            return Err(Error::Mismatch(
                "native metadata or initialized-data owner is absent",
            ));
        }
        return Ok(());
    };
    if pool.addresses != addresses || pool.data_start != prefix {
        return Err(Error::Mismatch(
            "native metadata selection or prefix differs from admitted source",
        ));
    }
    if !addresses.is_empty() {
        let selections = selections.ok_or(Error::Mismatch(
            "native metadata has no current selection index",
        ))?;
        for address in &addresses {
            selections.require(address, None)?;
        }
    }
    Ok(())
}
