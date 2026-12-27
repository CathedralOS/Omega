// Validate that initialized `.data` code-descriptor tables and data-section
// relocations in an `ObjectArtifact` (including composed private namespaces)
// match stage 14's issued sections and carried `CurrentImageSelections`.
//
// `validate_selections` checks that the pool's callable catalogs and placed
// descriptor addresses match the admitted source, and requires each address to
// resolve to its declared callable contract in `CurrentImageSelections`.
// `validate_image_data_relocations` walks every composed namespace in order,
// verifies its pools, `.data` bytes, and symbol custody against stage 14's
// issued sections, and streams the composed `SectionKind::Data` relocations
// element-by-element against the namespace-offset issued records.
//
// Provenance: unit tests for relocation roster checks live in `tests.rs`.

use super::Error;
#[cfg(test)]
use native_object::RelocationRecord;
use native_object::{ObjectPlan, RelocationOrigin, RelocationPlan, SectionKind};
pub(crate) use published_object::{
    ObjectCodeDescriptorPool, code_descriptor_address_source as address_source,
    code_descriptor_target_entries as target_entries,
};

pub(super) fn validate_selections(
    artifact: &crate::ObjectArtifact,
    selections: Option<&super::current_image_selections::CurrentImageSelections>,
) -> Result<(), Error> {
    let catalogs = artifact
        .physical_facts()
        .contracts
        .publication()
        .code_catalogs();
    let Some(pool) = &artifact.code_descriptor_pool else {
        if (!artifact.data_bytes.is_empty() && artifact.native_code_layout_pool.is_none())
            || artifact
                .image_data
                .addresses
                .iter()
                .any(|address| address_source(address).is_some())
        {
            return Err(Error::Mismatch(
                "initialized data has no code descriptor owner",
            ));
        }
        return Ok(());
    };
    if &pool.catalogs != catalogs
        || !pool.addresses.iter().copied().eq(artifact
            .image_data
            .addresses
            .iter()
            .filter(|address| address_source(address).is_some())
            .copied())
    {
        return Err(Error::Mismatch(
            "code descriptor inputs differ from admitted source",
        ));
    }
    if !pool.addresses.is_empty() {
        let selections = selections.ok_or(Error::Mismatch(
            "descriptor addresses have no current selection index",
        ))?;
        for address in &pool.addresses {
            let result = match address.machine_descriptor() {
                Some(descriptor) => Some(semantic_vocabulary::ScalarType::Callable(
                    pool.catalogs
                        .callables()
                        .descriptor(descriptor)
                        .ok_or(Error::Mismatch(
                            "code descriptor has no current callable contract",
                        ))?
                        .contract,
                )),
                None => None,
            };
            selections.require(address, result)?;
        }
    }
    Ok(())
}

pub(crate) fn validate_image_data_relocations(
    artifact: &crate::ObjectArtifact,
    object: &ObjectPlan,
    relocations: &RelocationPlan,
) -> Result<(), Error> {
    let mut actual_data = relocations
        .records()
        .filter(|(_, record)| record.section == SectionKind::Data)
        .map(|(_, record)| record);
    let mut relocations_match = true;
    for namespace in crate::object::private_object_composition::namespaces(artifact) {
        let local = namespace.artifact;
        let issued = local.emission_input.sections();
        fn arc_eq<T: PartialEq>(left: &std::sync::Arc<T>, right: &std::sync::Arc<T>) -> bool {
            std::sync::Arc::ptr_eq(left, right) || **left == **right
        }
        fn opt_arc_eq<T: PartialEq>(
            left: &Option<std::sync::Arc<T>>,
            right: &Option<std::sync::Arc<T>>,
        ) -> bool {
            match (left, right) {
                (Some(left), Some(right)) => arc_eq(left, right),
                (None, None) => true,
                _ => false,
            }
        }
        if !opt_arc_eq(&local.code_descriptor_pool, &issued.code_descriptor_pool)
            || !opt_arc_eq(
                &local.native_code_layout_pool,
                &issued.native_code_layout_pool,
            )
            || !arc_eq(&local.data_bytes, &issued.data_bytes)
            || !arc_eq(&local.relocations, &issued.relocations)
        {
            return Err(Error::Mismatch(
                "initialized image data differs from stage 14 publication",
            ));
        }
        let image_selections = local.image_data.selections.as_ref();
        validate_selections(local, image_selections)?;
        super::native_code_layouts::validate_selections(local, image_selections)?;
        if local.code_descriptor_pool.is_none() && local.native_code_layout_pool.is_none() {
            if !local.data_bytes.is_empty() {
                return Err(Error::Mismatch(
                    "initialized image data has no implementation table owner",
                ));
            }
            continue;
        }
        let data_symbols = local
            .code_descriptor_pool
            .iter()
            .flat_map(|pool| pool.descriptors.iter().map(|table| table.symbol))
            .chain(
                local
                    .native_code_layout_pool
                    .iter()
                    .flat_map(|pool| pool.layouts.iter().map(|row| row.symbol)),
            )
            .chain(local.functions.iter().map(|function| function.symbol));
        for symbol in data_symbols {
            let symbol = namespace.symbol(symbol)?;
            let Some(actual_symbol) = object.layout.symbols.try_get(symbol) else {
                return Err(Error::Mismatch(
                    "image changed code descriptor symbol custody",
                ));
            };
            if artifact.object.layout.symbols.try_get(symbol) != Some(actual_symbol) {
                return Err(Error::Mismatch(
                    "image changed code descriptor symbol custody",
                ));
            }
        }
        // Stream the composed `SectionKind::Data` relocations in lockstep with
        // each namespace's issued data relocations shifted by `namespace.data_offset`.
        // We keep scanning on mismatch rather than returning early so we still
        // check symbol and pool invariants consistently, then reject at the end.
        for (_, record) in issued
            .relocations
            .records()
            .filter(|(_, record)| record.section == SectionKind::Data)
        {
            let symbol_handle = namespace.symbol(record.symbol_handle)?;
            let origin = RelocationOrigin::Materialization {
                object_symbol_handle: namespace.symbol(record.origin.symbol_handle())?,
            };
            let offset = record
                .offset
                .checked_add(namespace.data_offset)
                .ok_or(Error::Overflow)?;
            if relocations_match {
                let Some(actual) = actual_data.next() else {
                    relocations_match = false;
                    continue;
                };
                if actual.origin != origin
                    || actual.offset != offset
                    || actual.byte_width != record.byte_width
                    || actual.symbol_handle != symbol_handle
                    || actual.addend != record.addend
                    || actual.kind != record.kind
                {
                    relocations_match = false;
                }
            }
        }
    }
    if !relocations_match || actual_data.next().is_some() {
        return Err(Error::Mismatch(
            "initialized image data relocations differ from exact code descriptor cells",
        ));
    }
    Ok(())
}

#[cfg(test)]
fn validate_data_relocation_roster(
    expected: &[RelocationRecord],
    actual: &RelocationPlan,
) -> Result<(), Error> {
    if !expected
        .iter()
        .filter(|record| record.section == SectionKind::Data)
        .eq(actual
            .records()
            .filter(|(_, record)| record.section == SectionKind::Data)
            .map(|(_, record)| record))
    {
        return Err(Error::Mismatch(
            "initialized image data relocations differ from exact code descriptor cells",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
