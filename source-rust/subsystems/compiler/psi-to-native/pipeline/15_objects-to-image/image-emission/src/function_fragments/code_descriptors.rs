use super::Error;
use native_object::{ObjectPlan, RelocationOrigin, RelocationPlan, RelocationRecord, SectionKind};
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
            || !catalogs.dynamic_dispatch().tables.is_empty()
            || artifact
                .image_data
                .addresses
                .iter()
                .any(|address| address_source(address).is_some())
        {
            return Err(Error::Mismatch(
                "initialized data has no implementation table owner",
            ));
        }
        return Ok(());
    };
    if &pool.catalogs != catalogs
        || pool.addresses
            != artifact
                .image_data
                .addresses
                .iter()
                .filter(|address| address_source(address).is_some())
                .copied()
                .collect::<Vec<_>>()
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
    let mut expected = Vec::new();
    for namespace in crate::object::private_object_composition::namespaces(artifact) {
        let local = namespace.artifact;
        let issued = local.emission_input.sections();
        if local.code_descriptor_pool != issued.code_descriptor_pool
            || local.native_code_layout_pool != issued.native_code_layout_pool
            || local.data_bytes != issued.data_bytes
            || local.relocations != issued.relocations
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
            if !object.layout.symbols.is_valid(symbol)
                || object.layout.symbols.get(symbol) != artifact.object.layout.symbols.get(symbol)
            {
                return Err(Error::Mismatch(
                    "image changed code descriptor symbol custody",
                ));
            }
        }
        for (_, record) in issued
            .relocations
            .records()
            .filter(|(_, record)| record.section == SectionKind::Data)
        {
            let mut rebased = record.clone();
            rebased.symbol_handle = namespace.symbol(rebased.symbol_handle)?;
            rebased.origin = RelocationOrigin::Materialization {
                object_symbol_handle: namespace.symbol(rebased.origin.symbol_handle())?,
            };
            rebased.offset = rebased
                .offset
                .checked_add(namespace.data_offset)
                .ok_or(Error::Overflow)?;
            expected.push(rebased);
        }
    }
    validate_data_relocation_roster(&expected, relocations)
}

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
mod tests {
    use super::*;
    use native_object::{RelocationKind, SymbolKind, SymbolPlan, SymbolSection};

    #[test]
    fn data_relocation_roster_rejects_extra_missing_and_substituted_entries() {
        let mut object = ObjectPlan::with_capacity(target::NativeTarget::macos_arm64(), 2, 2);
        let table = object.layout.symbols.insert(SymbolPlan {
            name: "table".into(),
            section: SymbolSection::Section(SectionKind::Data),
            offset: 0,
            size: 32,
            kind: SymbolKind::Object,
        });
        let function = object.layout.symbols.insert(SymbolPlan {
            name: "function".into(),
            section: SymbolSection::Section(SectionKind::Text),
            offset: 0,
            size: 4,
            kind: SymbolKind::Function,
        });
        let relocations = vec![
            RelocationRecord {
                origin: RelocationOrigin::Materialization {
                    object_symbol_handle: table,
                },
                section: SectionKind::Data,
                offset: 8,
                byte_width: 8,
                symbol_handle: function,
                addend: 0,
                kind: RelocationKind::Absolute64,
            },
            RelocationRecord {
                origin: RelocationOrigin::Materialization {
                    object_symbol_handle: table,
                },
                section: SectionKind::Data,
                offset: 24,
                byte_width: 8,
                symbol_handle: function,
                addend: 0,
                kind: RelocationKind::Absolute64,
            },
        ];
        let relocation_plan = |rows: &[RelocationRecord]| {
            let mut plan = RelocationPlan::with_target(object.target);
            for row in rows {
                plan.push_record(row.clone());
            }
            plan
        };
        assert!(
            validate_data_relocation_roster(&relocations, &relocation_plan(&relocations)).is_ok()
        );
        let mut extra = relocations.clone();
        let mut trap = relocations[0].clone();
        trap.offset = 0;
        extra.push(trap);
        assert!(validate_data_relocation_roster(&relocations, &relocation_plan(&extra)).is_err());
        let mut substituted = relocations.clone();
        substituted[0].symbol_handle = table;
        assert!(
            validate_data_relocation_roster(&relocations, &relocation_plan(&substituted)).is_err()
        );
        assert!(
            validate_data_relocation_roster(&relocations, &relocation_plan(&relocations[..1]))
                .is_err()
        );
        assert!(validate_data_relocation_roster(&[], &relocation_plan(&relocations)).is_err());
    }
}
