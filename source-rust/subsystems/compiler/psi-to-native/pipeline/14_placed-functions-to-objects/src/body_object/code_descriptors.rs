use super::ObjectFunctionLocation;
use super::{Error, refuse_symbol_collision};
use crate::{
    ObjectPlan, ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationRecord,
    SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection,
};
use machine_code::PlacedImageAddress;
pub use published_object::sections::{
    CodeDescriptorSource, ObjectCodeDescriptor, ObjectCodeDescriptorPool,
    code_descriptor_address_source as address_source,
    code_descriptor_target_entries as target_entries,
};

pub fn place(
    catalogs: &target_vocabulary::NativeCodeCatalogs,
    addresses: &[PlacedImageAddress],
    object: &mut ObjectPlan,
) -> Result<(Option<ObjectCodeDescriptorPool>, Vec<u8>), Error> {
    let catalog = catalogs.dynamic_dispatch();
    let callables = catalogs.callables();
    let addresses = addresses
        .iter()
        .filter(|address| address_source(address).is_some())
        .copied()
        .collect::<Vec<_>>();
    let mut selected = addresses
        .iter()
        .filter_map(|address| address.machine_descriptor())
        .collect::<Vec<_>>();
    selected.sort();
    selected.dedup();
    let sources = catalog
        .tables
        .iter()
        .map(|table| CodeDescriptorSource::ImplementationTable(table.id))
        .chain(selected.into_iter().map(CodeDescriptorSource::Machine))
        .collect::<Vec<_>>();
    if sources.is_empty() {
        if !addresses.is_empty() {
            return Err(Error::Mismatch(
                "code descriptor addresses have no retained catalog",
            ));
        }
        return Ok((None, Vec::new()));
    }
    let mut data = Vec::new();
    let mut descriptors = Vec::new();
    for source in sources {
        let byte_count = target_entries(catalog, callables, source)?
            .count()
            .checked_mul(8)
            .ok_or(Error::Overflow)?;
        let data_offset = data.len();
        data.resize(
            data_offset.checked_add(byte_count).ok_or(Error::Overflow)?,
            0,
        );
        let name = match source {
            CodeDescriptorSource::ImplementationTable(table) => {
                format!("omega_implementation_table_{table}")
            }
            CodeDescriptorSource::Machine(descriptor) => {
                format!("omega_machine_descriptor_{}", descriptor.get())
            }
        };
        refuse_symbol_collision(object, &name, "code descriptor symbol collision")?;
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name,
            section: SymbolSection::Section(SectionKind::Data),
            offset: data_offset,
            size: byte_count,
            kind: SymbolKind::Object,
        });
        descriptors.push(ObjectCodeDescriptor {
            source,
            symbol,
            data_offset,
            byte_count,
        });
    }
    object.layout.sections.insert(SectionPlan {
        kind: SectionKind::Data,
        size: data.len(),
        alignment: 8,
    });
    Ok((
        Some(ObjectCodeDescriptorPool {
            catalogs: catalogs.clone(),
            addresses,
            descriptors,
        }),
        data,
    ))
}

pub fn records(
    pool: &ObjectCodeDescriptorPool,
    functions: &[impl AsRef<ObjectFunctionLocation>],
) -> Result<Vec<RelocationRecord>, Error> {
    records_for_symbols(pool, |machine| {
        super::find_object_function(functions, machine).map(|function| function.symbol)
    })
}

pub fn records_for_symbols(
    pool: &ObjectCodeDescriptorPool,
    symbol_for_machine: impl Fn(semantic_vocabulary::MachineId) -> Option<ObjectSymbolHandle>,
) -> Result<Vec<RelocationRecord>, Error> {
    let mut records = Vec::new();
    for descriptor in &pool.descriptors {
        for (slot, machine) in target_entries(
            pool.catalogs.dynamic_dispatch(),
            pool.catalogs.callables(),
            descriptor.source,
        )?
        .enumerate()
        {
            let Some(machine) = machine else {
                continue;
            };
            let symbol = symbol_for_machine(machine)
                .ok_or(Error::Mismatch("code descriptor target function is absent"))?;
            records.push(RelocationRecord {
                origin: RelocationOrigin::Materialization {
                    object_symbol_handle: descriptor.symbol,
                },
                section: SectionKind::Data,
                offset: descriptor
                    .data_offset
                    .checked_add(slot.checked_mul(8).ok_or(Error::Overflow)?)
                    .ok_or(Error::Overflow)?,
                byte_width: 8,
                symbol_handle: symbol,
                addend: 0,
                kind: RelocationKind::Absolute64,
            });
        }
    }
    for address in &pool.addresses {
        let table = pool
            .descriptors
            .iter()
            .find(|descriptor| Some(descriptor.source) == address_source(address))
            .ok_or(Error::Mismatch(
                "code descriptor address names an absent cell",
            ))?;
        let symbol = symbol_for_machine(address.machine)
            .ok_or(Error::Mismatch("code descriptor address owner is absent"))?;
        let origin = RelocationOrigin::SemanticOperation {
            function_symbol_handle: symbol,
            operation_identity: address.operation.get(),
        };
        records.extend(super::image_addresses::records(
            address.fields,
            origin,
            table.symbol,
            0,
        )?);
    }
    Ok(records)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RelocationKind, SymbolKind, SymbolPlan, SymbolSection};
    use terminal_psi::{
        TerminalDynamicDispatchCatalog, TerminalDynamicInterface, TerminalDynamicSlot,
        TerminalDynamicTable,
    };

    fn catalog(
        rows: Vec<Option<semantic_vocabulary::MachineId>>,
    ) -> TerminalDynamicDispatchCatalog {
        TerminalDynamicDispatchCatalog {
            interfaces: vec![TerminalDynamicInterface {
                id: 0,
                identity: terminal_psi::TerminalIdentityIndex(1),
                slots: (0..rows.len())
                    .map(|slot| TerminalDynamicSlot {
                        slot: slot as u32,
                        declaring_trait_identity: terminal_psi::TerminalIdentityIndex(1),
                        requirement_identity: terminal_psi::TerminalIdentityIndex(slot as u32),
                        family_tuple: Vec::new(),
                        scalar_parameters: Vec::new(),
                        structural_parameters: Vec::new(),
                        entry_claim_paths: Vec::new(),
                        result: terminal_psi::BoundaryMachineResult::Unit,
                        result_claim_paths: Vec::new(),
                        result_reference_regions: Vec::new(),
                    })
                    .collect(),
            }],
            tables: vec![TerminalDynamicTable {
                id: 0,
                interface: 0,
                implementation_identity: terminal_psi::TerminalIdentityIndex(2),
                rows,
            }],
        }
    }

    #[test]
    fn trap_rows_keep_slot_offsets_and_callable_relocations() {
        let machine = semantic_vocabulary::MachineId::new(1).unwrap();
        let catalog = catalog(vec![None, Some(machine), None, Some(machine)]);
        let catalogs =
            target_vocabulary::NativeCodeCatalogs::seal(catalog, Default::default()).unwrap();
        let mut object = ObjectPlan::with_capacity(target::NativeTarget::macos_arm64(), 2, 2);
        let (pool, data) = place(&catalogs, &[], &mut object).unwrap();
        let pool = pool.unwrap();
        assert_eq!(data, vec![0; 32]);
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name: "function".into(),
            section: SymbolSection::Section(SectionKind::Text),
            offset: 0,
            size: 4,
            kind: SymbolKind::Function,
        });
        let relocations =
            records_for_symbols(&pool, |selected| (selected == machine).then_some(symbol)).unwrap();
        assert_eq!(
            relocations
                .iter()
                .map(|record| record.offset)
                .collect::<Vec<_>>(),
            [8, 24]
        );
        assert!(relocations.iter().all(|record| {
            record.symbol_handle == symbol
                && record.kind == RelocationKind::Absolute64
                && record.section == SectionKind::Data
                && record.byte_width == 8
        }));
        assert_eq!(
            records_for_symbols(&pool, |selected| (selected == machine).then_some(symbol))
                .unwrap()
                .len(),
            2
        );
    }

    #[test]
    fn empty_tables_keep_distinct_nonzero_storage() {
        let mut catalog = catalog(Vec::new());
        catalog.tables.push(TerminalDynamicTable {
            id: 1,
            interface: 0,
            implementation_identity: terminal_psi::TerminalIdentityIndex(3),
            rows: Vec::new(),
        });
        let mut object = ObjectPlan::with_capacity(target::NativeTarget::macos_arm64(), 1, 2);
        let catalogs =
            target_vocabulary::NativeCodeCatalogs::seal(catalog, Default::default()).unwrap();
        let (pool, data) = place(&catalogs, &[], &mut object).unwrap();
        let pool = pool.unwrap();
        assert_eq!(data, vec![0; 16]);
        assert_eq!(
            pool.descriptors
                .iter()
                .map(|table| table.data_offset)
                .collect::<Vec<_>>(),
            [0, 8]
        );
        assert_ne!(pool.descriptors[0].symbol, pool.descriptors[1].symbol);
        assert!(records_for_symbols(&pool, |_| None).unwrap().is_empty());
    }
}
