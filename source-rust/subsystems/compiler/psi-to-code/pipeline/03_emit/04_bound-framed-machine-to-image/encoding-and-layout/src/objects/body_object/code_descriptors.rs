// Materializes machine code-descriptor tables in `.data` and emits both the
// 64-bit function-pointer relocations inside each table and the `.text`
// relocations that reference them.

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
    let callables = catalogs.callables();
    let addresses = addresses
        .iter()
        .filter(|address| address_source(address).is_some())
        .copied()
        .collect::<Vec<_>>();
    if addresses.is_empty() {
        return Ok((None, Vec::new()));
    }
    let mut selected = addresses
        .iter()
        .filter_map(|address| address.machine_descriptor())
        .collect::<Vec<_>>();
    if !selected.is_sorted() {
        selected.sort_unstable();
    }
    selected.dedup();
    if selected.is_empty() {
        return Err(Error::Mismatch(
            "code descriptor addresses have no retained catalog",
        ));
    }
    // `selected` is strictly deduplicated so generated descriptor names cannot
    // collide with each other; check once whether any existing symbol shares the prefix.
    let has_existing_descriptor_symbol = object
        .layout
        .symbols
        .iter()
        .any(|(_, symbol)| symbol.name.starts_with("omega_machine_descriptor_"));
    let mut data = Vec::new();
    let mut descriptors = Vec::with_capacity(selected.len());
    for descriptor in selected {
        let source = CodeDescriptorSource::Machine(descriptor);
        // Each catalog entry occupies one 8-byte pointer slot, zero-filled here
        // and populated via `Absolute64` relocations in `records_for_symbols`.
        let byte_count = target_entries(callables, source)?
            .count()
            .checked_mul(8)
            .ok_or(Error::Overflow)?;
        let data_offset = data.len();
        data.resize(
            data_offset.checked_add(byte_count).ok_or(Error::Overflow)?,
            0,
        );
        let name = format!("omega_machine_descriptor_{}", descriptor.get());
        if has_existing_descriptor_symbol {
            refuse_symbol_collision(object, &name, "code descriptor symbol collision")?;
        }
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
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
    let mut function_lookup = super::ObjectFunctionLookup::new(functions);
    records_for_symbols(pool, |machine| {
        function_lookup
            .find(machine)
            .map(|function| function.symbol)
    })
}

pub fn records_for_symbols(
    pool: &ObjectCodeDescriptorPool,
    mut symbol_for_machine: impl FnMut(semantic_vocabulary::MachineId) -> Option<ObjectSymbolHandle>,
) -> Result<Vec<RelocationRecord>, Error> {
    let mut records = Vec::new();
    for descriptor in &pool.descriptors {
        for (slot, machine) in
            target_entries(pool.catalogs.callables(), descriptor.source)?.enumerate()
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
    let descriptor_key = |source: CodeDescriptorSource| match source {
        CodeDescriptorSource::Machine(id) => id,
    };
    let descriptors_sorted = pool
        .descriptors
        .is_sorted_by_key(|descriptor| descriptor_key(descriptor.source));
    for address in &pool.addresses {
        let target_source = address_source(address).ok_or(Error::Mismatch(
            "code descriptor address names an absent cell",
        ))?;
        let table = if descriptors_sorted {
            let key = descriptor_key(target_source);
            pool.descriptors
                .binary_search_by_key(&key, |descriptor| descriptor_key(descriptor.source))
                .ok()
                .map(|index| &pool.descriptors[index])
        } else {
            pool.descriptors
                .iter()
                .find(|descriptor| descriptor.source == target_source)
        }
        .ok_or(Error::Mismatch(
            "code descriptor address names an absent cell",
        ))?;
        let symbol = symbol_for_machine(address.machine)
            .ok_or(Error::Mismatch("code descriptor address owner is absent"))?;
        let origin = RelocationOrigin::SemanticOperation {
            function_symbol_handle: symbol,
            operation_identity: address.operation.get(),
        };
        super::image_addresses::push_records(
            &mut records,
            address.fields,
            origin,
            table.symbol,
            0,
        )?;
    }
    Ok(records)
}
