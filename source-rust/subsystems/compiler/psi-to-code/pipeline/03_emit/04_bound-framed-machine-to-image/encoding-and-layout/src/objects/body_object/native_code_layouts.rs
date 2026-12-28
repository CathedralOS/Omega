// Materializes per-machine native code-layout metadata tables in `.data` and
// emits the 64-bit relocations binding each descriptor to its function entry
// and code regions.

use super::ObjectFunctionLocation;
use super::{Error, refuse_symbol_collision};
use crate::code_layout::SeenMachineSet;
use crate::{
    ObjectPlan, RelocationKind, RelocationOrigin, RelocationRecord, SectionKind, SectionPlan,
    SymbolKind, SymbolPlan, SymbolSection,
};
use machine_code::PlacedImageAddress;
use machine_code::code_layout::NativeCodeLayout;
pub use published_object::sections::{NativeCodeLayoutPool, NativeLayoutObject};
use selected_instructions::SelectedImageAddressReference;
use semantic_vocabulary::MachineId;

const LINEAR_LOOKUP_LIMIT: usize = 8;

enum MachineSliceIndex<'a, T> {
    Direct(&'a [T]), // Already sorted by `MachineId`; binary search in place with zero allocation.
    SmallLinear(&'a [T]), // Unsorted but at most `LINEAR_LOOKUP_LIMIT` entries; linear scan beats sorting.
    Sorted {
        items: &'a [T],
        entries: Vec<(MachineId, usize)>, // `(machine, original_index)` sorted for binary search.
    },
}

impl<'a, T> MachineSliceIndex<'a, T> {
    fn build(items: &'a [T], machine_of: impl Fn(&T) -> MachineId) -> Self {
        if items.is_sorted_by_key(&machine_of) {
            return Self::Direct(items);
        }
        if items.len() <= LINEAR_LOOKUP_LIMIT {
            return Self::SmallLinear(items);
        }
        let mut entries: Vec<(MachineId, usize)> = items
            .iter()
            .enumerate()
            .map(|(item_index, item)| (machine_of(item), item_index))
            .collect();
        entries.sort_unstable_by_key(|&(machine, item_index)| (machine, item_index));
        Self::Sorted { items, entries }
    }

    fn find_unique(
        &self,
        machine: MachineId,
        machine_of: impl Fn(&T) -> MachineId,
    ) -> Result<&'a T, Error> {
        match self {
            Self::Direct(items) => {
                let start = items.partition_point(|item| machine_of(item) < machine);
                let Some(found) = items.get(start) else {
                    return Err(Error::Mismatch(
                        "native metadata lacks its final code layout",
                    ));
                };
                if machine_of(found) != machine {
                    return Err(Error::Mismatch(
                        "native metadata lacks its final code layout",
                    ));
                }
                if items
                    .get(start + 1)
                    .is_some_and(|next| machine_of(next) == machine)
                {
                    return Err(Error::Mismatch(
                        "native metadata has competing final code layouts",
                    ));
                }
                Ok(found)
            }
            Self::SmallLinear(items) => {
                let mut matching = items.iter().filter(|item| machine_of(item) == machine);
                let matched = matching.next().ok_or(Error::Mismatch(
                    "native metadata lacks its final code layout",
                ))?;
                if matching.next().is_some() {
                    return Err(Error::Mismatch(
                        "native metadata has competing final code layouts",
                    ));
                }
                Ok(matched)
            }
            Self::Sorted { items, entries } => {
                let start = entries.partition_point(|&(candidate, _)| candidate < machine);
                let Some(&(found_machine, item_index)) = entries.get(start) else {
                    return Err(Error::Mismatch(
                        "native metadata lacks its final code layout",
                    ));
                };
                if found_machine != machine {
                    return Err(Error::Mismatch(
                        "native metadata lacks its final code layout",
                    ));
                }
                if entries
                    .get(start + 1)
                    .is_some_and(|&(next_machine, _)| next_machine == machine)
                {
                    return Err(Error::Mismatch(
                        "native metadata has competing final code layouts",
                    ));
                }
                Ok(&items[item_index])
            }
        }
    }

    fn find_first(
        &self,
        machine: MachineId,
        machine_of: impl Fn(&T) -> MachineId,
    ) -> Option<&'a T> {
        match self {
            Self::Direct(items) => {
                let start = items.partition_point(|item| machine_of(item) < machine);
                items.get(start).filter(|item| machine_of(item) == machine)
            }
            Self::SmallLinear(items) => items.iter().find(|item| machine_of(item) == machine),
            Self::Sorted { items, entries } => {
                let start = entries.partition_point(|&(candidate, _)| candidate < machine);
                let &(found_machine, item_index) = entries.get(start)?;
                (found_machine == machine).then_some(&items[item_index])
            }
        }
    }
}

pub fn place(
    native_layouts: &[NativeCodeLayout],
    addresses: &[PlacedImageAddress],
    object: &mut ObjectPlan,
    data: &mut Vec<u8>,
) -> Result<Option<NativeCodeLayoutPool>, Error> {
    let layout_address_count = addresses
        .iter()
        .filter(|address| {
            matches!(
                address.reference,
                SelectedImageAddressReference::NativeCodeLayout { .. }
            )
        })
        .count();
    if layout_address_count == 0 {
        return Ok(None);
    }
    let data_start = data.len();
    if !data_start.is_multiple_of(8) {
        return Err(Error::Mismatch("native metadata data alignment changed"));
    }
    let mut matched_addresses = Vec::with_capacity(layout_address_count);
    matched_addresses.extend(
        addresses
            .iter()
            .filter(|address| {
                matches!(
                    address.reference,
                    SelectedImageAddressReference::NativeCodeLayout { .. }
                )
            })
            .copied(),
    );
    const LAYOUT_SYMBOL_PREFIX: &str = "omega_native_code_layout_";
    let has_existing_layout_symbol = object
        .layout
        .symbols
        .iter()
        .any(|(_, symbol)| symbol.name.starts_with(LAYOUT_SYMBOL_PREFIX));
    let native_index = MachineSliceIndex::build(native_layouts, |layout| layout.machine);
    let mut seen_machines = SeenMachineSet::default();
    let mut layouts: Vec<NativeLayoutObject> = Vec::with_capacity(matched_addresses.len());
    for address in &matched_addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            unreachable!()
        };
        if !seen_machines.insert(machine) {
            continue;
        }
        let matched = native_index.find_unique(machine, |layout| layout.machine)?;
        let layout = matched.clone();
        // On-disk `.data` record layout (8-byte aligned):
        //   [0..8]   Absolute64 -> function entry symbol (patched in `records`)
        //   [8..16]  Absolute64 -> self + 24 (start of the region array)
        //   [16..24] u64 region count
        //   [24 + i*16 .. +8]  Absolute64 -> function symbol + region offset
        //   [24 + i*16 + 8 .. +16] u64 region byte length
        let data_offset = data.len();
        let byte_count = 24usize
            .checked_add(
                layout
                    .regions
                    .len()
                    .checked_mul(16)
                    .ok_or(Error::Overflow)?,
            )
            .ok_or(Error::Overflow)?;
        data.resize(
            data_offset.checked_add(byte_count).ok_or(Error::Overflow)?,
            0,
        );
        data[data_offset + 16..data_offset + 24].copy_from_slice(
            &u64::try_from(layout.regions.len())
                .map_err(|_| Error::Overflow)?
                .to_le_bytes(),
        );
        for (ordinal, region) in layout.regions.iter().enumerate() {
            let offset = data_offset + 24 + ordinal * 16;
            data[offset + 8..offset + 16].copy_from_slice(&region.length.to_le_bytes());
        }
        let name = format!("{LAYOUT_SYMBOL_PREFIX}{}", machine.get());
        if has_existing_layout_symbol {
            refuse_symbol_collision(object, &name, "native metadata symbol collision")?;
        }
        let symbol = object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
            section: SymbolSection::Section(SectionKind::Data),
            offset: data_offset,
            size: byte_count,
            kind: SymbolKind::Object,
        });
        layouts.push(NativeLayoutObject {
            layout,
            symbol,
            data_offset,
            byte_count,
        });
    }
    let section = object
        .layout
        .sections
        .iter()
        .find(|(_, section)| section.kind == SectionKind::Data)
        .map(|(handle, _)| handle);
    if let Some(section) = section {
        object.layout.sections.get_mut(section).size = data.len();
    } else {
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Data,
            size: data.len(),
            alignment: 8,
        });
    }
    Ok(Some(NativeCodeLayoutPool {
        addresses: matched_addresses,
        layouts,
        data_start,
    }))
}

pub fn records(
    pool: &NativeCodeLayoutPool,
    functions: &[impl AsRef<ObjectFunctionLocation>],
) -> Result<Vec<RelocationRecord>, Error> {
    let layout_relocation_count: usize = pool
        .layouts
        .iter()
        .map(|descriptor| 2 + descriptor.layout.regions.len())
        .sum();
    let mut rows = Vec::with_capacity(layout_relocation_count + pool.addresses.len());
    let mut function_lookup = super::ObjectFunctionLookup::new(functions);
    for descriptor in &pool.layouts {
        let function = function_lookup
            .find(descriptor.layout.machine)
            .ok_or(Error::Mismatch(
                "native descriptor exact function is absent",
            ))?;
        let function_text_offset =
            u64::try_from(function.text_offset).map_err(|_| Error::Overflow)?;
        let mut data_pointer = |offset, symbol_handle, addend| {
            rows.push(RelocationRecord {
                origin: RelocationOrigin::Materialization {
                    object_symbol_handle: descriptor.symbol,
                },
                section: SectionKind::Data,
                offset,
                byte_width: 8,
                symbol_handle,
                addend,
                kind: RelocationKind::Absolute64,
            })
        };
        data_pointer(descriptor.data_offset, function.symbol, 0);
        data_pointer(descriptor.data_offset + 8, descriptor.symbol, 24);
        for (ordinal, region) in descriptor.layout.regions.iter().enumerate() {
            let offset = region
                .section_offset
                .checked_sub(function_text_offset)
                .ok_or(Error::Mismatch(
                    "native region is outside its selected function attribution",
                ))?;
            data_pointer(
                descriptor.data_offset + 24 + ordinal * 16,
                function.symbol,
                i64::try_from(offset).map_err(|_| Error::Overflow)?,
            );
        }
    }
    let layout_index = MachineSliceIndex::build(&pool.layouts, |row| row.layout.machine);
    for address in &pool.addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            return Err(Error::Mismatch("native address names another image object"));
        };
        let descriptor = layout_index
            .find_first(machine, |row| row.layout.machine)
            .ok_or(Error::Mismatch("native descriptor is absent"))?;
        let function = function_lookup
            .find(address.machine)
            .ok_or(Error::Mismatch("native query owner is absent"))?;
        let origin = RelocationOrigin::SemanticOperation {
            function_symbol_handle: function.symbol,
            operation_identity: address.operation.get(),
        };
        super::image_addresses::push_records(
            &mut rows,
            address.fields,
            origin,
            descriptor.symbol,
            0,
        )?;
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine_code::ImageAddressFields;
    use machine_code::code_layout::NativeCodeRegion;
    use selected_instructions::{SelectedBlockId, SelectedInstructionId};
    use semantic_vocabulary::OperationId;
    use target::NativeTarget;

    fn mk_address(owner: u64, target_machine: u64, offset: u64) -> PlacedImageAddress {
        PlacedImageAddress {
            machine: MachineId::new(owner).unwrap(),
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(0),
            operation: OperationId::new(1).unwrap(),
            reference: SelectedImageAddressReference::NativeCodeLayout {
                machine: MachineId::new(target_machine).unwrap(),
            },
            instruction_function_offset: 0,
            instruction_section_offset: offset,
            instruction_byte_count: 7,
            fields: ImageAddressFields::X86_64Relative32 {
                patch_offset: offset + 3,
            },
        }
    }

    #[test]
    fn indexed_place_and_records_preserve_order_dedup_and_reject_competing_layouts() {
        // 12 sparse MachineIds (> LINEAR_LOOKUP_LIMIT = 8) in reverse order to exercise sorted indices.
        let ids: Vec<u64> = (1..=12)
            .map(|machine_index| machine_index * 37)
            .rev()
            .collect();
        let native_layouts: Vec<NativeCodeLayout> = ids
            .iter()
            .enumerate()
            .map(|(i, &id)| NativeCodeLayout {
                machine: MachineId::new(id).unwrap(),
                entry_section_offset: (i as u64) * 64,
                regions: vec![NativeCodeRegion {
                    section_offset: (i as u64) * 64,
                    length: 16,
                }],
            })
            .collect();
        // Reference each layout twice to verify first-seen order and O(1) SeenMachineSet dedup.
        let mut addresses = Vec::new();
        for (i, &id) in ids.iter().enumerate() {
            addresses.push(mk_address(id, id, (i as u64) * 8));
            addresses.push(mk_address(id, id, (i as u64) * 8 + 4));
        }
        let mut object = ObjectPlan::with_capacity(NativeTarget::linux_x64(), 1, ids.len());
        let mut functions = Vec::new();
        for (i, &id) in ids.iter().enumerate() {
            let symbol = object.layout.symbols.insert(SymbolPlan {
                name: format!("fn_{id}").into(),
                section: SymbolSection::Section(SectionKind::Text),
                offset: i * 64,
                size: 16,
                kind: SymbolKind::Function,
            });
            functions.push(ObjectFunctionLocation {
                machine: MachineId::new(id).unwrap(),
                symbol,
                text_offset: i * 64,
                byte_count: 16,
            });
        }
        let mut data = Vec::new();
        let pool = place(&native_layouts, &addresses, &mut object, &mut data)
            .unwrap()
            .unwrap();
        assert_eq!(pool.layouts.len(), 12);
        let placed_ids: Vec<u64> = pool
            .layouts
            .iter()
            .map(|layout_row| layout_row.layout.machine.get())
            .collect();
        assert_eq!(placed_ids, ids);

        let relocs = records(&pool, &functions).unwrap();
        // 12 layouts * (2 header + 1 region) = 36 data relocs + 24 address relocs = 60.
        assert_eq!(relocs.len(), 60);

        // Competing duplicate layout for one machine must still be rejected.
        let mut dup_layouts = native_layouts.clone();
        dup_layouts.push(native_layouts[0].clone());
        let mut dup_obj = ObjectPlan::with_capacity(NativeTarget::linux_x64(), 1, 1);
        let mut dup_data = Vec::new();
        assert!(place(&dup_layouts, &addresses[..1], &mut dup_obj, &mut dup_data).is_err());

        // Pre-existing symbol collision with `omega_native_code_layout_*` must still be rejected.
        let mut col_obj = ObjectPlan::with_capacity(NativeTarget::linux_x64(), 1, 1);
        col_obj.layout.symbols.insert(SymbolPlan {
            name: format!("omega_native_code_layout_{}", ids[0]).into(),
            section: SymbolSection::Section(SectionKind::Data),
            offset: 0,
            size: 8,
            kind: SymbolKind::Object,
        });
        let mut col_data = Vec::new();
        assert!(
            place(
                &native_layouts,
                &addresses[..1],
                &mut col_obj,
                &mut col_data
            )
            .is_err()
        );
    }

    #[test]
    fn sorted_place_and_records_use_direct_binary_search_and_reject_duplicates() {
        let ids: Vec<u64> = (1..=12).map(|machine_index| machine_index * 29).collect();
        let native_layouts: Vec<NativeCodeLayout> = ids
            .iter()
            .enumerate()
            .map(|(i, &id)| NativeCodeLayout {
                machine: MachineId::new(id).unwrap(),
                entry_section_offset: (i as u64) * 64,
                regions: vec![NativeCodeRegion {
                    section_offset: (i as u64) * 64,
                    length: 16,
                }],
            })
            .collect();
        let addresses: Vec<PlacedImageAddress> = ids
            .iter()
            .enumerate()
            .map(|(i, &id)| mk_address(id, id, (i as u64) * 8))
            .collect();
        let mut object = ObjectPlan::with_capacity(NativeTarget::linux_x64(), 1, ids.len());
        let mut functions = Vec::new();
        for (i, &id) in ids.iter().enumerate() {
            let symbol = object.layout.symbols.insert(SymbolPlan {
                name: format!("fn_{id}").into(),
                section: SymbolSection::Section(SectionKind::Text),
                offset: i * 64,
                size: 16,
                kind: SymbolKind::Function,
            });
            functions.push(ObjectFunctionLocation {
                machine: MachineId::new(id).unwrap(),
                symbol,
                text_offset: i * 64,
                byte_count: 16,
            });
        }
        let mut data = Vec::new();
        let pool = place(&native_layouts, &addresses, &mut object, &mut data)
            .unwrap()
            .unwrap();
        assert_eq!(pool.layouts.len(), 12);
        let relocs = records(&pool, &functions).unwrap();
        // 12 layouts * (2 header + 1 region) = 36 data relocs + 12 address relocs = 48.
        assert_eq!(relocs.len(), 48);

        // Adjacent duplicate in sorted native_layouts must be rejected on the Direct path.
        let mut dup_sorted = native_layouts.clone();
        dup_sorted.insert(4, native_layouts[4].clone());
        let mut dup_obj = ObjectPlan::with_capacity(NativeTarget::linux_x64(), 1, 1);
        let mut dup_data = Vec::new();
        assert!(place(&dup_sorted, &addresses[4..5], &mut dup_obj, &mut dup_data).is_err());
    }
}
