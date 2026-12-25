// Pairs unresolved foreign-import call fields with their physical call custody,
// verifies import/callback relocations on readback, and wires AArch64 CPU
// feature probe calls through the object import table.

use super::{Error, ObjectFunctionLocation};
use crate::{ObjectForeignCall, ObjectPublication};
pub(super) fn placed_calls<'a>(
    source: &'a ObjectPublication,
    functions: &[impl AsRef<ObjectFunctionLocation>],
    calls: &'a [ObjectForeignCall],
) -> Result<Vec<crate::PlacedImportCall<'a>>, Error> {
    let import_call_count = calls
        .iter()
        .filter(|call| call.binding.import_locator().is_some())
        .count();
    let fields = &source.object().unresolved_normalized_foreign_calls;
    if fields.len() != import_call_count {
        return Err(Error::Mismatch("fragment import field roster changed"));
    }
    if fields.is_empty() {
        return Ok(Vec::new());
    }
    // Index import calls by `(machine, text_offset)` when there are multiple
    // fields so matching stays O((F + C) log C) instead of O(F * C).
    let indexed = (fields.len() > 1 && calls.len() > 8).then(|| {
        let mut rows: Vec<(semantic_vocabulary::MachineId, u64, usize)> = calls
            .iter()
            .enumerate()
            .filter_map(|(call_index, call)| {
                call.binding.import_locator()?;
                let text_offset = u64::try_from(call.text_offset).ok()?;
                Some((call.machine, text_offset, call_index))
            })
            .collect();
        rows.sort_unstable_by_key(|&(machine, offset, _)| (machine, offset));
        rows
    });
    let mut placed = Vec::with_capacity(fields.len());
    let mut function_lookup = super::ObjectFunctionLookup::new(functions);
    for row in fields {
        let field = &row.resolution;
        let (call, locator) = if let Some(index) = indexed.as_deref() {
            let key = (field.caller, field.field_section_offset);
            let start = index.partition_point(|&(machine, offset, _)| (machine, offset) < key);
            let owner = target_vocabulary::CallSiteOwner::from(field.invocation_site);
            let mut matches = index[start..]
                .iter()
                .take_while(|&&(machine, offset, _)| (machine, offset) == key)
                .filter_map(|&(_, _, call_index)| {
                    let call = &calls[call_index];
                    let locator = call.binding.import_locator()?;
                    (call.owner == owner).then_some((call, locator))
                });
            match (matches.next(), matches.next()) {
                (Some(found), None) => found,
                _ => {
                    return Err(Error::Mismatch(
                        "fragment import field lacks unique call custody",
                    ));
                }
            }
        } else {
            call_for_import_field(calls, field)?
        };
        let function = function_lookup
            .find(field.caller)
            .ok_or(Error::Mismatch("fragment import caller is absent"))?;
        placed.push(crate::PlacedImportCall {
            field,
            caller_symbol: function.symbol,
            locator,
            callbacks: &call.callback_addresses,
        });
    }
    Ok(placed)
}

pub fn call_for_import_field<'a>(
    calls: &'a [ObjectForeignCall],
    field: &machine_code::PlacedNormalizedForeignCallResolution,
) -> Result<
    (
        &'a ObjectForeignCall,
        target::NormalizedImportLocatorRef<'a>,
    ),
    Error,
> {
    let mut matches = calls.iter().filter_map(|call| {
        let locator = call.binding.import_locator()?;
        (call.machine == field.caller
            && call.owner == target_vocabulary::CallSiteOwner::from(field.invocation_site)
            && u64::try_from(call.text_offset) == Ok(field.field_section_offset))
        .then_some((call, locator))
    });
    match (matches.next(), matches.next()) {
        (Some(call), None) => Ok(call),
        _ => Err(Error::Mismatch(
            "fragment import field lacks unique call custody",
        )),
    }
}

/// Read the import and callback patch fields directly from the relocation
/// table. The encoder emits these before literal, descriptor and private-address
/// relocations. Resolve the expected fields independently from physical calls.
#[cfg(feature = "test-support")]
pub fn readback(
    source: &ObjectPublication,
    object: &crate::ObjectPlan,
    relocations: &crate::RelocationPlan,
    functions: &[impl AsRef<ObjectFunctionLocation>],
) -> Result<Vec<ObjectForeignCall>, Error> {
    use super::host;
    use crate::{
        RelocationKind, SectionKind, invocation_relocation_origin, object_function_reference,
        object_symbol_handle_by_import_locator,
    };
    use machine_code::CallbackAddressEncoding;
    let calls = crate::derive_normalized_foreign_call_custody(
        source
            .emission_facts()
            .physical
            .foreign_calls
            .as_ref()
            .map_err(|error| Error::ForeignCalls(error.clone().into()))?,
        source.text(),
    )
    .map_err(Error::ForeignCalls)?;
    let fields = &source.object().unresolved_normalized_foreign_calls;
    let import_call_count = calls
        .iter()
        .filter(|call| call.binding.import_locator().is_some())
        .count();
    if import_call_count != fields.len() {
        return Err(Error::Mismatch("fragment import field roster changed"));
    }
    let mut records = relocations.records();
    let mut function_lookup = super::ObjectFunctionLookup::new(functions);
    for row in fields {
        let field = &row.resolution;
        let (call, locator) = call_for_import_field(&calls, field)?;
        let function = function_lookup
            .find(field.caller)
            .ok_or(Error::Mismatch("fragment import caller is absent"))?;
        let origin = invocation_relocation_origin(function.symbol, field.invocation_site);
        for callback in &call.callback_addresses {
            let Some((callback_symbol, _)) =
                object_function_reference(object, callback.target.callback_function)
            else {
                return Err(Error::Mismatch(
                    "fragment import callback private function is missing",
                ));
            };
            let mut replay_callback_relocation =
                |relocation_offset: usize, kind: RelocationKind| -> Result<(), Error> {
                    let offset = function
                        .text_offset
                        .checked_add(relocation_offset)
                        .ok_or(Error::Overflow)?;
                    let Some((_, relocation)) = records.next() else {
                        return Err(Error::Mismatch("fragment import relocation roster changed"));
                    };
                    if relocation.origin != origin
                        || relocation.section != SectionKind::Text
                        || relocation.offset != offset
                        || relocation.byte_width != 4
                        || relocation.symbol_handle != callback_symbol
                        || relocation.addend != 0
                        || relocation.kind != kind
                    {
                        return Err(Error::Mismatch(
                            "fragment import callback relocation differs",
                        ));
                    }
                    Ok(())
                };
            match callback.encoding {
                CallbackAddressEncoding::X86_64Relative32 { relocation_offset } => {
                    replay_callback_relocation(relocation_offset, RelocationKind::X86_64Relative32)?
                }
                CallbackAddressEncoding::Aarch64PageAddress {
                    page_relocation_offset,
                    page_offset_relocation_offset,
                } => {
                    replay_callback_relocation(
                        page_relocation_offset,
                        RelocationKind::Aarch64Page21,
                    )?;
                    replay_callback_relocation(
                        page_offset_relocation_offset,
                        RelocationKind::Aarch64PageOffset12,
                    )?;
                }
            }
        }
        let symbol = object_symbol_handle_by_import_locator(object, locator);
        let Some((_, relocation)) = records.next() else {
            return Err(Error::Mismatch("fragment import relocation roster changed"));
        };
        if !object.layout.symbols.is_valid(symbol)
            || relocation.origin != origin
            || relocation.section != SectionKind::Text
            || relocation.offset != host(field.field_section_offset)?
            || relocation.byte_width != usize::from(field.field_byte_width)
            || relocation.addend != field.addend
            || relocation.kind != RelocationKind::from(field.kind)
            || relocation.symbol_handle != symbol
        {
            return Err(Error::Mismatch(
                "fragment import relocation differs from source call",
            ));
        }
    }
    Ok(calls)
}

/// Each selected AArch64 probe owns one BL field. Resolve it through the
/// ordinary object import table, sharing any existing matching symbol.
pub(super) fn cpu_probes(
    source: &ObjectPublication,
    functions: &[ObjectFunctionLocation],
    object: &mut native_object::ObjectPlan,
    relocations: &mut native_object::RelocationPlan,
) -> Result<(), Error> {
    if source.text().target.architecture != target::Architecture::Aarch64 {
        return Ok(());
    }
    let mut imported = None;
    for (placed, function) in source.text().functions.iter().zip(functions) {
        for span in placed.instructions().filter(|span| {
            span.alternative.family
                == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe
        }) {
            let symbol = if let Some(symbol) = imported {
                symbol
            } else {
                let locator = physical_recipes::imports::cpu_probe(source.text().target)
                    .map_err(Error::Mismatch)?;
                let existing =
                    native_object::object_symbol_handle_by_foreign_locator(object, &locator);
                let symbol = if object.layout.symbols.is_valid(existing) {
                    existing
                } else {
                    object.layout.insert_import(
                        native_object::normalized_foreign_import_symbol_name(&locator),
                        &locator,
                    )
                };
                imported = Some(symbol);
                symbol
            };
            let offset = super::host(span.section_offset)?
                .checked_add(isa_aarch64::PROBE_CALL_OFFSET)
                .ok_or(Error::Overflow)?;
            relocations.push_record(native_object::RelocationRecord {
                origin: native_object::RelocationOrigin::Instruction {
                    function_symbol_handle: function.symbol,
                    selected_instruction_index: span.instruction.0,
                },
                section: native_object::SectionKind::Text,
                offset,
                byte_width: 4,
                symbol_handle: symbol,
                addend: 0,
                kind: native_object::RelocationKind::Aarch64Branch26,
            });
        }
    }
    Ok(())
}
