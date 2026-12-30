// Packs quoted byte literals into an aligned, deduplicated pool appended to `.text`
// and builds the `.text` relocations that point at each literal's pool offset.

use super::{Error, ObjectFunctionLocation};
use crate::{
    ObjectByteLiteralAddress, ObjectByteLiteralPool, ObjectPlan, ObjectPublication,
    RelocationOrigin, RelocationRecord, SectionKind, SymbolKind, SymbolPlan, SymbolSection,
};
use machine_code::PlacedImageAddress;
pub use published_object::BYTE_LITERAL_POOL_SYMBOL_NAME as POOL_SYMBOL_NAME;
// Executable images place `.text` at >= 64-byte alignment (4 KiB / 16 KiB on
// PE/ELF, 64 bytes on Mach-O and composed private objects), so literals up to
// 64-byte alignment land at exact cache-line-aligned image addresses without
// widening the per-ISA instruction-placement section alignment.
const MAX_LITERAL_ALIGNMENT: usize = 64;
const POOL_END_ALIGNMENT: usize = 16;

/// Promote `>= 16`/`32`/`64`-byte literals to 16/32/64-byte alignment so SIMD
/// constant tables (`[u8; 16]`, `[i32; 8]`, `[i32; 48]`, etc.) never cross a
/// 64-byte cache line on Zen 4 / AVX2 / NEON loads even when their element
/// alignment is 1 or 4 bytes.
fn effective_literal_alignment(byte_count: usize, declared_alignment: usize) -> usize {
    let size_alignment = if byte_count >= 64 {
        64
    } else if byte_count >= 32 {
        32
    } else if byte_count >= 16 {
        16
    } else {
        1
    };
    declared_alignment.max(size_alignment)
}

pub(super) fn place(
    source: &ObjectPublication,
    object: &mut ObjectPlan,
    text_bytes: &mut std::borrow::Cow<'_, [u8]>,
) -> Result<Option<ObjectByteLiteralPool>, Error> {
    let Some((pool_bytes, addresses)) = pool_contents(source, text_bytes.len())? else {
        return Ok(None);
    };
    let text_offset = text_bytes.len();
    if object
        .layout
        .symbols
        .iter()
        .any(|(_, symbol)| symbol.name.as_ref() == POOL_SYMBOL_NAME)
    {
        return Err(Error::Mismatch("byte-literal pool symbol name collision"));
    }
    let symbol = object.layout.symbols.insert(SymbolPlan {
        name: POOL_SYMBOL_NAME.into(),
        section: SymbolSection::Section(SectionKind::Text),
        offset: text_offset,
        size: pool_bytes.len(),
        kind: SymbolKind::Object,
    });
    append_pool(text_bytes, &pool_bytes)?;
    Ok(Some(ObjectByteLiteralPool {
        symbol,
        text_offset,
        byte_count: pool_bytes.len(),
        addresses,
    }))
}

pub fn records(
    pool: &ObjectByteLiteralPool,
    functions: &[impl AsRef<ObjectFunctionLocation>],
) -> Result<Vec<RelocationRecord>, Error> {
    let mut rows = Vec::with_capacity(pool.addresses.len());
    let mut function_lookup = super::ObjectFunctionLookup::new(functions);
    for address in &pool.addresses {
        push_expected_records(&mut rows, pool, address, &mut function_lookup)?;
    }
    Ok(rows)
}

fn push_expected_records(
    out: &mut Vec<RelocationRecord>,
    pool: &ObjectByteLiteralPool,
    address: &ObjectByteLiteralAddress,
    function_lookup: &mut super::ObjectFunctionLookup<'_, impl AsRef<ObjectFunctionLocation>>,
) -> Result<(), Error> {
    let function = function_lookup
        .find(address.machine)
        .ok_or(Error::Mismatch("byte-literal address owner is absent"))?;
    let origin = RelocationOrigin::SemanticOperation {
        function_symbol_handle: function.symbol,
        operation_identity: address.literal.operation.get(),
    };
    let addend = i64::try_from(address.pool_offset).map_err(|_| Error::Overflow)?;
    super::image_addresses::push_records(out, address.fields, origin, pool.symbol, addend)
}

pub fn pool_contents(
    source: &ObjectPublication,
    text_offset: usize,
) -> Result<Option<(Vec<u8>, Vec<ObjectByteLiteralAddress>)>, Error> {
    let placed = source
        .text()
        .unresolved_image_addresses
        .iter()
        .filter_map(|row| row.byte_literal().map(|literal| (row, literal)))
        .collect::<Vec<_>>();
    if placed.is_empty() {
        return Ok(None);
    }
    let literals = placed
        .iter()
        .map(|(row, _)| literal_octets(source, row))
        .collect::<Result<Vec<_>, _>>()?;
    let (pool, offsets) = pack_octets(&literals, text_offset)?;
    let addresses = placed
        .iter()
        .zip(literals.iter().zip(offsets))
        .map(
            |((row, literal), ((octets, _), pool_offset))| ObjectByteLiteralAddress {
                machine: row.machine,
                literal: *literal,
                fields: row.fields,
                pool_offset,
                byte_count: octets.len(),
            },
        )
        .collect();
    Ok(Some((pool, addresses)))
}

fn hash_octets(octets: &[u8]) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in octets {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash as usize
}

/// Packs each literal at an image position aligned to its element alignment (at most the
/// pool's own alignment, which the text section also honors). Identical octets share an
/// entry when that entry is already aligned enough.
fn pack_octets(
    literals: &[(&[u8], usize)],
    text_offset: usize,
) -> Result<(Vec<u8>, Vec<usize>), Error> {
    let mut pool = Vec::new();
    let mut entries = Vec::<(&[u8], usize)>::with_capacity(literals.len());
    let bucket_count = literals.len().saturating_mul(2).next_power_of_two().max(16);
    let bucket_mask = bucket_count - 1;
    let mut buckets = vec![usize::MAX; bucket_count];
    let mut offsets = Vec::with_capacity(literals.len());
    for &(octets, alignment) in literals {
        if !alignment.is_power_of_two() || alignment > MAX_LITERAL_ALIGNMENT {
            return Err(Error::Mismatch("literal alignment exceeds the pool's"));
        }
        let effective_alignment = effective_literal_alignment(octets.len(), alignment);
        let aligned = |offset: usize| (text_offset + offset).is_multiple_of(effective_alignment);
        let mut slot = hash_octets(octets) & bucket_mask;
        let existing_entry = loop {
            let entry_index = buckets[slot];
            if entry_index == usize::MAX {
                break None;
            }
            if entries[entry_index].0 == octets {
                break Some(entry_index);
            }
            slot = (slot + 1) & bucket_mask;
        };
        let offset = match existing_entry {
            // Reuse an identical byte sequence only if its existing offset already
            // satisfies this site's effective alignment; otherwise emit a newly
            // aligned copy and update the slot so stricter subsequent lookups can reuse it.
            Some(entry_index) if aligned(entries[entry_index].1) => entries[entry_index].1,
            found => {
                let offset = (text_offset + pool.len())
                    .checked_next_multiple_of(effective_alignment)
                    .ok_or(Error::Overflow)?
                    - text_offset;
                pool.resize(offset, 0);
                pool.extend_from_slice(octets);
                match found {
                    Some(entry_index) => entries[entry_index].1 = offset,
                    None => {
                        let entry_index = entries.len();
                        entries.push((octets, offset));
                        buckets[slot] = entry_index;
                    }
                }
                offset
            }
        };
        offsets.push(offset);
    }
    // Reserve at least one aligned granule even when every literal is empty so
    // the pool symbol owns non-zero size and cannot alias a following symbol.
    let end = text_offset
        .checked_add(pool.len().max(1))
        .and_then(|end| end.checked_next_multiple_of(POOL_END_ALIGNMENT))
        .ok_or(Error::Overflow)?;
    pool.resize(end - text_offset, 0);
    Ok((pool, offsets))
}

/// The exact quoted bytes named by a retained literal address.
fn literal_octets<'a>(
    source: &'a ObjectPublication,
    row: &PlacedImageAddress,
) -> Result<(&'a [u8], usize), Error> {
    let literal = row
        .byte_literal()
        .ok_or(Error::Mismatch("non-literal address in literal pool"))?;
    // Inlined literals record the caller's call site in `row.operation` while
    // their bytes live under the callee's publication facts, so only direct
    // literals must match `row.operation == literal.operation`.
    if !row.is_inlined_byte_literal() && row.operation != literal.operation {
        return Err(Error::Mismatch("literal address operation changed"));
    }
    let current = source
        .emission_facts()
        .physical
        .contracts
        .publication()
        .function(row.byte_literal_owner())
        .ok_or(Error::Mismatch("current function has no publication facts"))?;
    let quoted = quoted_literal(current, literal.operation, literal.place)?;
    Ok((quoted.bytes.as_ref(), usize::from(quoted.alignment)))
}

fn quoted_literal(
    current: &target_vocabulary::NativeFunctionPublication,
    operation: semantic_vocabulary::OperationId,
    place: semantic_vocabulary::PlaceId,
) -> Result<&target_vocabulary::NativeByteLiteral, Error> {
    current
        .byte_literal(operation)
        .filter(|quoted| quoted.place == place)
        .ok_or(Error::Mismatch(
            "byte-literal address names no unique retained literal",
        ))
}

#[cfg(test)]
fn quoted_octets(
    current: &target_vocabulary::NativeFunctionPublication,
    operation: semantic_vocabulary::OperationId,
    place: semantic_vocabulary::PlaceId,
) -> Result<&[u8], Error> {
    Ok(quoted_literal(current, operation, place)?.bytes.as_ref())
}

fn append_pool(
    text_bytes: &mut std::borrow::Cow<'_, [u8]>,
    pool_bytes: &[u8],
) -> Result<(), Error> {
    let text_offset = text_bytes.len();
    if !pool_bytes.is_empty() {
        if let std::borrow::Cow::Borrowed(original) = text_bytes {
            let mut combined = Vec::with_capacity(
                text_offset
                    .checked_add(pool_bytes.len())
                    .ok_or(Error::Overflow)?,
            );
            combined.extend_from_slice(original);
            *text_bytes = std::borrow::Cow::Owned(combined);
        }
        text_bytes.to_mut().extend_from_slice(pool_bytes);
    }

    Ok(())
}

#[test]
fn literal_append_preserves_borrow_until_first_byte() {
    use std::borrow::Cow;
    let code = [0xc3; 16];
    let mut text = Cow::Borrowed(&code[..]);
    append_pool(&mut text, &[]).unwrap();
    assert!(matches!(text, Cow::Borrowed(_)));
    assert_eq!(text.as_ptr(), code.as_ptr());
    append_pool(&mut text, b"literal!").unwrap();
    assert_eq!(&text[..16], &code);
    assert_eq!(&text[16..], b"literal!");
}

#[cfg(test)]
mod tests {
    use super::{pack_octets, quoted_octets};

    #[test]
    fn current_literal_lookup_keeps_exact_bytes_and_refuses_another_place_or_operation() {
        use machine_code::SemanticCodeSite;
        use semantic_vocabulary::{MachineId, OperationId, PlaceId};
        use target_vocabulary::{
            NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts,
        };
        let operation = OperationId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let facts = NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                call_targets: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                operation_count: 1,
                sites: vec![(SemanticCodeSite::Operation(operation), 0)],
                byte_literals: vec![NativeByteLiteral {
                    operation,
                    place,
                    alignment: 1,
                    bytes: std::sync::Arc::from(b"exact\0octets".as_slice()),
                }],
            }],
            Default::default(),
        )
        .unwrap();
        let function = &facts.functions()[0];
        assert_eq!(
            quoted_octets(function, operation, place).unwrap(),
            b"exact\0octets"
        );
        assert!(quoted_octets(function, OperationId::new(2).unwrap(), place).is_err());
        assert!(quoted_octets(function, operation, PlaceId::new(2).unwrap()).is_err());
        let mut empty = function.clone();
        empty.byte_literals[0].bytes = std::sync::Arc::from([]);
        let empty = NativePublicationFacts::seal(vec![empty], Default::default()).unwrap();
        assert_eq!(
            quoted_octets(&empty.functions()[0], operation, place).unwrap(),
            b""
        );
    }

    #[test]
    fn identical_octets_share_one_entry_and_the_pool_ends_aligned() {
        let (pool, offsets) = pack_octets(
            &[
                (b"Door".as_slice(), 1),
                (b"Gate".as_slice(), 1),
                (b"Door".as_slice(), 1),
            ],
            20,
        )
        .unwrap();
        assert_eq!(offsets, [0, 4, 0]);
        assert_eq!(&pool[..8], b"DoorGate");
        assert_eq!((20 + pool.len()) % 16, 0);
        assert!(pool[8..].iter().all(|byte| *byte == 0));
    }

    #[test]
    fn empty_literals_still_own_one_aligned_granule() {
        let (pool, offsets) = pack_octets(&[(b"".as_slice(), 1)], 32).unwrap();
        assert_eq!(offsets, [0]);
        assert_eq!(pool, [0; 16]);
        let (pool, _) = pack_octets(&[(b"".as_slice(), 1)], 33).unwrap();
        assert_eq!(pool.len(), 15);
    }

    #[test]
    fn an_element_roster_starts_at_its_alignment_in_the_image() {
        let roster = 11_u32.to_le_bytes();
        let (pool, offsets) =
            pack_octets(&[(b"Gate".as_slice(), 1), (roster.as_slice(), 4)], 21).unwrap();
        assert_eq!(offsets, [0, 7]);
        assert_eq!((21 + offsets[1]) % 4, 0);
        assert_eq!(&pool[7..11], roster);
        assert!(pack_octets(&[(roster.as_slice(), 128)], 0).is_err());
    }

    #[test]
    fn vector_sized_literals_promote_to_16_32_and_64_byte_alignment() {
        let mask16 = [0x11_u8; 16];
        let table32 = [0x22_u8; 32];
        let table64 = [0x33_u8; 64];
        let text_offset = 20;
        let (pool, offsets) = pack_octets(
            &[
                (b"tag".as_slice(), 1),
                (mask16.as_slice(), 1),
                (table32.as_slice(), 4),
                (table64.as_slice(), 4),
                (table32.as_slice(), 4),
            ],
            text_offset,
        )
        .unwrap();
        assert_eq!((text_offset + offsets[1]) % 16, 0);
        assert_eq!((text_offset + offsets[2]) % 32, 0);
        assert_eq!((text_offset + offsets[3]) % 64, 0);
        assert_eq!(
            offsets[4], offsets[2],
            "aligned duplicate table must deduplicate"
        );
        assert_eq!(&pool[offsets[1]..offsets[1] + 16], &mask16);
        assert_eq!(&pool[offsets[2]..offsets[2] + 32], &table32);
        assert_eq!(&pool[offsets[3]..offsets[3] + 64], &table64);
    }

    #[test]
    fn quoted_literal_carries_retained_alignment_into_pool_packing() {
        use machine_code::SemanticCodeSite;
        use semantic_vocabulary::{MachineId, OperationId, PlaceId};
        use target_vocabulary::{
            NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts,
        };
        let op1 = OperationId::new(1).unwrap();
        let op2 = OperationId::new(2).unwrap();
        let place1 = PlaceId::new(1).unwrap();
        let place2 = PlaceId::new(2).unwrap();
        let facts = NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                call_targets: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                operation_count: 2,
                sites: vec![
                    (SemanticCodeSite::Operation(op1), 0),
                    (SemanticCodeSite::Operation(op2), 1),
                ],
                byte_literals: vec![
                    NativeByteLiteral {
                        operation: op1,
                        place: place1,
                        alignment: 1,
                        bytes: std::sync::Arc::from(b"tag".as_slice()),
                    },
                    NativeByteLiteral {
                        operation: op2,
                        place: place2,
                        alignment: 8,
                        bytes: std::sync::Arc::from(42_u64.to_le_bytes().as_slice()),
                    },
                ],
            }],
            Default::default(),
        )
        .unwrap();
        let function = &facts.functions()[0];
        let first_literal = super::quoted_literal(function, op1, place1).unwrap();
        let second_literal = super::quoted_literal(function, op2, place2).unwrap();
        let (pool, offsets) = pack_octets(
            &[
                (
                    first_literal.bytes.as_ref(),
                    usize::from(first_literal.alignment),
                ),
                (
                    second_literal.bytes.as_ref(),
                    usize::from(second_literal.alignment),
                ),
            ],
            16,
        )
        .unwrap();
        assert_eq!(offsets, [0, 8]);
        assert_eq!(&pool[8..16], &42_u64.to_le_bytes());
    }

    #[test]
    fn placed_inlined_byte_literal_names_callee_owner_while_direct_names_caller() {
        use machine_code::{ByteLiteralReference, ImageAddressFields, PlacedImageAddress};
        use selected_instructions::{
            SelectedBlockId, SelectedImageAddressReference, SelectedInstructionId,
        };
        use semantic_vocabulary::{MachineId, OperationId, PlaceId};

        let caller = MachineId::new(1).unwrap();
        let callee = MachineId::new(2).unwrap();
        let call_op = OperationId::new(10).unwrap();
        let lit_op = OperationId::new(20).unwrap();
        let lit_place = PlaceId::new(3).unwrap();

        let direct = PlacedImageAddress {
            machine: caller,
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(0),
            reference: SelectedImageAddressReference::ByteLiteral {
                operation: lit_op,
                place: lit_place,
            },
            operation: lit_op,
            instruction_function_offset: 0,
            instruction_section_offset: 0,
            instruction_byte_count: 7,
            fields: ImageAddressFields::X86_64Relative32 { patch_offset: 3 },
        };
        assert!(!direct.is_inlined_byte_literal());
        assert_eq!(direct.byte_literal_owner(), caller);
        assert_eq!(
            direct.byte_literal(),
            Some(ByteLiteralReference {
                operation: lit_op,
                place: lit_place,
            })
        );

        let inlined = PlacedImageAddress {
            machine: caller,
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(1),
            reference: SelectedImageAddressReference::InlinedByteLiteral {
                owner: callee,
                operation: lit_op,
                place: lit_place,
            },
            operation: call_op,
            instruction_function_offset: 7,
            instruction_section_offset: 7,
            instruction_byte_count: 7,
            fields: ImageAddressFields::X86_64Relative32 { patch_offset: 10 },
        };
        assert!(inlined.is_inlined_byte_literal());
        assert_eq!(inlined.byte_literal_owner(), callee);
        assert_eq!(
            inlined.byte_literal(),
            Some(ByteLiteralReference {
                operation: lit_op,
                place: lit_place,
            })
        );
    }
}
