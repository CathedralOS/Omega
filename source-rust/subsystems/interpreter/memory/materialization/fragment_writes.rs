// Byte-order-aware container reads and masked bit-fragment read-modify-write helpers for layout materialization.

pub(crate) use layout_plans::scalar_fragments::*;
use layout_plans::{ByteOrder, MaterializationDiagnostic};

pub(crate) fn container_range(
    container_byte_offset: u64,
    container_width_bits: u16,
    label: &str,
) -> Result<std::ops::Range<usize>, MaterializationDiagnostic> {
    let container_bytes = usize::from(container_width_bits / 8);
    let start = usize::try_from(container_byte_offset).map_err(|_| {
        MaterializationDiagnostic(
            format!("{label} offset cannot be represented on this host").into(),
        )
    })?;
    let end = start
        .checked_add(container_bytes)
        .ok_or_else(|| MaterializationDiagnostic(format!("{label} byte range overflows").into()))?;
    Ok(start..end)
}

pub(crate) fn apply_fragment(
    bytes: &mut [u8],
    byte_order: ByteOrder,
    field: &str,
    container_byte_offset: u64,
    container_width_bits: u16,
    destination_lsb: u16,
    source_lsb: u16,
    width: u16,
    source_value: u64,
) -> Result<(), MaterializationDiagnostic> {
    let range = container_range(container_byte_offset, container_width_bits, "container")?;
    let materialization_len = bytes.len();
    let container_slice = bytes.get_mut(range).ok_or_else(|| {
        MaterializationDiagnostic(
            format!(
                "symbolic field `{field}` writes outside the {materialization_len}-byte materialization"
            )
            .into(),
        )
    })?;
    // Read-modify-write only the destination bit span so sibling fields sharing the same container stay intact.
    let mut container_value = read_container(container_slice, byte_order);
    let fragment_mask = low_mask(width);
    let fragment = (source_value >> source_lsb) & fragment_mask;
    let destination_mask = fragment_mask << destination_lsb;
    container_value =
        (container_value & !destination_mask) | ((fragment << destination_lsb) & destination_mask);
    write_container(container_slice, byte_order, container_value);
    Ok(())
}

pub(crate) fn read_container(bytes: &[u8], byte_order: ByteOrder) -> u64 {
    bytes
        .iter()
        .enumerate()
        .fold(0_u64, |value, (index, byte)| {
            let shift = match byte_order {
                ByteOrder::LittleEndian => index * 8,
                ByteOrder::BigEndian => (bytes.len() - 1 - index) * 8,
            };
            value | (u64::from(*byte) << shift)
        })
}

fn write_container(bytes: &mut [u8], byte_order: ByteOrder, value: u64) {
    let byte_len = bytes.len();
    for (index, byte) in bytes.iter_mut().enumerate() {
        let shift = match byte_order {
            ByteOrder::LittleEndian => index * 8,
            ByteOrder::BigEndian => (byte_len - 1 - index) * 8,
        };
        *byte = ((value >> shift) & 0xff) as u8;
    }
}
