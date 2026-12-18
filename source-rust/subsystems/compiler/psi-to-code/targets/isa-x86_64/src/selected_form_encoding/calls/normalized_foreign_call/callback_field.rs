//! Place a private callback address into one field of an outgoing foreign call.

// Emits the bitfield read-modify-write sequence that inserts one private callback-address fragment into a record container.

use calling_conventions::{MachineRegister, gpr_code};
use layout_plans::LayoutPlacementReport;

pub(super) fn append_fragment(
    bytes: &mut Vec<u8>,
    source: MachineRegister,
    root: MachineRegister,
    fragment: MachineRegister,
    container: MachineRegister,
    placement: LayoutPlacementReport,
) -> Option<()> {
    let source = gpr_code(source)?;
    let root = gpr_code(root)?;
    let fragment = gpr_code(fragment)?;
    let container = gpr_code(container)?;
    let registers = [source, root, fragment, container];
    if registers
        .iter()
        .enumerate()
        .any(|(index, register)| registers[..index].contains(register))
    {
        return None;
    }
    let layout_plans::ScalarFragment {
        container_byte_offset: offset,
        container_width_bits: container_width,
        destination_lsb,
        source_lsb,
        width,
    } = layout_plans::private_address_fragment(placement, i32::MAX as usize)?;
    let offset = u32::try_from(offset).ok()?;
    let container_bytes = (container_width / 8) as u8;
    let whole = destination_lsb == 0 && width == container_width;
    if !whole {
        // Clear the target bitfield in `container` without materializing a 64-bit mask:
        // rotate the field to bit 0, shift right then left by `width` to zero it, then rotate back.
        load(bytes, container, fragment, root, offset, container_bytes);
        shift(bytes, container, 1, destination_lsb as u8);
        shift(bytes, container, 5, width as u8);
        shift(bytes, container, 4, width as u8);
        shift(bytes, container, 0, destination_lsb as u8);
    }
    register_binary(bytes, 0x89, source, fragment);
    shift(bytes, fragment, 5, source_lsb as u8);
    if width < 64 {
        shift(bytes, fragment, 4, (64 - width) as u8);
        shift(bytes, fragment, 5, (64 - width) as u8);
    }
    shift(bytes, fragment, 4, destination_lsb as u8);
    let result = if whole {
        fragment
    } else {
        register_binary(bytes, 0x09, fragment, container);
        container
    };
    store(bytes, result, root, offset, container_bytes);
    Some(())
}

fn shift(bytes: &mut Vec<u8>, register: u8, operation: u8, amount: u8) {
    if amount != 0 {
        bytes.extend([
            0x48 | u8::from(register >= 8),
            0xc1,
            0xc0 | (operation << 3) | (register & 7),
            amount,
        ]);
    }
}

fn register_binary(bytes: &mut Vec<u8>, opcode: u8, source: u8, destination: u8) {
    bytes.extend([
        0x48 | (u8::from(source >= 8) << 2) | u8::from(destination >= 8),
        opcode,
        0xc0 | ((source & 7) << 3) | (destination & 7),
    ]);
}

fn memory(bytes: &mut Vec<u8>, opcode: &[u8], wide: bool, register: u8, root: u8, offset: u32) {
    bytes.push(0x40 | (u8::from(wide) << 3) | (u8::from(register >= 8) << 2) | u8::from(root >= 8));
    bytes.extend_from_slice(opcode);
    bytes.push(0x80 | ((register & 7) << 3) | (root & 7));
    // `rsp` and `r12` (low 3 bits == 4) require a `0x24` SIB byte for `[base + disp32]`.
    if root & 7 == 4 {
        bytes.push(0x24);
    }
    bytes.extend_from_slice(&offset.to_le_bytes());
}

fn load(bytes: &mut Vec<u8>, result: u8, temporary: u8, root: u8, offset: u32, count: u8) {
    match count {
        1 => memory(bytes, &[0x0f, 0xb6], true, result, root, offset),
        2 => memory(bytes, &[0x0f, 0xb7], true, result, root, offset),
        4 => memory(bytes, &[0x8b], false, result, root, offset),
        8 => memory(bytes, &[0x8b], true, result, root, offset),
        // Non-power-of-two container widths (e.g. 3, 5, 6, 7 bytes) load byte-by-byte in
        // little-endian order so we never read past the end of the container.
        _ => {
            register_binary(bytes, 0x31, result, result);
            for index in (0..count).rev() {
                shift(bytes, result, 4, 8);
                memory(
                    bytes,
                    &[0x0f, 0xb6],
                    true,
                    temporary,
                    root,
                    offset + u32::from(index),
                );
                register_binary(bytes, 0x09, temporary, result);
            }
        }
    }
}

fn store(bytes: &mut Vec<u8>, source: u8, root: u8, offset: u32, count: u8) {
    match count {
        1 => memory(bytes, &[0x88], false, source, root, offset),
        2 => {
            bytes.push(0x66);
            memory(bytes, &[0x89], false, source, root, offset);
        }
        4 => memory(bytes, &[0x89], false, source, root, offset),
        8 => memory(bytes, &[0x89], true, source, root, offset),
        // Non-power-of-two container widths store byte-by-byte so adjacent fields are untouched.
        _ => {
            for index in 0..count {
                memory(
                    bytes,
                    &[0x88],
                    false,
                    source,
                    root,
                    offset + u32::from(index),
                );
                if index + 1 < count {
                    shift(bytes, source, 5, 8);
                }
            }
        }
    }
}
