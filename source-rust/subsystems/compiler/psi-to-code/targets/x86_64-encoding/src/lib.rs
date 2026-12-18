// Anchor for `x86_64-encoding`: canonical x86-64 machine-code encoders and
// matching decoders for immediate port I/O, AES-NI/SHA-NI (`crypto.rs`), and
// SSE/AVX/AVX2/AVX-512 packed vector instructions (`packed_integer.rs`).
//
// Here we provide the fixed-width x86-64 sequence for an immediate port write
// (`encode_immediate_port_write` for `out dx, al`). It materializes the 16-bit
// port and 8-bit payload through caller-volatile scratch registers (`r10` and
// `r11`) using zero-extended `movabs` immediates before moving into `edx` and
// `eax`, keeping the emitted width (`IMMEDIATE_PORT_WRITE_WIDTH = 27`) constant
// across all operand values. We take the width constant from `target-x86_64` so
// the instruction form and the byte encoder always agree on the byte budget.

// Provenance and consumers: `isa-x86_64` consumes `IMMEDIATE_PORT_WRITE_WIDTH`
// and `encode_immediate_port_write` when declaring machine effects and encoding
// selected `PortWrite` instructions. No compiler stage emits an immediate port
// read; Stage 15 only decodes one (`target_x86_64::inspection`). The unit tests
// below keep a port-read encoder as the oracle for that decoder and verify
// exact byte output for representative port-write (PIC EOI `0x20`) and
// zero-extended port-read (`0x64`) operations.

#![forbid(unsafe_code)]

pub mod crypto;
pub mod packed_integer;

pub use target_x86_64::form_effects::port_write::IMMEDIATE_PORT_WRITE_WIDTH;

pub const fn encode_immediate_port_write(port: u16, value: u8) -> [u8; IMMEDIATE_PORT_WRITE_WIDTH] {
    let [p0, p1] = port.to_le_bytes();
    [
        0x49, 0xba, p0, p1, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd2, 0x49, 0xbb, value, 0, 0, 0, 0, 0,
        0, 0, 0x44, 0x89, 0xd8, 0xee,
    ]
}

#[cfg(test)]
mod tests {
    use crate::x86_64_encoding::encode_immediate_port_write;
    use target_x86_64::inspection::IMMEDIATE_PORT_READ_U8_WIDTH;

    /// `in al, dx` after loading the port into `edx` and clearing `eax`.
    fn encode_immediate_port_read_u8(port: u16) -> [u8; IMMEDIATE_PORT_READ_U8_WIDTH] {
        let mut bytes = [0_u8; IMMEDIATE_PORT_READ_U8_WIDTH];
        bytes[0..2].copy_from_slice(&[0x49, 0xba]);
        bytes[2..10].copy_from_slice(&u64::from(port).to_le_bytes());
        bytes[10..13].copy_from_slice(&[0x44, 0x89, 0xd2]);
        bytes[13..15].copy_from_slice(&[0x31, 0xc0]);
        bytes[15] = 0xec;
        bytes
    }

    #[test]
    fn pic_eoi_has_one_exact_out_instruction() {
        assert_eq!(
            encode_immediate_port_write(0x20, 0x20),
            [
                0x49, 0xba, 0x20, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd2, 0x49, 0xbb, 0x20, 0, 0, 0,
                0, 0, 0, 0, 0x44, 0x89, 0xd8, 0xee,
            ]
        );
    }

    #[test]
    fn immediate_u8_read_zero_extends_the_result_register() {
        assert_eq!(
            encode_immediate_port_read_u8(0x64),
            [
                0x49, 0xba, 0x64, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x89, 0xd2, 0x31, 0xc0, 0xec,
            ]
        );
    }

    #[test]
    fn receipt_decodes_port_and_value_from_each_emitted_instruction() {
        use target_x86_64::inspection::{
            decode_immediate_port_read_u8, decode_immediate_port_write,
        };
        for (port, value) in [(0, 0), (0x1234, 0x56), (u16::MAX, u8::MAX)] {
            let read = encode_immediate_port_read_u8(port);
            assert_eq!(decode_immediate_port_read_u8(&read), Some(port));
            for bit in 0..read.len() * 8 {
                let mut changed = read;
                changed[bit / 8] ^= 1 << (bit % 8);
                assert_ne!(decode_immediate_port_read_u8(&changed), Some(port));
            }
            let write = encode_immediate_port_write(port, value);
            assert_eq!(decode_immediate_port_write(&write), Some((port, value)));
            for bit in 0..write.len() * 8 {
                let mut changed = write;
                changed[bit / 8] ^= 1 << (bit % 8);
                assert_ne!(decode_immediate_port_write(&changed), Some((port, value)));
            }
            assert_eq!(decode_immediate_port_write(&read), None);
            assert_eq!(decode_immediate_port_read_u8(&write), None);
        }
    }
}
