// Encodes canonical `RSP`-relative `STMXCSR`/`LDMXCSR` instructions and
// defines Omega's baseline MXCSR control word (`OMEGA_CANONICAL_MXCSR`).

use diagnostics::Diagnostic;

// Round-to-nearest-even, all 6 SSE exception masks set (bits 7..=12), FTZ/DAZ clear.
pub const OMEGA_CANONICAL_MXCSR: u32 = 0x0000_1f80;

const fn encode_mxcsr_rsp_fixed(register_field: u8, byte_offset: u32) -> Option<([u8; 8], u8)> {
    if byte_offset == 0 {
        Some(([0x0f, 0xae, register_field | 0x04, 0x24, 0, 0, 0, 0], 4))
    } else if byte_offset <= 127 {
        Some((
            [
                0x0f,
                0xae,
                register_field | 0x44,
                0x24,
                byte_offset as u8,
                0,
                0,
                0,
            ],
            5,
        ))
    } else if byte_offset <= i32::MAX as u32 {
        let [d0, d1, d2, d3] = (byte_offset as i32).to_le_bytes();
        Some(([0x0f, 0xae, register_field | 0x84, 0x24, d0, d1, d2, d3], 8))
    } else {
        None
    }
}

pub fn encode_stmxcsr_rsp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    encode_mxcsr_rsp_displacement(0x18, byte_offset)
}

pub fn encode_ldmxcsr_rsp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    encode_mxcsr_rsp_displacement(0x10, byte_offset)
}

fn encode_mxcsr_rsp_displacement(
    register_field: u8,
    byte_offset: u32,
) -> Result<Vec<u8>, Diagnostic> {
    let (buffer, len) = encode_mxcsr_rsp_fixed(register_field, byte_offset).ok_or_else(|| {
        Diagnostic::error("RSP-relative MXCSR frame offset exceeds positive disp32")
            .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed)
    })?;
    Ok(buffer[..usize::from(len)].to_vec())
}

#[cfg(test)]
mod tests {
    use super::{
        OMEGA_CANONICAL_MXCSR, encode_ldmxcsr_rsp_displacement, encode_stmxcsr_rsp_displacement,
    };

    #[test]
    fn mxcsr_sequences_pin_nearest_gradual_masked_controls() {
        assert_eq!(OMEGA_CANONICAL_MXCSR, 0x1f80);
        assert_eq!(
            encode_stmxcsr_rsp_displacement(4).unwrap(),
            [0x0f, 0xae, 0x5c, 0x24, 4]
        );
        assert_eq!(
            encode_ldmxcsr_rsp_displacement(0).unwrap(),
            [0x0f, 0xae, 0x14, 0x24]
        );
    }

    #[test]
    fn mxcsr_rsp_offsets_use_signed_disp8_then_disp32() {
        assert_eq!(
            encode_stmxcsr_rsp_displacement(127).unwrap(),
            [0x0f, 0xae, 0x5c, 0x24, 127]
        );
        assert_eq!(
            encode_stmxcsr_rsp_displacement(128).unwrap(),
            [0x0f, 0xae, 0x9c, 0x24, 128, 0, 0, 0]
        );
        assert_eq!(
            encode_ldmxcsr_rsp_displacement(0x1234).unwrap(),
            [0x0f, 0xae, 0x94, 0x24, 0x34, 0x12, 0, 0]
        );
        assert!(encode_stmxcsr_rsp_displacement(0x8000_0000).is_err());
    }
}
