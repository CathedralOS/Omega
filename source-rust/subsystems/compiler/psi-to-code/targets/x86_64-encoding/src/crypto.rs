// Support module in `x86_64_encoding` for canonical register-to-register
// legacy AES-NI and SHA-NI instruction encoding and decoding.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CryptoOperation {
    AesEncryptRound,
    AesEncryptLastRound,
    AesDecryptRound,
    AesDecryptLastRound,
    AesInverseMixColumns,
    Sha256Rounds2,
    Sha256Message1,
    Sha256Message2,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CryptoInstruction {
    pub operation: CryptoOperation,
    pub destination_xmm: u8, // 0..16; also supplies the first input operand.
    pub source_xmm: u8, // 0..16; second input operand (`Sha256Rounds2` also implicitly reads XMM0).
}

impl CryptoInstruction {
    /// The destination also supplies the first input. SHA256RNDS2 additionally reads XMM0.
    pub(super) const fn encode_fixed(self) -> Option<([u8; 15], u8)> {
        if self.destination_xmm >= 16 || self.source_xmm >= 16 {
            return None;
        }
        let (aes_prefix, opcode) = match self.operation {
            CryptoOperation::AesEncryptRound => (true, 0xdc),
            CryptoOperation::AesEncryptLastRound => (true, 0xdd),
            CryptoOperation::AesDecryptRound => (true, 0xde),
            CryptoOperation::AesDecryptLastRound => (true, 0xdf),
            CryptoOperation::AesInverseMixColumns => (true, 0xdb),
            CryptoOperation::Sha256Rounds2 => (false, 0xcb),
            CryptoOperation::Sha256Message1 => (false, 0xcc),
            CryptoOperation::Sha256Message2 => (false, 0xcd),
        };
        let mut bytes = [0; 15];
        let mut offset = 0;
        if aes_prefix {
            bytes[offset] = 0x66;
            offset += 1;
        }
        let rex = 0x40 | ((self.destination_xmm >> 3) << 2) | (self.source_xmm >> 3);
        if rex != 0x40 {
            bytes[offset] = rex;
            offset += 1;
        }
        bytes[offset] = 0x0f;
        bytes[offset + 1] = 0x38;
        bytes[offset + 2] = opcode;
        bytes[offset + 3] = 0xc0 | ((self.destination_xmm & 7) << 3) | (self.source_xmm & 7);
        Some((bytes, (offset + 4) as u8))
    }

    /// Recover the operation and operands from the canonical form and return the remaining bytes.
    pub fn decode(bytes: &[u8]) -> Option<(Self, &[u8])> {
        let (aes_prefix, bytes) = match bytes {
            [0x66, remaining @ ..] => (true, remaining),
            _ => (false, bytes),
        };
        let (rex, bytes) = match bytes {
            [rex @ (0x41 | 0x44 | 0x45), remaining @ ..] => (*rex, remaining),
            _ => (0, bytes),
        };
        let [0x0f, 0x38, opcode, modrm, remaining @ ..] = bytes else {
            return None;
        };
        if modrm >> 6 != 3 {
            return None;
        }
        let operation = match (aes_prefix, opcode) {
            (true, 0xdc) => CryptoOperation::AesEncryptRound,
            (true, 0xdd) => CryptoOperation::AesEncryptLastRound,
            (true, 0xde) => CryptoOperation::AesDecryptRound,
            (true, 0xdf) => CryptoOperation::AesDecryptLastRound,
            (true, 0xdb) => CryptoOperation::AesInverseMixColumns,
            (false, 0xcb) => CryptoOperation::Sha256Rounds2,
            (false, 0xcc) => CryptoOperation::Sha256Message1,
            (false, 0xcd) => CryptoOperation::Sha256Message2,
            _ => return None,
        };
        let destination_xmm = ((rex & 4) << 1) | ((modrm >> 3) & 7);
        let source_xmm = ((rex & 1) << 3) | (modrm & 7);
        Some((
            Self {
                operation,
                destination_xmm,
                source_xmm,
            },
            remaining,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::{CryptoInstruction, CryptoOperation};
    use crate::x86_64_encoding::packed_integer::Instruction;

    #[test]
    fn crypto_register_forms_match_exact_opcodes_and_round_trip() {
        let encodings: [(CryptoOperation, &[u8]); 7] = [
            (
                CryptoOperation::AesEncryptRound,
                &[0x66, 0x45, 0x0f, 0x38, 0xdc, 0xcb],
            ),
            (
                CryptoOperation::AesEncryptLastRound,
                &[0x66, 0x45, 0x0f, 0x38, 0xdd, 0xcb],
            ),
            (
                CryptoOperation::AesDecryptRound,
                &[0x66, 0x45, 0x0f, 0x38, 0xde, 0xcb],
            ),
            (
                CryptoOperation::AesDecryptLastRound,
                &[0x66, 0x45, 0x0f, 0x38, 0xdf, 0xcb],
            ),
            (
                CryptoOperation::Sha256Rounds2,
                &[0x45, 0x0f, 0x38, 0xcb, 0xcb],
            ),
            (
                CryptoOperation::Sha256Message1,
                &[0x45, 0x0f, 0x38, 0xcc, 0xcb],
            ),
            (
                CryptoOperation::Sha256Message2,
                &[0x45, 0x0f, 0x38, 0xcd, 0xcb],
            ),
        ];
        for (operation, expected) in encodings {
            let instruction = CryptoInstruction {
                operation,
                destination_xmm: 9,
                source_xmm: 11,
            };
            let mut encoded = Vec::new();
            Instruction::Crypto(instruction)
                .encode(&mut encoded)
                .unwrap();
            assert_eq!(&encoded, expected);
            assert_eq!(
                Instruction::decode(&encoded),
                Some((Instruction::Crypto(instruction), &[][..]))
            );

            for destination_xmm in 0..16 {
                for source_xmm in 0..16 {
                    let instruction = CryptoInstruction {
                        operation,
                        destination_xmm,
                        source_xmm,
                    };
                    let (bytes, byte_count) = instruction.encode_fixed().unwrap();
                    let byte_count = usize::from(byte_count);
                    assert_eq!(
                        CryptoInstruction::decode(&bytes),
                        Some((instruction, &bytes[byte_count..]))
                    );
                    for truncated_count in 0..byte_count {
                        assert!(CryptoInstruction::decode(&bytes[..truncated_count]).is_none());
                    }
                }
            }
        }
    }

    #[test]
    fn crypto_decoder_rejects_noncanonical_forms() {
        for bytes in [
            &[0x0f, 0x38, 0xdc, 0xc0][..],
            &[0x66, 0x0f, 0x38, 0xcb, 0xc0],
            &[0x40, 0x0f, 0x38, 0xcb, 0xc0],
            &[0x0f, 0x38, 0xcb, 0x00],
        ] {
            assert!(CryptoInstruction::decode(bytes).is_none());
        }
        assert!(
            CryptoInstruction {
                operation: CryptoOperation::Sha256Rounds2,
                destination_xmm: 16,
                source_xmm: 0,
            }
            .encode_fixed()
            .is_none()
        );
    }
}
