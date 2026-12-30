// Two-word internal scalar-loan descriptor geometry (`ScalarReferenceLayout`)
// and its second-word storage codec (`ScalarStorageCodec`).

use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatFormat, IntegerCarrier, IntegerSign, ScalarType,
};

// A C pointer output overwrites only the address word at offset 0 while leaving
// the codec word at offset 8 untouched; consumers authenticate that codec
// against the new endpoint before reading or writing backing storage.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ScalarReferenceLayout {
    pub address_byte_offset: u32, // Always 0.
    pub address_byte_size: u32,   // Target pointer width (4 or 8 bytes).
    pub codec_byte_offset: u32,   // Always 8, even on 32-bit targets, to keep alignment 8.
    pub codec_byte_size: u32,     // Always 8 (`u64` encoded `ScalarStorageCodec`).
    pub byte_size: u32,           // Always 16.
    pub alignment: u16,           // Always 8.
}

impl ScalarReferenceLayout {
    pub const NATIVE: Self = Self::for_pointer_width(8);

    pub const fn for_pointer_width(pointer_size: u32) -> Self {
        Self {
            address_byte_offset: 0,
            address_byte_size: pointer_size,
            codec_byte_offset: 8,
            codec_byte_size: 8,
            byte_size: 16,
            alignment: 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarStorageCodec {
    Integer {
        byte_size: u8,
        sign: IntegerSign,
    },
    BooleanBits(semantic_vocabulary::BooleanWidth),
    Address {
        byte_size: u8,
    }, // Canonical 32-bit or 64-bit address storage; grants no integer arithmetic authority.
    IeeeFloat(IeeeFloatFormat),
    Callable {
        contract: semantic_vocabulary::CallableContractId,
    },
}

impl ScalarStorageCodec {
    #[allow(non_upper_case_globals)]
    pub const Boolean: Self = Self::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    pub fn from_scalar(scalar: ScalarType) -> Option<Self> {
        Self::from_closed_scalar(scalar.try_into().ok()?)
    }

    /// A codec describes concrete backing storage. Checking types cross the
    /// fallible boundary above; a rigid width never supplies byte geometry.
    pub fn from_closed_scalar(scalar: ClosedScalarType) -> Option<Self> {
        match scalar {
            ClosedScalarType::Callable(contract) => Some(Self::Callable { contract }),
            ClosedScalarType::BooleanBits(width) => {
                (width.bits() <= 64).then_some(Self::BooleanBits(width))
            }
            ClosedScalarType::Integer(integer) => {
                if integer.is_address() && matches!(integer.bits(), 32 | 64) {
                    Some(Self::Address {
                        byte_size: (integer.bits() / 8) as u8,
                    })
                } else if integer.carrier() == IntegerCarrier::Fixed && integer.bits() <= 64 {
                    Some(Self::Integer {
                        byte_size: u8::try_from(integer.bits().div_ceil(8)).ok()?,
                        sign: integer.sign(),
                    })
                } else {
                    None
                }
            }
            ClosedScalarType::IeeeFloat(format) => Some(Self::IeeeFloat(format)),
        }
    }

    pub const fn byte_size(self) -> u8 {
        match self {
            Self::Integer { byte_size, .. } | Self::Address { byte_size } => byte_size,
            Self::BooleanBits(width) => width.bytes() as u8,
            Self::IeeeFloat(IeeeFloatFormat::Binary64) | Self::Callable { .. } => 8,
            Self::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
        }
    }

    // Bit-packed codec word: low byte carries `byte_size` (1..=8), bits 8..11
    // tag the kind (0 = unsigned int, 256 = signed int, 512 = IEEE float,
    // 1024 = bool, 2048 = address, 3072 = callable), and bits 12..64 hold the
    // nonzero `CallableContractId` for callables or non-byte Boolean bit width.
    pub const fn encode(self) -> Option<u64> {
        match self {
            Self::Integer {
                byte_size: 1..=8,
                sign: IntegerSign::Unsigned,
            } => Some(self.byte_size() as u64),
            Self::Integer {
                byte_size: 1..=8,
                sign: IntegerSign::Signed,
            } => Some(self.byte_size() as u64 | 256),
            Self::Integer { .. } => None,
            Self::Boolean => Some(1025),
            Self::BooleanBits(width) if width.bits() <= 64 => {
                Some((width.bits() as u64) << 12 | 1024 | self.byte_size() as u64)
            }
            Self::BooleanBits(_) => None,
            Self::Address { byte_size: 8 } => Some(2056),
            Self::Address { byte_size: 4 } => Some(2052),
            Self::Address { .. } => None,
            Self::IeeeFloat(IeeeFloatFormat::Binary32) => Some(516),
            Self::IeeeFloat(IeeeFloatFormat::Binary64) => Some(520),
            Self::Callable { contract } => match contract.get().checked_mul(4096) {
                Some(identity) => Some(identity | 3080),
                None => None,
            },
        }
    }

    pub fn decode(word: u64) -> Option<Self> {
        match word {
            1..=8 => Some(Self::Integer {
                byte_size: word as u8,
                sign: IntegerSign::Unsigned,
            }),
            257..=264 => Some(Self::Integer {
                byte_size: (word - 256) as u8,
                sign: IntegerSign::Signed,
            }),
            1025 => Some(Self::Boolean),
            word if word & 0xf00 == 1024 => {
                let codec = Self::BooleanBits(semantic_vocabulary::BooleanWidth::new(word >> 12)?);
                (codec.encode() == Some(word)).then_some(codec)
            }
            2056 => Some(Self::Address { byte_size: 8 }),
            2052 => Some(Self::Address { byte_size: 4 }),
            516 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary32)),
            520 => Some(Self::IeeeFloat(IeeeFloatFormat::Binary64)),
            word if word & 4095 == 3080 => semantic_vocabulary::CallableContractId::new(word >> 12)
                .map(|contract| Self::Callable { contract }),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ScalarStorageCodec;
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, IeeeFloatFormat, IntegerSign, IntegerType, MachineId,
        ScalarType, ValueId, WidthParameter,
    };

    #[test]
    fn boolean_storage_descriptors_preserve_value_bits_and_extent() {
        for bits in 1..=64 {
            let scalar = ScalarType::boolean_storage_type(bits).unwrap();
            let codec = ScalarStorageCodec::from_scalar(scalar).unwrap();
            assert_eq!(u64::from(codec.byte_size()), bits.div_ceil(8));
            let encoded = codec.encode().unwrap();
            assert_eq!(ScalarStorageCodec::decode(encoded), Some(codec));
            assert_eq!(encoded == 1025, bits == 8);
        }
        for invalid in [
            1024,
            1026,
            (8 << 12) | 1025,
            (9 << 12) | 1025,
            (65 << 12) | 1033,
        ] {
            assert_eq!(ScalarStorageCodec::decode(invalid), None);
        }
    }

    #[test]
    fn backing_codecs_retain_the_byte_extent_of_each_register_sized_integer() {
        let parameter = WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
        };
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            assert_eq!(
                ScalarStorageCodec::from_scalar(ScalarType::Integer(IntegerType::parameterized(
                    sign, parameter,
                ))),
                None
            );
            for bits in 1..=128 {
                let integer = ClosedIntegerType::new(sign, bits).unwrap();
                let scalar = ClosedScalarType::Integer(integer);
                let expected = (bits <= 64).then(|| ScalarStorageCodec::Integer {
                    byte_size: u8::try_from(bits.div_ceil(8)).unwrap(),
                    sign,
                });
                assert_eq!(ScalarStorageCodec::from_closed_scalar(scalar), expected);
                assert_eq!(
                    ScalarStorageCodec::from_scalar(scalar.as_checking()),
                    expected
                );
            }
        }
        for bits in [24, 32, 64, 128] {
            let address = ClosedScalarType::Integer(ClosedIntegerType::address(bits).unwrap());
            assert_eq!(
                ScalarStorageCodec::from_closed_scalar(address),
                match bits {
                    32 => Some(ScalarStorageCodec::Address { byte_size: 4 }),
                    64 => Some(ScalarStorageCodec::Address { byte_size: 8 }),
                    _ => None,
                }
            );
        }
        for (scalar, expected) in [
            (
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ScalarStorageCodec::Boolean,
            ),
            (
                ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
                ScalarStorageCodec::IeeeFloat(IeeeFloatFormat::Binary32),
            ),
            (
                ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                ScalarStorageCodec::IeeeFloat(IeeeFloatFormat::Binary64),
            ),
        ] {
            assert_eq!(
                ScalarStorageCodec::from_closed_scalar(scalar),
                Some(expected)
            );
            assert_eq!(
                ScalarStorageCodec::from_scalar(scalar.as_checking()),
                Some(expected)
            );
        }
    }

    #[test]
    fn callable_storage_codec_retains_the_contract_and_rejects_overflow() {
        let first = ScalarStorageCodec::Callable {
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
        };
        let second = ScalarStorageCodec::Callable {
            contract: semantic_vocabulary::CallableContractId::new(73).unwrap(),
        };
        assert_ne!(first.encode(), second.encode());
        for codec in [first, second] {
            assert_eq!(
                ScalarStorageCodec::decode(codec.encode().unwrap()),
                Some(codec)
            );
            assert_eq!(codec.byte_size(), 8);
        }
        assert_eq!(ScalarStorageCodec::decode(3080), None);
        assert_eq!(
            ScalarStorageCodec::Callable {
                contract: semantic_vocabulary::CallableContractId::new(u64::MAX).unwrap(),
            }
            .encode(),
            None
        );
    }

    #[test]
    fn codec_preserves_every_byte_aligned_integer_width_and_sign() {
        for byte_size in 1..=8 {
            for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
                let codec = ScalarStorageCodec::Integer { byte_size, sign };
                assert_eq!(
                    ScalarStorageCodec::decode(codec.encode().expect("valid codec")),
                    Some(codec)
                );
            }
        }
        assert_eq!(ScalarStorageCodec::decode(0), None);
        assert_eq!(ScalarStorageCodec::decode(9), None);
        assert_eq!(ScalarStorageCodec::decode(768), None);
        assert_ne!(ScalarStorageCodec::Boolean.encode(), Some(1));
    }

    #[test]
    fn codec_domain_rejects_reserved_bits_and_invalid_geometry() {
        let mut admitted = 0;
        for word in 0..=4096 {
            if let Some(codec) = ScalarStorageCodec::decode(word) {
                admitted += 1;
                assert_eq!(codec.encode(), Some(word));
                assert!((1..=8).contains(&codec.byte_size()));
            }
        }
        assert_eq!(admitted, 21);
        assert_eq!(
            ScalarStorageCodec::decode(2052),
            Some(ScalarStorageCodec::Address { byte_size: 4 })
        );
        assert_eq!(ScalarStorageCodec::Address { byte_size: 4 }.byte_size(), 4);
        assert_eq!(
            super::ScalarReferenceLayout::for_pointer_width(4),
            super::ScalarReferenceLayout {
                address_byte_offset: 0,
                address_byte_size: 4,
                codec_byte_offset: 8,
                codec_byte_size: 8,
                byte_size: 16,
                alignment: 8,
            }
        );
        assert_eq!(ScalarStorageCodec::decode(u64::MAX), None);
    }
}
