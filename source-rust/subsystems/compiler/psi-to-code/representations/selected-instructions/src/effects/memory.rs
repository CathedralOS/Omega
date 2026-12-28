// Compact byte-encoded memory effect vocabulary (`MachineEncodedMemoryEffect`) for catalog alternatives.

use super::catalog::MachineIdentityBytes;
use crate::AtomicForm;
use register_model::RegisterViewId;

// Maximum encoded length across all variants is 13 bytes
// (`TaskRegisterActivationV1`: 1-byte tag + five `u16`s + `RegisterViewId`).
const MAX_ENCODED_MEMORY_EFFECT_BYTES: usize = 16;

trait Field: Sized {
    fn write_to(self, buffer: &mut [u8; MAX_ENCODED_MEMORY_EFFECT_BYTES], len: &mut usize);
}

impl Field for u16 {
    fn write_to(self, buffer: &mut [u8; MAX_ENCODED_MEMORY_EFFECT_BYTES], len: &mut usize) {
        buffer[*len..*len + 2].copy_from_slice(&self.to_le_bytes());
        *len += 2;
    }
}

impl Field for u32 {
    fn write_to(self, buffer: &mut [u8; MAX_ENCODED_MEMORY_EFFECT_BYTES], len: &mut usize) {
        buffer[*len..*len + 4].copy_from_slice(&self.to_le_bytes());
        *len += 4;
    }
}

impl Field for RegisterViewId {
    fn write_to(self, buffer: &mut [u8; MAX_ENCODED_MEMORY_EFFECT_BYTES], len: &mut usize) {
        self.0.write_to(buffer, len);
    }
}

impl Field for AtomicForm {
    fn write_to(self, buffer: &mut [u8; MAX_ENCODED_MEMORY_EFFECT_BYTES], len: &mut usize) {
        buffer[*len] = self.ordinal();
        *len += 1;
    }
}

// @Volatile: Explicit `#[repr(u8)]` discriminants are hashed directly into the
// catalog identity and pinned by `effects/catalog/identity/tests.rs` and the
// local unit test below. Never renumber or reuse retired tags 8 and 29.
macro_rules! memory_effects {
    ($($tag:literal => $effect:ident $( { $($field:ident: $ty:ty),+ $(,)? } )?),+ $(,)?) => {
        #[repr(u8)]
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum MachineEncodedMemoryEffect {
            $($effect $( { $($field: $ty),+ } )? = $tag,)+
        }

        impl MachineEncodedMemoryEffect {
            pub(super) fn encode(self, bytes: &mut (impl MachineIdentityBytes + ?Sized)) {
                let mut buffer = [0u8; MAX_ENCODED_MEMORY_EFFECT_BYTES];
                let mut len = 1usize;
                match self {
                    $(Self::$effect $( { $($field),+ } )? => {
                        buffer[0] = $tag;
                        $($( $field.write_to(&mut buffer, &mut len); )+)?
                    },)+
                }
                bytes.identity_bytes(&buffer[..len]);
            }
        }
    };
}

memory_effects! {
    0 => NoneV1,
    1 => ReadActivationStackV1 { stack_pointer: RegisterViewId, byte_count: u16 },
    2 => WriteReturnAddressBelowStackPointerV1 { stack_pointer: RegisterViewId, byte_count: u16 },
    3 => ReadPointerV1 { pointer_operand: u16, byte_count: u16 },
    4 => WriteFrameStorageV1 { stack_pointer: RegisterViewId, byte_count: u16 },
    5 => ReadIndexedPointerV1 { pointer_operand: u16, index_operand: u16, byte_count: u16 },
    6 => HostedWriteByteV1 { stack_pointer: RegisterViewId },
    7 => WritePointerV1 { pointer_operand: u16 },
    // Tag 8 is retired (former hosted byte-read effect) and remains unassigned.
    30 => PackedBinary16BytesV1 {
        left_pointer_operand: u16,
        right_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    31 => PackedUnary16To16BytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    32 => PackedUnary8To16BytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    33 => PackedUnary16To8BytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    34 => PackedUnary4To16BytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    35 => PackedUnary16To4BytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    36 => PackedVectorLoadBytesV1 {
        pointer_operand: u16,
        byte_count: u16,
    },
    37 => PackedVectorStoreBytesV1 {
        pointer_operand: u16,
        byte_count: u16,
    },
    38 => PackedTernary16BytesV1 {
        a_pointer_operand: u16,
        b_pointer_operand: u16,
        c_pointer_operand: u16,
        destination_pointer_operand: u16,
    },
    9 => CopyBytesV1 {
        source_pointer_operand: u16,
        destination_pointer_operand: u16,
        count_operand: u16,
    },
    10 => ReadFrameStorageV1 { stack_pointer: RegisterViewId, byte_count: u16 },
    11 => AtomicPointerV1 { pointer_operand: u16, form: AtomicForm },
    12 => TemporaryStackStorageV1 { stack_pointer: RegisterViewId, byte_count: u16 },
    13 => ScanByteSequenceV1 { base_pointer_operand: u16, count_operand: u16 },
    14 => CompareByteSequencesV1 {
        left_base_operand: u16,
        left_count_operand: u16,
        right_base_operand: u16,
        right_count_operand: u16,
    },
    15 => ZeroBytesV1 { destination_pointer_operand: u16, count_operand: u16 },
    16 => ReadEncodedScalarV1 { pointer_operand: u16, codec_operand: u16 },
    17 => WriteEncodedScalarV1 { pointer_operand: u16, codec_operand: u16 },
    18 => AtomicFenceV1,
    19 => ReadTableFieldV1 { pointer_operand: u16, byte_offset: u32 },
    20 => PrivateCallbackMaterializationV1,
    21 => WriteFixedPointerV1 { pointer_operand: u16, byte_count: u16 },
    22 => TaskRegisterActivationV1 {
        table_pointer_operand: u16,
        table_byte_count_operand: u16,
        task_pointer_operand: u16,
        selector_operand: u16,
        scratch_pointer_operand: u16,
        stack_pointer: RegisterViewId,
    },
    23 => SegmentDescriptorReloadV1 {
        table_pointer_operand: u16,
        table_byte_count_operand: u16,
        selector_operand: u16,
        scratch_pointer_operand: u16,
        stack_pointer: RegisterViewId,
    },
    24 => WriteIndexedPointerV1 {
        pointer_operand: u16,
        index_operand: u16,
    },
    25 => InstalledInterruptCpuCheckV1 {
        table_pointer_operand: u16,
        task_pointer_operand: u16,
        scratch_pointer_operand: u16,
        stack_pointer: RegisterViewId,
    },
    26 => InstalledInterruptTaskCommitV1 {
        table_pointer_operand: u16,
        task_pointer_operand: u16,
        scratch_pointer_operand: u16,
        stack_pointer: RegisterViewId,
    },
    27 => InstalledInterruptTablePublicationV1 {
        table_pointer_operand: u16,
        scratch_pointer_operand: u16,
    },
    28 => CatalogFenceV1,
}

impl MachineEncodedMemoryEffect {
    /// Maps ordinary memory, frame, bulk-byte, and packed memory effects to their
    /// summary `MachineMemoryEffect`. Dedicated/special effects return `None` so
    /// each target catalog decides explicitly whether to admit or reject them.
    pub const fn summary_effect(self) -> Option<super::catalog::MachineMemoryEffect> {
        use super::catalog::MachineMemoryEffect as Summary;
        match self {
            Self::NoneV1 => Some(Summary::NoneV1),
            Self::ReadPointerV1 { .. } | Self::ReadIndexedPointerV1 { .. } => {
                Some(Summary::ReadPointerV1)
            }
            Self::WritePointerV1 { .. } | Self::WriteIndexedPointerV1 { .. } => {
                Some(Summary::WritePointerV1)
            }
            Self::ReadFrameStorageV1 { .. } => Some(Summary::ReadFrameStorageV1),
            Self::WriteFrameStorageV1 { .. } => Some(Summary::WriteFrameStorageV1),
            Self::CopyBytesV1 { .. } => Some(Summary::CopyBytesV1),
            Self::ZeroBytesV1 { .. } => Some(Summary::ZeroBytesV1),
            Self::ReadEncodedScalarV1 { .. } => Some(Summary::ReadEncodedScalarV1),
            Self::WriteEncodedScalarV1 { .. } => Some(Summary::WriteEncodedScalarV1),
            Self::ScanByteSequenceV1 { .. } => Some(Summary::ScanByteSequenceV1),
            Self::CompareByteSequencesV1 { .. } => Some(Summary::CompareByteSequencesV1),
            Self::PackedBinary16BytesV1 { .. } => Some(Summary::PackedBinary16BytesV1),
            Self::PackedTernary16BytesV1 { .. } => Some(Summary::PackedTernary16BytesV1),
            Self::PackedVectorLoadBytesV1 { .. } => Some(Summary::PackedVectorLoadBytesV1),
            Self::PackedVectorStoreBytesV1 { .. } => Some(Summary::PackedVectorStoreBytesV1),
            Self::PackedUnary16To16BytesV1 { .. } => Some(Summary::PackedUnary16To16BytesV1),
            Self::PackedUnary8To16BytesV1 { .. } => Some(Summary::PackedUnary8To16BytesV1),
            Self::PackedUnary16To8BytesV1 { .. } => Some(Summary::PackedUnary16To8BytesV1),
            Self::PackedUnary4To16BytesV1 { .. } => Some(Summary::PackedUnary4To16BytesV1),
            Self::PackedUnary16To4BytesV1 { .. } => Some(Summary::PackedUnary16To4BytesV1),
            Self::ReadActivationStackV1 { .. }
            | Self::WriteReturnAddressBelowStackPointerV1 { .. }
            | Self::HostedWriteByteV1 { .. }
            | Self::AtomicPointerV1 { .. }
            | Self::TemporaryStackStorageV1 { .. }
            | Self::AtomicFenceV1
            | Self::ReadTableFieldV1 { .. }
            | Self::PrivateCallbackMaterializationV1
            | Self::WriteFixedPointerV1 { .. }
            | Self::TaskRegisterActivationV1 { .. }
            | Self::SegmentDescriptorReloadV1 { .. }
            | Self::InstalledInterruptCpuCheckV1 { .. }
            | Self::InstalledInterruptTaskCommitV1 { .. }
            | Self::InstalledInterruptTablePublicationV1 { .. }
            | Self::CatalogFenceV1 => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct RecordingSink {
        calls: usize,
        bytes: Vec<u8>,
    }

    impl MachineIdentityBytes for RecordingSink {
        fn identity_bytes(&mut self, bytes: &[u8]) {
            self.calls += 1;
            self.bytes.extend_from_slice(bytes);
        }
    }

    #[test]
    fn memory_effects_pack_each_variant_into_one_contiguous_buffer() {
        let sp = RegisterViewId(0x0201);
        let atomic = AtomicForm::from_ordinal(7).unwrap();
        let cases: &[(MachineEncodedMemoryEffect, u8, usize)] = &[
            (MachineEncodedMemoryEffect::NoneV1, 0, 1),
            (
                MachineEncodedMemoryEffect::ReadActivationStackV1 {
                    stack_pointer: sp,
                    byte_count: 8,
                },
                1,
                5,
            ),
            (
                MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                    stack_pointer: sp,
                    byte_count: 8,
                },
                2,
                5,
            ),
            (
                MachineEncodedMemoryEffect::ReadPointerV1 {
                    pointer_operand: 1,
                    byte_count: 8,
                },
                3,
                5,
            ),
            (
                MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                    stack_pointer: sp,
                    byte_count: 8,
                },
                4,
                5,
            ),
            (
                MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                    pointer_operand: 1,
                    index_operand: 2,
                    byte_count: 8,
                },
                5,
                7,
            ),
            (
                MachineEncodedMemoryEffect::HostedWriteByteV1 { stack_pointer: sp },
                6,
                3,
            ),
            (
                MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand: 1 },
                7,
                3,
            ),
            (
                MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                    count_operand: 3,
                },
                9,
                7,
            ),
            (
                MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                    stack_pointer: sp,
                    byte_count: 8,
                },
                10,
                5,
            ),
            (
                MachineEncodedMemoryEffect::AtomicPointerV1 {
                    pointer_operand: 1,
                    form: atomic,
                },
                11,
                4,
            ),
            (
                MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                    stack_pointer: sp,
                    byte_count: 8,
                },
                12,
                5,
            ),
            (
                MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                    base_pointer_operand: 1,
                    count_operand: 2,
                },
                13,
                5,
            ),
            (
                MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                    left_base_operand: 1,
                    left_count_operand: 2,
                    right_base_operand: 3,
                    right_count_operand: 4,
                },
                14,
                9,
            ),
            (
                MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
                15,
                5,
            ),
            (
                MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                    pointer_operand: 1,
                    codec_operand: 2,
                },
                16,
                5,
            ),
            (
                MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                    pointer_operand: 1,
                    codec_operand: 2,
                },
                17,
                5,
            ),
            (MachineEncodedMemoryEffect::AtomicFenceV1, 18, 1),
            (
                MachineEncodedMemoryEffect::ReadTableFieldV1 {
                    pointer_operand: 0x0102,
                    byte_offset: 0x0304_0506,
                },
                19,
                7,
            ),
            (
                MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1,
                20,
                1,
            ),
            (
                MachineEncodedMemoryEffect::WriteFixedPointerV1 {
                    pointer_operand: 1,
                    byte_count: 8,
                },
                21,
                5,
            ),
            (
                MachineEncodedMemoryEffect::TaskRegisterActivationV1 {
                    table_pointer_operand: 0x0201,
                    table_byte_count_operand: 0x0403,
                    task_pointer_operand: 0x0605,
                    selector_operand: 0x0807,
                    scratch_pointer_operand: 0x0A09,
                    stack_pointer: RegisterViewId(0x0C0B),
                },
                22,
                13,
            ),
            (
                MachineEncodedMemoryEffect::SegmentDescriptorReloadV1 {
                    table_pointer_operand: 1,
                    table_byte_count_operand: 2,
                    selector_operand: 3,
                    scratch_pointer_operand: 4,
                    stack_pointer: sp,
                },
                23,
                11,
            ),
            (
                MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                    pointer_operand: 1,
                    index_operand: 2,
                },
                24,
                5,
            ),
            (
                MachineEncodedMemoryEffect::InstalledInterruptCpuCheckV1 {
                    table_pointer_operand: 1,
                    task_pointer_operand: 2,
                    scratch_pointer_operand: 3,
                    stack_pointer: sp,
                },
                25,
                9,
            ),
            (
                MachineEncodedMemoryEffect::InstalledInterruptTaskCommitV1 {
                    table_pointer_operand: 1,
                    task_pointer_operand: 2,
                    scratch_pointer_operand: 3,
                    stack_pointer: sp,
                },
                26,
                9,
            ),
            (
                MachineEncodedMemoryEffect::InstalledInterruptTablePublicationV1 {
                    table_pointer_operand: 1,
                    scratch_pointer_operand: 2,
                },
                27,
                5,
            ),
            (MachineEncodedMemoryEffect::CatalogFenceV1, 28, 1),
            (
                MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
                    left_pointer_operand: 1,
                    right_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
                30,
                7,
            ),
            (
                MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                31,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                32,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                33,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                34,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                35,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
                    pointer_operand: 1,
                    byte_count: 16,
                },
                36,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
                    pointer_operand: 1,
                    byte_count: 16,
                },
                37,
                5,
            ),
            (
                MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                    a_pointer_operand: 1,
                    b_pointer_operand: 2,
                    c_pointer_operand: 3,
                    destination_pointer_operand: 4,
                },
                38,
                9,
            ),
        ];

        assert_eq!(cases.len(), 37);
        let mut seen = [false; 39];
        for &(effect, expected_tag, expected_len) in cases {
            let mut sink = RecordingSink {
                calls: 0,
                bytes: Vec::new(),
            };
            effect.encode(&mut sink);
            assert_eq!(
                sink.calls, 1,
                "expected one contiguous call for tag {expected_tag}"
            );
            assert_eq!(sink.bytes.len(), expected_len);
            assert_eq!(sink.bytes[0], expected_tag);
            assert!(!seen[expected_tag as usize]);
            seen[expected_tag as usize] = true;
            if expected_tag == 22 {
                assert_eq!(sink.bytes, vec![22, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]);
            }
        }
        assert!(
            seen.into_iter()
                .enumerate()
                .all(|(tag, was_seen)| was_seen == !matches!(tag, 8 | 29))
        );
    }
}
