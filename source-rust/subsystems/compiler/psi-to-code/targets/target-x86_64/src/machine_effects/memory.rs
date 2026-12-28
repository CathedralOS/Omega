// Declares x86-64 machine effects, operand sets, and size bounds for memory,
// frame-slot, packed-memory, bulk-byte, and `CallUnit` forms.

use register_model::{PreparedRegisterConstraintCatalog, RegisterConstraintKey};
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey, MachineBarrier,
    MachineCallEffect, MachineCleanupEffect, MachineEffectDeclaration, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, MachineLatencyKnowledge, MachineSemanticKind as Semantic,
    MachineSizeKnowledge as Size, MachineTrapBehavior,
};

pub(super) fn try_declaration(
    semantic: Semantic,
    constraint: RegisterConstraintKey,
    constraints: &PreparedRegisterConstraintCatalog,
) -> Option<Result<MachineEffectDeclaration, super::X86_64MachineEffectCatalogValidationError>> {
    let row = match constraints.catalog().constraint(constraint) {
        Some(row) => row,
        None => {
            return Some(Err(
                super::X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch,
            ));
        }
    };
    let stack_pointer = super::cached_units().rsp_view;
    let range = crate::encoder_resolved;
    let exact = Size::ExactBytes;
    let pack_bin = || MachineEncodedMemoryEffect::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };
    let pack_tern = || MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
        a_pointer_operand: 0,
        b_pointer_operand: 1,
        c_pointer_operand: 2,
        destination_pointer_operand: 3,
    };
    let vec_load = |byte_count| MachineEncodedMemoryEffect::PackedVectorLoadBytesV1 {
        pointer_operand: 0,
        byte_count,
    };
    let vec_store = |byte_count| MachineEncodedMemoryEffect::PackedVectorStoreBytesV1 {
        pointer_operand: 0,
        byte_count,
    };
    let frame_load = |byte_count| MachineEncodedMemoryEffect::ReadFrameStorageV1 {
        stack_pointer,
        byte_count,
    };
    let frame_store = |byte_count| MachineEncodedMemoryEffect::WriteFrameStorageV1 {
        stack_pointer,
        byte_count,
    };
    let ptr_read = |pointer_operand, byte_count| MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand,
        byte_count,
    };
    let ptr_write =
        |pointer_operand| MachineEncodedMemoryEffect::WritePointerV1 { pointer_operand };

    let unary_16_to_16 = MachineEncodedMemoryEffect::PackedUnary16To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_8_to_16 = MachineEncodedMemoryEffect::PackedUnary8To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_16_to_8 = MachineEncodedMemoryEffect::PackedUnary16To8BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_4_to_16 = MachineEncodedMemoryEffect::PackedUnary4To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    let unary_16_to_4 = MachineEncodedMemoryEffect::PackedUnary16To4BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };

    let (reads, writes, encoded_memory, size) = if let Some(byte_count) =
        semantic.packed_load_bytes()
    {
        (
            vec![0],
            vec![1, 2],
            ptr_read(0, byte_count),
            range(
                byte_count * 8 + (byte_count - 1) * 7,
                Some(byte_count * 9 + (byte_count - 1) * 7),
            ),
        )
    } else if let Some(byte_count) = semantic.scalar_load_bytes() {
        let size = if byte_count <= 2 {
            range(3, Some(9))
        } else {
            range(2, Some(8))
        };
        (vec![0], vec![1], ptr_read(0, byte_count), size)
    } else if let Some(byte_count) = semantic.indexed_load_bytes() {
        let (min, max) = match byte_count {
            1 | 2 => (4, 6),
            4 => (3, 5),
            _ => (4, 5),
        };
        let displacement = u16::from(matches!(
            semantic,
            Semantic::LoadIndexed8
                | Semantic::LoadIndexed16
                | Semantic::LoadIndexed32
                | Semantic::LoadIndexed64
        )) * 4;
        (
            vec![0, 1],
            vec![2],
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0,
                index_operand: 1,
                byte_count,
            },
            range(min, Some(max + displacement)),
        )
    } else {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Subset dispatch over 600+ variant ISA catalog enum; returns `None` for non-memory forms.
        match semantic {
            Semantic::AccessorScalarAccess(form) => (
                if form.write { vec![0, 1] } else { vec![0] },
                if form.write { vec![] } else { vec![1] },
                if form.write {
                    ptr_write(0)
                } else {
                    ptr_read(0, u16::from(form.bytes))
                },
                // Accessor scalar accesses delegate to `ordinary_request` (`mov`/`movzx`),
                // where 32-bit loads and 8/32-bit stores with low GPRs and zero
                // displacement encode in 2 bytes.
                match (form.write, form.bytes) {
                    (false, 1 | 2) | (true, 2) => range(3, Some(9)),
                    (false, 4) | (true, 1 | 4) => range(2, Some(8)),
                    (false | true, 8) => range(3, Some(8)),
                    _ => range(2, Some(9)),
                },
            ),
            // Packed 16-byte binary memory forms (default 15..=22 bytes).
            Semantic::PackedAddI16x8
            | Semantic::PackedSubI16x8
            | Semantic::PackedAddU8x16
            | Semantic::PackedMinI16x8
            | Semantic::PackedCmpGtI16x8
            | Semantic::PackedBitAndI16x8
            | Semantic::PackedBitAndNotI16x8
            | Semantic::PackedAddU32x4
            | Semantic::PackedBitXorU64x2
            | Semantic::PackedAddF32x4
            | Semantic::PackedCmpEqU8x16
            | Semantic::PackedCmpGtI8x16
            | Semantic::PackedBitAndU8x16
            | Semantic::PackedBitAndU32x4
            | Semantic::PackedBitAndNotU32x4
            | Semantic::PackedBitXorU32x4
            | Semantic::PackedBitOrU32x4
            | Semantic::PackedSubU8x16
            | Semantic::PackedMinU8x16
            | Semantic::PackedMaxU8x16
            | Semantic::PackedCmpEqU32x4
            | Semantic::PackedCmpGtI32x4
            | Semantic::PackedDivF32x4
            | Semantic::PackedAddF64x2
            | Semantic::PackedSubF64x2
            | Semantic::PackedMulF64x2
            | Semantic::PackedDivF64x2
            | Semantic::PackedMulHighI16x8
            | Semantic::PackedAddU64x2
            | Semantic::PackedSubU64x2
            | Semantic::PackedMaxI16x8
            | Semantic::PackedCmpEqI16x8
            | Semantic::PackedSaturatingAddU8x16
            | Semantic::PackedSaturatingSubU8x16
            | Semantic::PackedSaturatingAddI8x16
            | Semantic::PackedSaturatingSubI8x16
            | Semantic::PackedSaturatingAddI16x8
            | Semantic::PackedSaturatingSubI16x8
            | Semantic::PackedSaturatingAddU16x8
            | Semantic::PackedSaturatingSubU16x8
            | Semantic::PackedAvgU8x16
            | Semantic::PackedAvgU16x8
            | Semantic::PackedMulHighU16x8
            | Semantic::PackedMulAddWordsToI32x4
            | Semantic::PackedMulAddBytesU8I8SatToI16x8
            | Semantic::PackedSubF32x4
            | Semantic::PackedMulF32x4
            | Semantic::PackedMulI16x8
            | Semantic::PackedBitOrU8x16
            | Semantic::PackedSubI32x4 => (vec![0, 1, 2], vec![], pack_bin(), range(15, Some(22))),
            Semantic::PackedMulI32x4
            | Semantic::PackedMinI8x16
            | Semantic::PackedMaxI8x16
            | Semantic::PackedMinU16x8
            | Semantic::PackedMaxU16x8
            | Semantic::PackedMinI32x4
            | Semantic::PackedMaxI32x4
            | Semantic::PackedMinU32x4
            | Semantic::PackedMaxU32x4
            | Semantic::PackedCmpEqU64x2
            | Semantic::PackedCmpGtI64x2
            | Semantic::PackedCmpEqF32x4
            | Semantic::PackedCmpLtF32x4
            | Semantic::PackedCmpLeF32x4
            | Semantic::PackedCmpEqF64x2
            | Semantic::PackedCmpLtF64x2
            | Semantic::PackedCmpLeF64x2 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(17, Some(23)))
            }
            Semantic::PackedAesEncryptRound
            | Semantic::PackedAesEncryptLastRound
            | Semantic::PackedAesDecryptRound
            | Semantic::PackedAesDecryptLastRound
            | Semantic::PackedSha256Message1
            | Semantic::PackedSha256Message2 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(16, Some(23)))
            }
            Semantic::PackedPackI32x4PairToI16x8Saturating
            | Semantic::PackedNarrowPairI16x8ToU8x16Saturating
            | Semantic::PackedConcatU8x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(16, Some(22)))
            }
            Semantic::PackedMinF32x4
            | Semantic::PackedMaxF32x4
            | Semantic::PackedMinF64x2
            | Semantic::PackedMaxF64x2 => (vec![0, 1, 2], vec![], pack_bin(), range(46, Some(56))),
            Semantic::PackedWidenAddU8x8ToI16x8 | Semantic::PackedWidenAddLowU8x16ToI16x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(24, Some(36)))
            }
            Semantic::PackedWidenAddHighU8x16ToI16x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(32, Some(46)))
            }
            // Byte lookup normalizes indices before the shuffle and each memory operand can widen.
            Semantic::PackedTblU8x16 => (vec![0, 1, 2], vec![], pack_bin(), range(42, Some(48))),
            Semantic::PackedAlignRightBytesU8x16 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(18, Some(24)))
            }
            Semantic::PackedUdotU8x16ToU32x4 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(53, Some(59)))
            }
            Semantic::PackedAbsDiffI16x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(36, Some(42)))
            }
            Semantic::PackedMulHighRoundScaleI16x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(34, Some(40)))
            }
            Semantic::PackedClmulStepU64x2 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(28, Some(34)))
            }
            Semantic::PackedShuffleI16x8 => {
                (vec![0, 1, 2], vec![], pack_bin(), range(16, Some(26)))
            }
            Semantic::PackedShuffleGeneralI16x8 => {
                (vec![0, 1, 2], vec![3], pack_bin(), range(92, Some(114)))
            }
            // Packed 16-byte ternary memory forms.
            Semantic::PackedFmaF32x4
            | Semantic::PackedFmaF64x2
            | Semantic::PackedBitSelectF32x4 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(21, Some(40)))
            }
            Semantic::PackedTableLookup2U8x16 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(96, Some(140)))
            }
            Semantic::PackedUdotAddU8x16ToU32x4 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(64, Some(100)))
            }
            Semantic::PackedUsdotAddU8I8x16ToI32x4 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(48, Some(96)))
            }
            Semantic::PackedSdotAddI8x16ToI32x4 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(80, Some(124)))
            }
            Semantic::PackedSha256Rounds2 => {
                (vec![0, 1, 2, 3], vec![], pack_tern(), range(20, Some(28)))
            }
            // Packed 16->16 unary memory forms.
            Semantic::PackedShiftRightArithmeticI16x8
            | Semantic::PackedShiftRightArithmeticI32x4
            | Semantic::PackedShiftLeftU32x4
            | Semantic::PackedShiftRightLogicalU32x4
            | Semantic::PackedShiftLeftI16x8
            | Semantic::PackedShiftRightLogicalI16x8
            | Semantic::PackedShiftLeftU64x2
            | Semantic::PackedShiftRightLogicalU64x2
            | Semantic::PackedShiftLeftBytesU8x16
            | Semantic::PackedShiftRightBytesU8x16
            | Semantic::PackedShuffleU32x4
            | Semantic::PackedWidenLowI16x8ToI32x4
            | Semantic::PackedAbsI16x8
            | Semantic::PackedAbsI8x16
            | Semantic::PackedAbsI32x4 => (vec![0, 1], vec![], unary_16_to_16, range(13, Some(17))),
            Semantic::PackedSqrtF32x4
            | Semantic::PackedSqrtF64x2
            | Semantic::PackedConvertI32x4ToF32x4 => {
                (vec![0, 1], vec![], unary_16_to_16, range(12, Some(16)))
            }
            Semantic::PackedNegF32x4 => (vec![0, 1], vec![], unary_16_to_16, range(16, Some(32))),
            Semantic::PackedConvertF32x4ToI32x4Saturating => {
                (vec![0, 1], vec![], unary_16_to_16, range(34, Some(40)))
            }
            Semantic::PackedWidenHighI16x8ToI32x4 => {
                (vec![0, 1], vec![], unary_16_to_16, range(17, Some(21)))
            }
            Semantic::PackedRoundingShiftRightArithmeticI32x4 => {
                (vec![0, 1], vec![], unary_16_to_16, range(12, Some(31)))
            }
            Semantic::PackedDeinterleave3U8x16 => {
                (vec![0, 1], vec![], unary_16_to_16, range(180, Some(210)))
            }
            Semantic::PackedInterleave3U8x16 => {
                (vec![0, 1], vec![], unary_16_to_16, range(140, Some(152)))
            }
            Semantic::PackedDeinterleave4U8x16 => {
                (vec![0, 1], vec![], unary_16_to_16, range(102, Some(128)))
            }
            Semantic::PackedInterleave4U8x16 => {
                (vec![0, 1], vec![], unary_16_to_16, range(70, Some(86)))
            }
            Semantic::PackedInterleave4U8x8 => {
                (vec![0, 1], vec![], unary_16_to_16, range(44, Some(56)))
            }
            // Width-changing packed unary memory forms.
            Semantic::PackedWidenU8x8ToI16x8 => {
                (vec![0, 1], vec![], unary_8_to_16, range(16, Some(20)))
            }
            Semantic::PackedWidenI16x4ToI32x4 => {
                (vec![0, 1], vec![], unary_8_to_16, range(13, Some(17)))
            }
            Semantic::PackedLoadI16x4ZeroExtend => {
                (vec![0, 1], vec![], unary_8_to_16, range(8, Some(12)))
            }
            Semantic::PackedNarrowI16x8ToU8x8Saturating
            | Semantic::PackedNarrowI32x4ToI16x4Saturating => {
                (vec![0, 1], vec![], unary_16_to_8, range(12, Some(16)))
            }
            Semantic::PackedWidenU8x4ToI16x8 => {
                (vec![0, 1], vec![], unary_4_to_16, range(16, Some(20)))
            }
            Semantic::PackedWidenDupU8x4ToI16x8 => {
                (vec![0, 1], vec![], unary_4_to_16, range(17, Some(21)))
            }
            Semantic::PackedNarrowI16x8ToU8x4Saturating => {
                (vec![0, 1], vec![], unary_16_to_4, range(12, Some(16)))
            }
            Semantic::PackedMovemaskU8x16
            | Semantic::PackedMovemaskU32x4
            | Semantic::PackedMovemaskU64x2 => {
                (vec![0, 1], vec![2], unary_16_to_4, range(10, Some(15)))
            }
            // Vector register-memory loads, stores, and deinterleave/interleave transfers.
            Semantic::PackedLoad128 => (vec![0], vec![1], vec_load(16), range(4, Some(11))),
            Semantic::PackedStore128 => (vec![0, 1], vec![], vec_store(16), range(4, Some(11))),
            Semantic::PackedLoad512 => (vec![0], vec![1], vec_load(64), range(6, Some(11))),
            Semantic::PackedLoad256 => (vec![0], vec![1], vec_load(32), range(4, Some(11))),
            Semantic::PackedStore512 => (vec![0, 1], vec![], vec_store(64), range(6, Some(11))),
            Semantic::PackedStore256 => (vec![0, 1], vec![], vec_store(32), range(4, Some(11))),
            Semantic::PackedBroadcastLoad64To256 | Semantic::PackedLoad64ZeroExtend => {
                (vec![0], vec![1], vec_load(8), range(4, Some(10)))
            }
            Semantic::PackedBroadcastLoad128To256 => {
                (vec![0], vec![1], vec_load(16), range(4, Some(10)))
            }
            Semantic::PackedStore64 => (vec![0, 1], vec![], vec_store(8), range(4, Some(10))),
            Semantic::PackedLoad32ZeroExtend => (vec![0], vec![1], vec_load(4), range(4, Some(10))),
            Semantic::PackedStore32 => (vec![0, 1], vec![], vec_store(4), range(4, Some(10))),
            Semantic::PackedLoad32ZeroExtendIndexed => {
                (vec![0, 1], vec![2], vec_load(4), range(5, Some(7)))
            }
            Semantic::PackedLoad32ScaledIndexed => {
                (vec![0, 1], vec![2], vec_load(4), range(5, Some(11)))
            }
            Semantic::PackedLoad64ZeroExtendIndexed => {
                (vec![0, 1], vec![2], vec_load(8), range(5, Some(11)))
            }
            Semantic::PackedStore32Indexed => {
                (vec![0, 1, 2], vec![], vec_store(4), range(5, Some(7)))
            }
            Semantic::PackedLoad128Indexed => {
                (vec![0, 1], vec![2], vec_load(16), range(5, Some(10)))
            }
            Semantic::PackedLoad256Indexed => {
                (vec![0, 1], vec![2], vec_load(32), range(5, Some(10)))
            }
            Semantic::PackedStore64Indexed => {
                (vec![0, 1, 2], vec![], vec_store(8), range(5, Some(10)))
            }
            Semantic::PackedStore128Indexed => {
                (vec![0, 1, 2], vec![], vec_store(16), range(5, Some(10)))
            }
            Semantic::PackedStore256Indexed => {
                (vec![0, 1, 2], vec![], vec_store(32), range(5, Some(10)))
            }
            Semantic::PackedDeinterleave3U8x16MemToRegs => {
                (vec![0], vec![1, 2, 3], vec_load(48), range(165, Some(205)))
            }
            Semantic::PackedDeinterleave4U8x16MemToRegs => (
                vec![0],
                vec![1, 2, 3, 4],
                vec_load(64),
                range(91, Some(117)),
            ),
            Semantic::PackedInterleave3U8x16RegsToMem => (
                vec![0, 1, 2, 3],
                vec![],
                vec_store(48),
                range(126, Some(138)),
            ),
            Semantic::PackedInterleave4U8x16RegsToMem => (
                vec![0, 1, 2, 3, 4],
                vec![],
                vec_store(64),
                range(51, Some(67)),
            ),
            Semantic::PackedInterleave4U8x8RegsToMem => (
                vec![0, 1, 2, 3, 4],
                vec![],
                vec_store(32),
                range(25, Some(33)),
            ),
            // Bulk byte, encoded-scalar, scalar memory, frame-slot, and CallUnit forms.
            Semantic::CopyBytes | Semantic::VectorCopyBytes | Semantic::StreamingCopy => (
                vec![0, 1, 2],
                vec![3, 4],
                MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                },
                match semantic {
                    Semantic::StreamingCopy => range(138, Some(150)),
                    Semantic::VectorCopyBytes => exact(94),
                    _ => exact(60),
                },
            ),
            Semantic::ZeroBytes | Semantic::VectorZeroBytes => (
                vec![0, 1],
                vec![2],
                MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 1,
                },
                exact(if semantic == Semantic::VectorZeroBytes {
                    85
                } else {
                    54
                }),
            ),
            Semantic::LoadEncodedScalar => (
                vec![0, 1],
                vec![2, 3, 4, 5],
                MachineEncodedMemoryEffect::ReadEncodedScalarV1 {
                    pointer_operand: 0,
                    codec_operand: 1,
                },
                range(16, None),
            ),
            Semantic::StoreEncodedScalar => (
                vec![0, 1, 2],
                vec![3, 4, 5],
                MachineEncodedMemoryEffect::WriteEncodedScalarV1 {
                    pointer_operand: 0,
                    codec_operand: 1,
                },
                range(16, None),
            ),
            Semantic::ScanByteSequence => (
                vec![0, 1],
                vec![2, 3, 4],
                MachineEncodedMemoryEffect::ScanByteSequenceV1 {
                    base_pointer_operand: 0,
                    count_operand: 1,
                },
                range(13, None),
            ),
            Semantic::CompareByteSequences => (
                vec![0, 1, 2, 3],
                vec![4, 5, 6, 7],
                MachineEncodedMemoryEffect::CompareByteSequencesV1 {
                    left_base_operand: 0,
                    left_count_operand: 1,
                    right_base_operand: 2,
                    right_count_operand: 3,
                },
                range(16, None),
            ),
            Semantic::StorePacked => (vec![0, 1], vec![2], ptr_write(0), range(32, Some(83))),
            Semantic::Store => (vec![0, 1], vec![], ptr_write(0), range(2, Some(9))),
            // A u32 offset can need two disp32 LEAs and a final +1; an r12 base adds a SIB byte to all three.
            Semantic::AddressOffset => (
                vec![0],
                vec![1],
                MachineEncodedMemoryEffect::NoneV1,
                range(3, Some(8 + 8 + 5)),
            ),
            Semantic::StoreIndexed => (
                vec![0, 1, 2],
                vec![],
                MachineEncodedMemoryEffect::WriteIndexedPointerV1 {
                    pointer_operand: 0,
                    index_operand: 1,
                },
                range(3, Some(10)),
            ),
            Semantic::CompareMemI64 => (vec![0, 1], vec![], ptr_read(1, 8), range(3, Some(8))),
            Semantic::CompareMemByteImmediate => {
                (vec![0], vec![], ptr_read(0, 1), range(3, Some(9)))
            }
            Semantic::CompareMemI64Immediate => {
                (vec![0], vec![], ptr_read(0, 8), range(4, Some(12)))
            }
            Semantic::AddMemI64 => (vec![0, 1], vec![2], ptr_read(1, 8), range(3, Some(11))),
            Semantic::Store64 => (vec![0], vec![1], frame_store(8), range(4, Some(27))),
            Semantic::Load8Frame => (vec![], vec![0], frame_load(1), range(4, Some(28))),
            Semantic::Load16Frame => (vec![], vec![0], frame_load(2), range(4, Some(28))),
            Semantic::Load32Frame => (vec![], vec![0], frame_load(4), range(3, Some(27))),
            Semantic::Load64Frame => (vec![], vec![0], frame_load(8), range(4, Some(27))),
            Semantic::Store8Frame => (vec![0], vec![1], frame_store(1), range(3, Some(27))),
            Semantic::Store16Frame => (vec![0], vec![1], frame_store(2), range(4, Some(28))),
            Semantic::Store32Frame => (vec![0], vec![1], frame_store(4), range(3, Some(27))),
            Semantic::PackedLoad256Frame => (vec![], vec![0], frame_load(32), range(5, Some(11))),
            Semantic::PackedLoad512Frame => (vec![], vec![0], frame_load(64), range(7, Some(11))),
            Semantic::PackedLoad128Frame => {
                (vec![], vec![0, 1], frame_load(16), range(4, Some(30)))
            }
            Semantic::PackedStore256Frame => (vec![0], vec![], frame_store(32), range(5, Some(11))),
            Semantic::PackedStore512Frame => (vec![0], vec![], frame_store(64), range(7, Some(11))),
            Semantic::PackedStore128Frame => {
                (vec![0], vec![1], frame_store(16), range(4, Some(30)))
            }
            Semantic::LoadFloat64Frame => (vec![], vec![0, 1], frame_load(8), range(4, Some(30))),
            Semantic::StoreFloat64Frame => (vec![0], vec![1], frame_store(8), range(4, Some(30))),
            Semantic::FrameAddress => (
                vec![],
                vec![0],
                MachineEncodedMemoryEffect::NoneV1,
                range(4, Some(23)),
            ),
            Semantic::CallUnit => (
                row.operands.iter().map(|operand| operand.operand).collect(),
                vec![],
                MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                    stack_pointer,
                    byte_count: 8,
                },
                exact(5),
            ),
            _ => return None,
        }
    };
    let memory = match super::encoded_memory_summary(encoded_memory) {
        Ok(memory) => memory,
        Err(error) => return Some(Err(error)),
    };
    let is_call = semantic == Semantic::CallUnit;
    let is_pure_address = matches!(semantic, Semantic::FrameAddress | Semantic::AddressOffset);
    Some(Ok(MachineEffectDeclaration {
        semantic,
        constraint,
        memory,
        trap: if is_call || is_pure_address {
            MachineTrapBehavior::NeverV1
        } else {
            MachineTrapBehavior::MayArchitecturalFaultV1
        },
        barrier: if matches!(semantic, Semantic::AccessorScalarAccess(_)) {
            MachineBarrier::ExternalEffect
        } else if is_call {
            MachineBarrier::Call
        } else {
            MachineBarrier::None
        },
        call: if is_call {
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        } else {
            MachineCallEffect::NoneV1
        },
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size,
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects {
                external_operand_reads: reads,
                external_operand_writes: writes,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: row.implicit_uses.clone(),
                implicit_unit_defs: row.implicit_defs.clone(),
                implicit_unit_clobbers: row.clobbers.clone(),
                memory: encoded_memory,
                stack: if is_call {
                    MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                        stack_pointer,
                        return_address_byte_count: 8,
                    }
                } else {
                    MachineEncodedStackEffect::UnchangedV1
                },
                trap: if is_pure_address {
                    MachineEncodedTrapBehavior::NeverV1
                } else {
                    MachineEncodedTrapBehavior::MayArchitecturalFaultV1
                },
                control: if is_call {
                    MachineEncodedControlEffect::DirectRelativeCallV1
                } else {
                    MachineEncodedControlEffect::FallThroughV1
                },
            },
        })]),
    }))
}
