use crate::{
    AccessorScalarForm, AtomicForm, FloatResultPolicyForm, IeeeFloatArithmeticForm,
    SaturatingCarrier, TrappingForm,
};

use super::MachineSemanticKind;

// @Volatile: Declaration order controls `Ord`, and numeric tags are part of the
// canonical catalog identity encoding pinned by `identity/tests.rs`.
// Never reorder variants, renumber, or reuse a tag without bumping the catalog domain tag.
// Each family must also declare its implicit state, including explicit None.
// The optional architecture restricts the effect to that target.
macro_rules! with_machine_alternative_families {
    ($callback:ident $(, $arg:tt)*) => {
        $callback! {
            $($arg;)*
            GlobalDescriptorTableLoad => 259, ControlWrite;
            GlobalDescriptorTableStore => 260, ControlRead;
            FxStateSave => 419, FxSave;
            FxStateRestore => 420, FxRestore;
            PrivilegeInterruptReturn => 421, PrivilegeReturn;
            PrivilegeInterruptReturnFullContext => 424, PrivilegeReturn;
            PrivilegeSystemReturn => 422, PrivilegeReturn;
            PrivilegeSystemReturnFullContext => 425, PrivilegeReturn;
            TaskRegisterActivate => 261, ControlWrite;
            TaskRegisterRead => 262, ControlRead;
            InstalledInterruptCpuCheck => 266, ControlRead;
            InstalledInterruptTaskCommit => 267, ControlWrite;
            InstalledInterruptTablePublication => 268, ControlWrite;
            CodeSegmentReload => 263, SegmentReload;
            DataSegmentReload => 264, SegmentReload;
            SegmentSelectorRead => 265, SegmentRead;
            ControlRegisterRead => 254, ControlRead;
            ControlRegisterWrite => 255, ControlWrite;
            PortWrite => 239, None;
            SystemRegisterRead => 247, ControlRead on Aarch64;
            SystemRegisterWrite => 248, ControlWrite on Aarch64;
            PortRegisterRead => 249, None;
            PortRegisterWrite => 250, None;
            ModelSpecificRead => 251, None;
            ModelSpecificWrite => 252, None;
            ProcessorHalt => 253, None;
            SwapGsBase => 423, SegmentWrite;
            CpuFeatureProbe => 1948, None;
            TimeStampCounterRead => 507, None;
            SoftwareInterrupt => 426, None;
            InterruptControl => 256, None;
            MemoryFence => 257, None;
            CpuPause => 1902, None;
            PrefetchRead => 1903, None;
            AtomicFence => 238, None;
            AtomicAccess(form: AtomicForm) => form.machine_tag() as u16, None;
            AccessorScalarAccess(form: AccessorScalarForm) => form.machine_tag() as u16, None;
            Crash => 111, None;
            PrivilegedCrash => 269, None;
            PackedAddI16x8 => 273, None;
            PackedSubI16x8 => 274, None;
            PackedShuffleI16x8 => 275, None;
            PackedShuffleGeneralI16x8 => 276, None;
            PackedShiftRightArithmeticI16x8 => 277, None;
            PackedWidenU8x8ToI16x8 => 278, None;
            PackedNarrowI16x8ToU8x8Saturating => 279, None;
            PackedLoadI16x4ZeroExtend => 280, None;
            PackedWidenU8x4ToI16x8 => 281, None;
            PackedNarrowI16x8ToU8x4Saturating => 282, None;
            PackedAddU8x16 => 298, None;
            PackedMinI16x8 => 299, None;
            PackedCmpGtI16x8 => 300, None;
            PackedBitAndI16x8 => 301, None;
            PackedBitAndNotI16x8 => 302, None;
            PackedAbsI16x8 => 303, None;
            PackedAbsI8x16 => 545, None;
            PackedAbsI32x4 => 546, None;
            PackedSqrtF32x4 => 520, None;
            PackedSqrtF64x2 => 521, None;
            PackedConvertI32x4ToF32x4 => 554, None;
            PackedConvertF32x4ToI32x4Saturating => 555, None;
            PackedAlignRightBytesU8x16 => 558, None;
            PackedShiftLeftI16x8 => 524, None;
            PackedShiftRightLogicalI16x8 => 525, None;
            PackedShiftLeftU64x2 => 526, None;
            PackedShiftRightLogicalU64x2 => 527, None;
            PackedShiftLeftBytesU8x16 => 550, None;
            PackedShiftRightBytesU8x16 => 551, None;
            PackedShuffleU32x4 => 560, None;
            PackedLoad128 => 283, None;
            PackedStore128 => 284, None;
            PackedStore128Streaming => 2042, None;
            PackedUdotAddU8x16ToU32x4 => 664, None;
            PackedSdotAddI8x16ToI32x4 => 666, None;
            PackedUsdotAddU8I8x16ToI32x4 => 709, None;
            PackedLoad64ZeroExtend => 285, None;
            PackedStore64 => 286, None;
            PackedLoad32ZeroExtend => 287, None;
            PackedStore32 => 288, None;
            PackedLoad32ZeroExtendIndexed => 602, None;
            PackedLoad32ScaledIndexed => 1981, None;
            PackedStore32Indexed => 603, None;
            PackedLoad64ZeroExtendIndexed => 1971, None;
            PackedLoad128Indexed => 633, None;
            PackedStore128Indexed => 634, None;
            PackedLoad256Indexed => 1960, None;
            PackedStore256Indexed => 1961, None;
            PackedStore64Indexed => 1953, None;
            PackedLoad128Pair => 649, None;
            PackedStore128Pair => 650, None;
            PackedMaterializeZero => 289, None;
            PackedFromGpr64ZeroExtend => 290, None;
            PackedBroadcastGpr => 605, None;
            PackedToGpr64 => 418, None;
            PackedHighToGpr64 => 460, None;
            PackedLaneToGpr => 2033, None;
            PackedMovemaskU8x16Reg => 606, None;
            PackedMovemaskU8x32Reg => 2025, None;
            PackedMovemaskU32x4Reg => 625, None;
            PackedMovemaskU64x2Reg => 627, None;
            Float64ToVector128 => 427, None;
            Vector128ToFloat64 => 428, None;
            MaterializeScalarFloatImmediate => 430, None;
            PackedFromGpr64Pair => 291, None;
            PackedAddI16x8Reg => 292, None;
            PackedSubI16x8Reg => 293, None;
            PackedShiftRightArithmeticI16x8Reg => 294, None;
            PackedShuffleI16x8Reg => 295, None;
            PackedWidenU8x8ToI16x8Reg => 296, None;
            PackedWidenHighU8x16ToI16x8Reg => 1974, None;
            PackedNarrowI16x8ToU8x8SaturatingReg => 297, None;
            PackedAddU8x16Reg => 304, None;
            PackedMinI16x8Reg => 305, None;
            PackedCmpGtI16x8Reg => 306, None;
            PackedBitAndI16x8Reg => 307, None;
            PackedBitAndNotI16x8Reg => 308, None;
            PackedAbsI16x8Reg => 309, None;
            PackedAbsI8x16Reg => 548, None;
            PackedAbsI32x4Reg => 549, None;
            PackedSqrtF32x4Reg => 522, None;
            PackedSqrtF64x2Reg => 523, None;
            PackedConvertI32x4ToF32x4Reg => 556, None;
            PackedConvertF16x4ToF32x4Reg => 711, None;
            PackedConvertF32x4ToF16x4Reg => 712, None;
            PackedConvertF32x4ToI32x4SaturatingReg => 557, None;
            PackedAlignRightBytesU8x16Reg => 559, None;
            PackedShiftLeftI16x8Reg => 528, None;
            PackedShiftRightLogicalI16x8Reg => 529, None;
            PackedShiftLeftU64x2Reg => 530, None;
            PackedShiftRightLogicalU64x2Reg => 531, None;
            PackedShiftLeftBytesU8x16Reg => 552, None;
            PackedShiftRightBytesU8x16Reg => 553, None;
            PackedShuffleU32x4Reg => 561, None;
            PackedAddU32x4 => 311, None;
            PackedUdotU8x16ToU32x4 => 312, None;
            PackedBitXorU64x2 => 313, None;
            PackedClmulStepU64x2 => 314, None;
            PackedAesEncryptRound => 1931, None;
            PackedAesEncryptLastRound => 1932, None;
            PackedAesDecryptRound => 1933, None;
            PackedAesDecryptLastRound => 1934, None;
            PackedSha256Message1 => 1935, None;
            PackedSha256Message2 => 1936, None;
            PackedAddF32x4 => 320, None;
            PackedIntegerBinary512 => 1993, None;
            PackedIntegerUnary512 => 1994, None;
            PackedInsertHigh256Of512Reg => 1996, None;
            PackedVexShiftLeftUniformI16x8Reg => 1999, None;
            PackedExtract256Of512Reg => 1997, None;
            PackedWidenU8x32ToI16x32Reg => 1998, None;
            PackedBroadcastGpr512 => 1995, None;
            PackedAddF32x16 => 1941, None;
            PackedSubF32x4 => 321, None;
            PackedMulF32x4 => 322, None;
            PackedMulF32x16 => 1942, None;
            PackedFmaF32x4 => 323, None;
            PackedUsdotAddU8I8x64ToI32x16 => 1944, None;
            Vpternlogd128 => 2019, None;
            Vpternlogd256 => 2020, None;
            Vpternlogd512 => 2021, None;
            PackedFmaF32x16 => 1943, None;
            PackedSha256Rounds2 => 1937, None;
            PackedFmaF64x2 => 544, None;
            PackedTableLookup2U8x16 => 586, None;
            PackedAbsDiffI16x8 => 328, None;
            PackedMulI16x8 => 329, None;
            PackedTblU8x16 => 330, None;
            PackedBitOrU8x16 => 331, None;
            PackedCmpEqU8x16 => 373, None;
            PackedCmpGtI8x16 => 374, None;
            PackedBitAndU8x16 => 375, None;
            PackedMovemaskU8x16 => 376, None;
            PackedMovemaskU32x4 => 624, None;
            PackedMovemaskU64x2 => 626, None;
            PackedShiftLeftU32x4 => 380, None;
            PackedShiftRightLogicalU32x4 => 381, None;
            PackedBitAndU32x4 => 382, None;
            PackedBitAndNotU32x4 => 383, None;
            PackedBitXorU32x4 => 384, None;
            PackedBitOrU32x4 => 385, None;
            PackedSubU8x16 => 436, None;
            PackedMinU8x16 => 437, None;
            PackedMaxU8x16 => 438, None;
            PackedCmpEqU32x4 => 439, None;
            PackedCmpGtI32x4 => 440, None;
            PackedDivF32x4 => 446, None;
            PackedAddF64x2 => 447, None;
            PackedSubF64x2 => 448, None;
            PackedMulF64x2 => 449, None;
            PackedDivF64x2 => 450, None;
            PackedMinF32x4 => 577, None;
            PackedMaxF32x4 => 578, None;
            PackedMinF64x2 => 579, None;
            PackedMaxF64x2 => 580, None;
            PackedNegF32x4 => 598, None;
            PackedBitSelectF32x4 => 600, None;
            PackedCmpEqF32x4 => 532, None;
            PackedCmpLtF32x4 => 533, None;
            PackedCmpLeF32x4 => 534, None;
            PackedCmpEqF64x2 => 535, None;
            PackedCmpLtF64x2 => 536, None;
            PackedCmpLeF64x2 => 537, None;
            PackedMulHighI16x8 => 456, None;
            PackedMulHighRoundScaleI16x8 => 457, None;
            PackedAddU64x2 => 461, None;
            PackedSubU64x2 => 462, None;
            PackedMaxI16x8 => 463, None;
            PackedCmpEqI16x8 => 464, None;
            PackedSaturatingAddU8x16 => 475, None;
            PackedSaturatingSubU8x16 => 476, None;
            PackedSaturatingAddI8x16 => 477, None;
            PackedSaturatingSubI8x16 => 478, None;
            PackedSaturatingAddI16x8 => 479, None;
            PackedSaturatingSubI16x8 => 480, None;
            PackedSaturatingAddU16x8 => 481, None;
            PackedSaturatingSubU16x8 => 482, None;
            PackedMinI8x16 => 491, None;
            PackedMaxI8x16 => 492, None;
            PackedMinU16x8 => 493, None;
            PackedMaxU16x8 => 494, None;
            PackedMinI32x4 => 495, None;
            PackedMaxI32x4 => 496, None;
            PackedMinU32x4 => 497, None;
            PackedMaxU32x4 => 498, None;
            PackedAvgU8x16 => 508, None;
            PackedAvgU16x8 => 509, None;
            PackedMulHighU16x8 => 510, None;
            PackedMulAddWordsToI32x4 => 511, None;
            PackedMulAddBytesU8I8SatToI16x8 => 733, None;
            PackedCmpEqU64x2 => 512, None;
            PackedCmpGtI64x2 => 513, None;
            PackedMulI32x4 => 332, None;
            PackedShiftRightArithmeticI32x4 => 333, None;
            PackedWidenI16x4ToI32x4 => 334, None;
            PackedNarrowI32x4ToI16x4Saturating => 335, None;
            PackedSubI32x4 => 345, None;
            PackedPackI32x4PairToI16x8Saturating => 346, None;
            PackedDeinterleave3U8x16 => 347, None;
            PackedInterleave3U8x16 => 348, None;
            PackedDeinterleave4U8x16 => 350, None;
            PackedInterleave4U8x16 => 354, None;
            PackedInterleave4U8x8 => 355, None;
            PackedConcatU8x8 => 349, None;
            PackedWidenAddU8x8ToI16x8 => 617, None;
            PackedWidenAddLowU8x16ToI16x8 => 618, None;
            PackedWidenAddHighU8x16ToI16x8 => 619, None;
            PackedNarrowPairI16x8ToU8x16Saturating => 353, None;
            PackedWidenDupU8x4ToI16x8 => 356, None;
            PackedRoundingShiftRightArithmeticI32x4 => 357, None;
            PackedWidenLowI16x8ToI32x4 => 361, None;
            PackedWidenHighI16x8ToI32x4 => 362, None;
            PackedAddU32x4Reg => 315, None;
            PackedUdotU8x16ToU32x4Reg => 316, None;
            PackedBitXorU64x2Reg => 317, None;
            PackedClmulStepU64x2Reg => 318, None;
            PackedClmulXorU64x2Reg => 319, None;
            PackedAddF32x4Reg => 324, None;
            ScalarFloatBinaryReg => 403, None;
            ScalarFloatUnaryReg => 404, None;
            ScalarFloatCompareReg => 405, None;
            ScalarFloatCompareFlags => 431, None;
            SelectI64 => 564, None;
            CopyFloat64 => 432, None;
            PackedSubF32x4Reg => 325, None;
            PackedMulF32x4Reg => 326, None;
            PackedFmaF32x4Reg => 327, None;
            PackedFmaF64x2Reg => 547, None;
            PackedTableLookup2U8x16Reg => 587, None;
            PackedAbsDiffI16x8Reg => 336, None;
            PackedDifferenceReg => 1955, None;
            PackedBitSelectI16x8Reg => 337, None;
            PackedMulI16x8Reg => 338, None;
            PackedTblU8x16Reg => 339, None;
            PackedSanitizeTblIndicesU8x16Reg => 608, None;
            PackedTblU8x16RawReg => 609, None;
            PackedBitOrU8x16Reg => 340, None;
            PackedCmpEqU8x16Reg => 377, None;
            PackedCmpGtI8x16Reg => 378, None;
            PackedBitAndU8x16Reg => 379, None;
            PackedShiftLeftU32x4Reg => 386, None;
            PackedShiftRightLogicalU32x4Reg => 387, None;
            PackedBitAndU32x4Reg => 388, None;
            PackedBitAndNotU32x4Reg => 389, None;
            PackedBitXorU32x4Reg => 390, None;
            PackedBitOrU32x4Reg => 391, None;
            PackedSubU8x16Reg => 441, None;
            PackedMinU8x16Reg => 442, None;
            PackedMaxU8x16Reg => 443, None;
            PackedCmpEqU32x4Reg => 444, None;
            PackedCmpGtI32x4Reg => 445, None;
            PackedDivF32x4Reg => 451, None;
            PackedAddF64x2Reg => 452, None;
            PackedSubF64x2Reg => 453, None;
            PackedMulF64x2Reg => 454, None;
            PackedDivF64x2Reg => 455, None;
            PackedMinF32x4Reg => 581, None;
            PackedMaxF32x4Reg => 582, None;
            PackedMinF64x2Reg => 583, None;
            PackedMaxF64x2Reg => 584, None;
            PackedNegF32x4Reg => 599, None;
            PackedBitSelectF32x4Reg => 601, None;
            PackedCmpEqF32x4Reg => 538, None;
            PackedCmpLtF32x4Reg => 539, None;
            PackedCmpLeF32x4Reg => 540, None;
            PackedCmpEqF64x2Reg => 541, None;
            PackedCmpLtF64x2Reg => 542, None;
            PackedCmpLeF64x2Reg => 543, None;
            PackedMulHighI16x8Reg => 458, None;
            PackedMulHighRoundScaleI16x8Reg => 459, None;
            PackedMulHighRoundScaleI16x8RawReg => 741, None;
            PackedAddU64x2Reg => 465, None;
            PackedSubU64x2Reg => 466, None;
            PackedMaxI16x8Reg => 467, None;
            PackedCmpEqI16x8Reg => 468, None;
            PackedSaturatingAddU8x16Reg => 483, None;
            PackedSaturatingSubU8x16Reg => 484, None;
            PackedSaturatingAddI8x16Reg => 485, None;
            PackedSaturatingSubI8x16Reg => 486, None;
            PackedSaturatingAddI16x8Reg => 487, None;
            PackedSaturatingSubI16x8Reg => 488, None;
            PackedSaturatingAddU16x8Reg => 489, None;
            PackedSaturatingSubU16x8Reg => 490, None;
            PackedMinI8x16Reg => 499, None;
            PackedMaxI8x16Reg => 500, None;
            PackedMinU16x8Reg => 501, None;
            PackedMaxU16x8Reg => 502, None;
            PackedMinI32x4Reg => 503, None;
            PackedMaxI32x4Reg => 504, None;
            PackedMinU32x4Reg => 505, None;
            PackedMaxU32x4Reg => 506, None;
            PackedAvgU8x16Reg => 514, None;
            PackedAvgU16x8Reg => 515, None;
            PackedMulHighU16x8Reg => 516, None;
            PackedMulAddWordsToI32x4Reg => 517, None;
            PackedMulAddBytesU8I8SatToI16x8Reg => 734, None;
            PackedCmpEqU64x2Reg => 518, None;
            PackedCmpGtI64x2Reg => 519, None;
            PackedMulI32x4Reg => 341, None;
            PackedShiftRightArithmeticI32x4Reg => 342, None;
            PackedWidenI16x4ToI32x4Reg => 343, None;
            PackedNarrowI32x4ToI16x4SaturatingReg => 344, None;
            PackedNarrowI32x4ToI16x4WrappingReg => 1954, None;
            PackedSubI32x4Reg => 351, None;
            PackedPackI32x4PairToI16x8SaturatingReg => 352, None;
            PackedNarrowPairI16x8ToU8x16SaturatingReg => 358, None;
            PackedWidenDupU8x4ToI16x8Reg => 359, None;
            PackedRoundingShiftRightArithmeticI32x4Reg => 360, None;
            PackedWidenLowI16x8ToI32x4Reg => 363, None;
            PackedWidenHighI16x8ToI32x4Reg => 364, None;
            PackedMulAddI32x4Reg => 371, None;
            PackedMulSubI32x4Reg => 2032, None;
            PackedMulAddI16x8Reg => 615, None;
            PackedMulSubI16x8Reg => 616, None;
            PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => 372, None;
            PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg => 562, None;
            PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg => 2043, None;
            PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 563, None;
            PackedCopy128Reg => 392, None;
            VZeroUpper => 406, None;
            PackedLoad512 => 1945, None;
            PackedLoad256 => 407, None;
            PackedStore512 => 1946, None;
            PackedStore256 => 408, None;
            PackedCopy512Reg => 1947, None;
            PackedCopy256Reg => 409, None;
            PackedMaterializeZero256 => 1938, None;
            PackedMaterializeZero512 => 2024, None;
            PackedBroadcastGpr256 => 1939, None;
            PackedSplatF32x8Reg => 410, None;
            PackedAddF32x8Reg => 411, None;
            PackedSubF32x8Reg => 412, None;
            PackedMulF32x8Reg => 413, None;
            PackedFmaF32x8Reg => 414, None;
            PackedSdotAddI8x32ToI32x8Reg => 720, None;
            PackedUsdotAddU8I8x32ToI32x8Reg => 721, None;
            PackedAvxVnniDotAddU8I8x32Reg => 1930, None;
            PackedConvertF16x8ToF32x8Reg => 722, None;
            PackedConvertF32x8ToF16x8Reg => 723, None;
            PackedHsumF32x8ToF32Reg => 415, None;
            PackedAddI16x16Reg => 635, None;
            PackedSubI16x16Reg => 636, None;
            PackedMaddI16x16ToI32x8Reg => 637, None;
            PackedAddI32x8Reg => 638, None;
            PackedSubI32x8Reg => 639, None;
            PackedMulI32x8Reg => 640, None;
            PackedPackI32x8ToI16x16Reg => 641, None;
            PackedNarrowI16x16ToU8x32Reg => 642, None;
            PackedSraI16x16Reg => 643, None;
            PackedSraI32x8Reg => 644, None;
            PackedSllI32x8Reg => 1963, None;
            PackedMinI32x8Reg => 713, None;
            PackedMaxI32x8Reg => 714, None;
            PackedSrlI32x8Reg => 715, None;
            PackedPermuteVarI32x8Reg => 716, None;
            PackedMinI16x16Reg => 717, None;
            PackedMaxI16x16Reg => 718, None;
            PackedSllI16x16Reg => 719, None;
            PackedSrlI16x16Reg => 2026, None;
            PackedMinF32x8Reg => 724, None;
            PackedMaxF32x8Reg => 725, None;
            PackedConvertF32x8ToI32x8SaturatingReg => 726, None;
            PackedConvertI32x8ToF32x8Reg => 727, None;
            PackedCmpGtI16x16Reg => 728, None;
            PackedCmpF32x8Reg => 738, None;
            PackedAndNotU8x32Reg => 729, None;
            PackedAbsDiffI16x16Reg => 730, None;
            PackedWidenU8x16ToI16x16Reg => 645, None;
            PackedWidenI16x8ToI32x8Reg => 646, None;
            PackedAddU8x32Reg => 651, None;
            PackedSubU8x32Reg => 652, None;
            PackedSaturatingAddU8x32Reg => 739, None;
            PackedSaturatingSubU8x32Reg => 740, None;
            PackedSaturatingAddI16x16Reg => 2010, None;
            PackedSaturatingSubI16x16Reg => 2011, None;
            PackedXorU8x32Reg => 653, None;
            PackedAndU8x32Reg => 654, None;
            PackedOrU8x32Reg => 655, None;
            PackedSaturatingAddI8x32Reg => 2000, None;
            PackedSaturatingAddU16x16Reg => 2012, None;
            PackedSaturatingSubU16x16Reg => 2013, None;
            PackedCmpEqI16x16Reg => 2014, None;
            PackedAddI64x4Reg => 2015, None;
            PackedSubI64x4Reg => 2016, None;
            PackedCmpEqI64x4Reg => 2017, None;
            PackedCmpGtI64x4Reg => 2018, None;
            PackedSaturatingSubI8x32Reg => 2001, None;
            PackedMinI8x32Reg => 2002, None;
            PackedMaxI8x32Reg => 2003, None;
            PackedCmpGtI8x32Reg => 2004, None;
            PackedMinU8x32Reg => 656, None;
            PackedShuffleBytesU8x32Reg => 708, None;
            PackedMaxU8x32Reg => 657, None;
            PackedEqualU8x32Reg => 658, None;
            PackedUnpackLowWordsI16x16Reg => 659, None;
            PackedUnpackHighWordsI16x16Reg => 660, None;
            PackedPackInLanesI32x8ToI16x16Reg => 661, None;
            PackedUnpackLowDoublewordsI16x16Reg => 668, None;
            PackedUnpackHighDoublewordsI16x16Reg => 669, None;
            PackedUnpackLowQuadwordsI16x16Reg => 670, None;
            PackedUnpackHighQuadwordsI16x16Reg => 671, None;
            PackedNarrowPairInLanesI16x16ToU8x32Reg => 672, None;
            PackedBroadcastLoad64To256 => 689, None;
            PackedBroadcastLoad128To256 => 690, None;
            PackedExtractLow128Of256Reg => 691, None;
            PackedExtractHigh128Of256Reg => 692, None;
            PackedBlendHalvesI256Reg => 693, None;
            PackedInsertHigh128Of256Reg => 731, None;
            PackedWidenLowInLanesU8x32Reg => 694, None;
            PackedWidenHighInLanesU8x32Reg => 695, None;
            PackedMulI16x16Reg => 701, None;
            PackedMulHighI16x16Reg => 732, None;
            PackedMulHighRoundScaleI16x16Reg => 702, None;
            PackedMulHighRoundScaleI16x16RawReg => 742, None;
            PackedMulAddBytesU8I8SatToI16x16Reg => 735, None;
            PackedAlignRightBytesU8x32Reg => 736, None;
            PackedPermute2x128I16x16Reg => 737, None;
            PackedWidenU8x8ToI32x8Reg => 703, None;
            PackedUnpackLowBytesU8x32Reg => 704, None;
            PackedUnpackHighBytesU8x32Reg => 705, None;
            PackedUnpackLowBytesU8x16Reg => 706, None;
            PackedUnpackHighBytesU8x16Reg => 707, None;
            PackedConcatU8x8Reg => 393, None;
            PackedWidenAddU8x8ToI16x8Reg => 620, None;
            PackedWidenAddHighU8x16ToI16x8Reg => 621, None;
            PackedWidenMulU8x8ToU16x8Reg => 630, None;
            PackedWidenMulHighU8x16ToU16x8Reg => 1975, None;
            PackedWidenMulAddU8x8ToU16x8Reg => 631, None;
            PackedWidenMulAddHighU8x16ToU16x8Reg => 1976, None;
            PackedWidenMulI16x4ToI32x4Reg => 1972, None;
            PackedWidenMulHighI16x8ToI32x4Reg => 1977, None;
            PackedWidenMulAddI16x4ToI32x4Reg => 1973, None;
            PackedWidenMulAddHighI16x8ToI32x4Reg => 1978, None;
            PackedWidenMulI32x2ToI64x2Reg => 2034, None;
            PackedWidenMulHighI32x4ToI64x2Reg => 2035, None;
            PackedWidenMulU32x2ToU64x2Reg => 2036, None;
            PackedWidenMulHighU32x4ToU64x2Reg => 2037, None;
            PackedWidenMulAddI32x2ToI64x2Reg => 2038, None;
            PackedWidenMulAddHighI32x4ToI64x2Reg => 2039, None;
            PackedWidenMulAddU32x2ToU64x2Reg => 2040, None;
            PackedWidenMulAddHighU32x4ToU64x2Reg => 2041, None;
            PackedUdotAddU8x16ToU32x4Reg => 665, None;
            PackedSdotAddI8x16ToI32x4Reg => 667, None;
            PackedUsdotAddU8I8x16ToI32x4Reg => 710, None;
            PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg => 632, None;
            PackedCmpGeU16x8Reg => 673, None;
            PackedCmpGtU16x8Reg => 674, None;
            PackedSubHalvingU16x8Reg => 675, None;
            PackedShiftLanesI16x8Reg => 676, None;
            PackedShiftLeftUniformI16x8Reg => 1962, None;
            PackedSseBinary128Reg => 1964, None;
            PackedSseUnary128Reg => 1979, None;
            PackedSseMaterializeZero => 1980, None;
            PackedSadU8x32Reg => 1982, None;
            PackedAbsI8x32Reg => 2005, None;
            PackedAbsI16x16Reg => 1983, None;
            PackedAbsI32x8Reg => 1984, None;
            PackedMinU16x16Reg => 1985, None;
            PackedMaxU16x16Reg => 1986, None;
            PackedMinU32x8Reg => 1987, None;
            PackedMaxU32x8Reg => 1988, None;
            PackedShiftLanesU16x8Reg => 677, None;
            PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 678, None;
            PackedAbsF32x4Reg => 679, None;
            PackedAbsF64x2Reg => 680, None;
            PackedNegF64x2Reg => 681, None;
            PackedReduceIntReg => 682, None;
            PackedReduceFloatReg => 683, None;
            PackedShuffleGeneralI16x8Reg => 394, None;
            PackedDeinterleave3U8x16MemToRegs => 395, None;
            PackedInterleave3U8x16RegsToMem => 396, None;
            PackedDeinterleave4U8x16MemToRegs => 397, None;
            PackedInterleave4U8x16RegsToMem => 398, None;
            PackedInterleave4U8x8RegsToMem => 399, None;
            CopyBytes => 59, None;
            VectorCopyBytes => 1949, None;
            StreamingCopy => 1904, None;
            Bmi1AndnI64 => 2022, None;
            Bmi1BlsrI64 => 2031, None;
            Bmi2BzhiU64 => 2023, None;
            BitwiseAndI64 => 51, None;
            BitwiseXorI64 => 52, None;
            CallAggregate => 35, None;
            ReturnAggregate => 36, None;
            HostedExitProcessI32 => 31, None;
            LoadPacked3 => 46, None;
            LoadPacked5 => 47, None;
            LoadPacked6 => 48, None;
            LoadPacked7 => 49, None;
            StorePacked => 50, None;
            Load8 => 33, None;
            Load16 => 34, None;
            Load32 => 30, None;
            Float32ToBits => 26, None;
            Float64ToBits => 27, None;
            BitsToFloat32 => 28, None;
            BitsToFloat64 => 29, None;
            Load8Indexed => 21, None;
            Load16Indexed => 270, None;
            Load32Indexed => 271, None;
            Load64Indexed => 272, None;
            LoadIndexed8 => 595, None;
            LoadIndexed16 => 591, None;
            LoadIndexed32 => 592, None;
            LoadIndexed64 => 593, None;
            StoreIndexed => 596, None;
            CompareMemI64 => 597, None;
            CompareMemByteImmediate => 594, None;
            CompareMemI64Immediate => 589, None;
            AddMemI64 => 590, None;
            CompareI64Zero => 0, None;
            MaterializeI64 => 1, None;
            CopyI64 => 2, None;
            ExactAddI64 => 3, None;
            ExactAddI64Immediate => 4, None;
            ExactSubtractI64 => 5, None;
            ExactDivideU64 => 56, None;
            MultiplyHighU64 => 684, None;
            MultiplyHighI64 => 685, None;
            ExactMultiplyI64Immediate => 1951, None;
            WrappingMultiplyI64Immediate => 1952, None;
            ExactSubtractI64Immediate => 8, None;
            WrappingSubtractI64Immediate => 607, None;
            ShiftLeftI64Immediate => 367, None;
            ShiftRightU64Immediate => 368, None;
            ShiftRightI64Immediate => 369, None;
            RotateRightI64Immediate => 588, None;
            RotateRightI32Immediate => 688, None;
            BitwiseAndI64Mask => 370, None;
            ExtractBitsU64 => 623, None;
            WrappingAddI64Immediate => 610, None;
            BitwiseAndI64Immediate => 611, None;
            BitwiseOrI64Immediate => 622, None;
            BitwiseXorI64Immediate => 612, None;
            ConditionalBranchNonZero => 6, None;
            ConditionalBranchZero => 429, None;
            BranchIfNonZeroI64 => 566, None;
            BranchIfZeroI64 => 567, None;
            ReturnScalar => 7, None;
            ReturnUnit => 9, None;
            CompareI64 => 10, None;
            CompareShiftedI64 => 696, None;
            CompareShiftedI32 => 699, None;
            TestShiftedI64 => 697, None;
            TestShiftedI32 => 700, None;
            CompareI64Immediate => 53, None;
            ConditionalCompareI64 => 613, None;
            ConditionalCompareI64Immediate => 614, None;
            ConditionalBranchU64LessThan => 11, None;
            ConditionalBranchI64LessThan => 12, None;
            ConditionalBranchU64GreaterOrEqual => 434, None;
            ConditionalBranchI64GreaterOrEqual => 435, None;
            ConditionalBranchU64LessOrEqual => 686, None;
            ConditionalBranchU64GreaterThan => 687, None;
            CallScalar => 13, None;
            Jump => 14, None;
            ZeroExtendU8 => 15, None;
            ZeroExtendU32 => 20, None;
            ZeroExtendU16 => 37, None;
            ExtendIntegerWord => 310, None;
            SignExtendI8 => 38, None;
            SignExtendI16 => 39, None;
            SignExtendI32 => 40, None;
            Load64 => 16, None;
            Load64Pair => 647, None;
            Store64Pair => 648, None;
            Store64 => 17, None;
            Load8Frame => 568, None;
            Load16Frame => 569, None;
            Load32Frame => 570, None;
            Load64Frame => 571, None;
            Store8Frame => 572, None;
            Store16Frame => 573, None;
            Store32Frame => 574, None;
            PackedLoad256Frame => 2006, None;
            PackedLoad512Frame => 2008, None;
            PackedLoad128Frame => 575, None;
            PackedStore256Frame => 2007, None;
            PackedStore512Frame => 2009, None;
            PackedStore128Frame => 576, None;
            PackedLoad128FramePair => 662, None;
            PackedStore128FramePair => 663, None;
            LoadFloat64Frame => 628, None;
            StoreFloat64Frame => 629, None;
            FrameAddress => 18, None;
            CallUnit => 19, None;
            ByteViewAddress => 22, None;
            AddShiftedLeftI64 => 565, None;
            MultiplyAddI64 => 585, None;
            ShiftedAluI64 => 604, None;
            ShiftedAluI32 => 698, None;
            HostedWriteByteI32 => 23, None;
            Store => 24, None;
            AddressOffset => 25, None;
            MaterializeBooleanEqual => 41, None;
            MaterializeBooleanNotEqual => 1940, None;
            MaterializeBooleanU64LessThan => 42, None;
            MaterializeBooleanI64LessThan => 43, None;
            MaterializeBooleanU64LessOrEqual => 44, None;
            MaterializeBooleanI64LessOrEqual => 45, None;
            WrappingRemainderI64 => 57, None;
            WrappingAddI64 => 58, None;
            SaturatingAdd(carrier: SaturatingCarrier) => saturating_family_tag(SaturatingOperation::Add, carrier) as u16, None;
            SaturatingSubtract(carrier: SaturatingCarrier) => saturating_family_tag(SaturatingOperation::Subtract, carrier) as u16, None;
            SaturatingDivide(carrier: SaturatingCarrier) => saturating_family_tag(SaturatingOperation::Divide, carrier) as u16, None;
            SaturatingRemainder(carrier: SaturatingCarrier) => saturating_family_tag(SaturatingOperation::Remainder, carrier) as u16, None;
            NormalizedForeignCall => 87, None;
            ExactMultiplyI64 => 88, None;
            ExactRemainderU64 => 89, None;
            WrappingSubtractI64 => 90, None;
            WrappingMultiplyI64 => 91, None;
            WrappingDivideI64 => 92, None;
            BitwiseOrI64 => 93, None;
            BitwiseNotI64 => 94, None;
            LzcntU64 => 2050, None;
            LzcntU32 => 2051, None;
            LeadingZerosNonZeroU64 => 2052, None;
            LeadingZerosNonZeroU32 => 2053, None;
            TrailingZerosNonZeroU64 => 2054, None;
            TrailingZerosNonZeroU32 => 2055, None;
            Bmi1TrailingZerosU64 => 1991, None;
            Bmi1TrailingZerosU32 => 1992, None;
            CountOnesU64 => 2027, None;
            CountOnesU32 => 2028, None;
            Sse42CountOnesU64 => 2029, None;
            Sse42CountOnesU32 => 2030, None;
            TrailingZerosU64 => 469, None;
            TrailingZerosU32 => 470, None;
            LeadingZerosU64 => 471, None;
            LeadingZerosU32 => 472, None;
            SwapBytesU64 => 473, None;
            SwapBytesU32 => 474, None;
            SaveFloatingControl => 103, None;
            RestoreFloatingControl => 104, None;
            WrappingShiftLeftI64 => 105, None;
            WrappingShiftRightI64 => 106, None;
            WrappingShiftRightU64 => 107, None;
            Bmi2WrappingShiftI64 => 1989, None;
            Bmi2ExactShiftI64 => 1990, None;
            ExactShiftLeftI64 => 108, None;
            ExactShiftRightI64 => 109, None;
            ExactShiftRightU64 => 110, None;
            ExactDivideI64 => 112, None;
            ExactRemainderI64 => 113, None;
            SaturatingMultiply(carrier: SaturatingCarrier) => saturating_family_tag(SaturatingOperation::Multiply, carrier) as u16, None;
            ImageAddress => 232, None;
            ScanByteSequence => 233, None;
            LoadEncodedScalar => 236, None;
            StoreEncodedScalar => 237, None;
            CompareByteSequences => 234, None;
            ZeroBytes => 235, None;
            VectorZeroBytes => 1950, None;
            TrappingInteger(form: TrappingForm) => trapping_family_tag(form) as u16, None;
            NearestIeeeFloatArithmetic(form: IeeeFloatArithmeticForm) => form.machine_tag() as u16, None;
            FloatResultPolicy(form: FloatResultPolicyForm) => form.machine_tag() as u16, None;
            InvokeNoNormal => 258, None;
            TailCall => 433, None;
        }
    };
}
pub(crate) use with_machine_alternative_families;

macro_rules! define_machine_alternative_family {
    ($( $variant:ident $( ( $bind:ident : $payload:ident ) )? => $tag:expr, $state:ident $( on $target:ident )?; )*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum MachineAlternativeFamily {
            $( $variant $( ( $payload ) )?, )*
        }

        impl From<MachineSemanticKind> for MachineAlternativeFamily {
            fn from(value: MachineSemanticKind) -> Self {
                match value {
                    $( MachineSemanticKind::$variant $( ( $bind ) )? => Self::$variant $( ( $bind ) )?, )*
                }
            }
        }
    };
}

with_machine_alternative_families!(define_machine_alternative_family);

impl MachineAlternativeFamily {
    /// Whether this instruction family carries an external hardware, MMIO,
    /// `PortIo`, atomic, fence, privileged, hosted-I/O, floating-control,
    /// crash, or call barrier that post-allocation peepholes, pairing,
    /// reload-forwarding, and local schedulers must never fold, eliminate,
    /// pair, or reorder across.
    pub const fn is_external_effect_barrier(self) -> bool {
        matches!(
            self,
            Self::GlobalDescriptorTableLoad
                | Self::GlobalDescriptorTableStore
                | Self::FxStateSave
                | Self::FxStateRestore
                | Self::PrivilegeInterruptReturn
                | Self::PrivilegeInterruptReturnFullContext
                | Self::PrivilegeSystemReturn
                | Self::PrivilegeSystemReturnFullContext
                | Self::TaskRegisterActivate
                | Self::TaskRegisterRead
                | Self::InstalledInterruptCpuCheck
                | Self::InstalledInterruptTaskCommit
                | Self::InstalledInterruptTablePublication
                | Self::CodeSegmentReload
                | Self::DataSegmentReload
                | Self::SegmentSelectorRead
                | Self::ControlRegisterRead
                | Self::ControlRegisterWrite
                | Self::PortWrite
                | Self::SystemRegisterRead
                | Self::SystemRegisterWrite
                | Self::PortRegisterRead
                | Self::PortRegisterWrite
                | Self::ModelSpecificRead
                | Self::ModelSpecificWrite
                | Self::ProcessorHalt
                | Self::SwapGsBase
                | Self::CpuFeatureProbe
                | Self::TimeStampCounterRead
                | Self::SoftwareInterrupt
                | Self::InterruptControl
                | Self::MemoryFence
                | Self::CpuPause
                | Self::PrefetchRead
                | Self::AtomicFence
                | Self::AtomicAccess(_)
                | Self::AccessorScalarAccess(_)
                | Self::Crash
                | Self::PrivilegedCrash
                | Self::HostedWriteByteI32
                | Self::HostedExitProcessI32
                | Self::SaveFloatingControl
                | Self::RestoreFloatingControl
                | Self::CallUnit
                | Self::CallScalar
                | Self::CallAggregate
                | Self::NormalizedForeignCall
                | Self::InvokeNoNormal
                | Self::TailCall
        )
    }
}
