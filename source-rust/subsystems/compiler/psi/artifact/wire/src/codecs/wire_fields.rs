// Shared `Field` codecs, `wire_record!`/`wire_enum!` definitions, and packed SIMD selector
// tables used across the complete Psi artifact codecs, re-exporting declaration-level fields
// from `psi_declaration_encoding::fields`.

pub(crate) use crate::semantic_module::CodecError;

use super::super::proof_term_wire::{decode_proof_terms, encode_proof_terms};
use super::super::scalar_term_wire::{decode_scalar_terms, encode_scalar_terms};
use super::super::scalar_wire::{
    decode_ieee_float_value, decode_integer_value, encode_ieee_float_value, encode_integer_value,
};
use super::super::structural_place_wire::{
    decode_structural_arguments, encode_structural_arguments,
};
use super::super::wire::{Reader, Writer};
pub(crate) use psi_declaration_encoding::fields::*;
pub(crate) use psi_declaration_encoding::wire;
use semantic_vocabulary::{
    IeeeFloatComparisonOperation, IeeeFloatValue, IntegerValue, ProofTerm, ScalarTerm,
};
use terminal_psi::control_flow::ByteSequenceOperand;
use terminal_psi::{
    ByteSequencePredicate, ClaimTransfer, CompletionReceipt, ElementViewRegion,
    OutcomeSpecificCallEvidence, OutcomeSpecificCallEvidenceValidity,
    OutcomeSpecificCallResultSubstitution, OutcomeSpecificEvidenceUse, RecordFieldInitializer,
    RecordFieldValue, ResidentReferenceSource, ScalarCaseField, StructuralArgument,
    StructuralReferentIdentity, StructuralResultClaimBinding,
};

wire_record! {
    Argument: StructuralArgument { place: Id, access: Access, path: Path }
    ResidentSource: ResidentReferenceSource { base: Id, length: Id, granted: Id, resident: Id }
    ScalarCaseFieldRow: ScalarCaseField { field: Id, value: Id, range_obligation: OptionalId }
    RecordFieldInitializerRow: RecordFieldInitializer { field: Id, value: RecordFieldValueRow }
    ClaimTransferRow: ClaimTransfer { claim: Id, argument_index: U32, path: Path }
    CompletionReceiptRow: CompletionReceipt { claim: Id, argument_index: U32, path: Path }
    SelectedEvidenceRow: OutcomeSpecificCallEvidence {
        guard: super::super::contract_wire::Guard,
        position: U32,
        callee_obligation: Id,
        callee_term: Id,
        output_field: Text,
        callee_proposition: Id,
        instantiated_proposition: Id,
        output: Id,
        result_substitution: Optional<ResultSubstitution>,
        argument_substitutions: List<ArgumentSubstitution>,
        validity: EvidenceValidity,
        expected_use_count: U32,
        uses: List<EvidenceUse>,
    }
    ResultSubstitution: OutcomeSpecificCallResultSubstitution {
        argument_position: U32,
        callee_result: Id,
        caller_result: Id,
    }
    EvidenceValidity: OutcomeSpecificCallEvidenceValidity {
        result: Id,
        proposition_dependencies: Ids,
        evidence_interface: EvidenceInterface,
        interface_dependencies: Ids,
    }
    EvidenceUse: OutcomeSpecificEvidenceUse {
        target: Id,
        input_position: U32,
        target_requirement: Id,
        target_term: Id,
        source: Id,
        instantiated_proposition: Id,
        target_parameter: Id,
        caller_result: Id,
    }
    Referent: StructuralReferentIdentity {
        id: Id,
        identity: Index,
        foreign_descriptor: Flag,
        abstract_opaque: Flag,
    }
    ClaimBinding: StructuralResultClaimBinding { claim: Id, path: Path }
}

pub(crate) type Resident = Optional<ResidentSource>;
pub(crate) type ScalarCaseFields = List<ScalarCaseFieldRow>;
pub(crate) type RecordFields = List<RecordFieldInitializerRow>;
pub(crate) type ClaimTransfers = List<ClaimTransferRow>;
pub(crate) type CompletionReceipts = List<CompletionReceiptRow>;
pub(crate) type SelectedEvidence = List<SelectedEvidenceRow>;
pub(crate) type EvidenceInterface = super::super::proof_declaration_wire::Interface;
pub(crate) type CrashRoutes = List<super::super::contract_wire::Bucket>;

pub(crate) use psi_callable_encoding::contracts::MachineDeclaration;
pub(crate) use psi_callable_encoding::signatures::{ArgumentSubstitution, Commitment};
pub(crate) use psi_declaration_encoding::structural_fields::FieldPath;

pub(crate) struct I64;
impl Field<i64> for I64 {
    fn write(writer: &mut Writer, value: &i64) -> Result<(), CodecError> {
        writer.bytes(&value.to_le_bytes());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<i64, CodecError> {
        Ok(i64::from_le_bytes(reader.array()?))
    }
}

pub(crate) struct Integer;
impl Field<IntegerValue> for Integer {
    fn write(writer: &mut Writer, value: &IntegerValue) -> Result<(), CodecError> {
        encode_integer_value(writer, *value);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<IntegerValue, CodecError> {
        decode_integer_value(reader)
    }
}

pub(crate) struct Float;
impl Field<IeeeFloatValue> for Float {
    fn write(writer: &mut Writer, value: &IeeeFloatValue) -> Result<(), CodecError> {
        encode_ieee_float_value(writer, *value);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<IeeeFloatValue, CodecError> {
        decode_ieee_float_value(reader)
    }
}

pub(crate) struct IntegerTypeField;
impl Field<semantic_vocabulary::IntegerType> for IntegerTypeField {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::IntegerType,
    ) -> Result<(), CodecError> {
        super::super::scalar_wire::encode_integer_type(writer, *value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<semantic_vocabulary::IntegerType, CodecError> {
        super::super::scalar_wire::decode_integer_type(reader)
    }
}

pub(crate) struct FloatFormatField;
impl Field<semantic_vocabulary::IeeeFloatFormat> for FloatFormatField {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::IeeeFloatFormat,
    ) -> Result<(), CodecError> {
        super::super::structural_field_wire::encode_ieee_float_format(writer, *value);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<semantic_vocabulary::IeeeFloatFormat, CodecError> {
        super::super::structural_field_wire::decode_ieee_float_format(reader)
    }
}

pub(crate) struct OptionalAccess;
impl Field<Option<terminal_psi::StructuralAccess>> for OptionalAccess {
    fn write(
        writer: &mut Writer,
        value: &Option<terminal_psi::StructuralAccess>,
    ) -> Result<(), CodecError> {
        match value {
            Some(access) => {
                super::super::structural_signature_wire::encode_structural_access(writer, *access)
            }
            None => writer.u8(0),
        }
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<Option<terminal_psi::StructuralAccess>, CodecError> {
        super::super::structural_signature_wire::decode_optional_structural_access(reader)
    }
}

wire_enum! {
    FloatComparison: IeeeFloatComparisonOperation, "IeeeFloatComparisonOperation" {
        0 => Equal, 1 => NotEqual, 2 => Less, 3 => LessOrEqual, 4 => Greater, 5 => GreaterOrEqual,
    }
    Predicate: ByteSequencePredicate, "ByteSequencePredicate" {
        1 => ValidUtf8, 2 => NoNul, 4 => AsciiOnly, 8 => NonEmpty,
    }
    Region: ElementViewRegion, "element view region" {
        0 => WholeCollection,
        2 => WholeRepresentation { source_length: Id, obligation: Id },
        1 => RepresentationBytes { start: Id, end: Id, obligation: Id },
    }
    ByteOperand: ByteSequenceOperand, "byte sequence operand" {
        2 => Whole { source: Argument, length: Id },
        1 => Field { source: Argument, field: Id, length: Id },
    }
    RecordFieldValueRow: RecordFieldValue, "RecordFieldValue" {
        1 => Scalar { value: Id, range_obligation: OptionalId },
        2 => Structural(argument: Argument),
        3 => Uninitialized,
        4 => PendingScalar { value: Id },
    }
}

pub(crate) struct ScalarBitOp;
impl Field<semantic_vocabulary::ScalarBitOperation> for ScalarBitOp {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::ScalarBitOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::ScalarBitOperation::*;
        match value {
            TrailingZeros => writer.u8(0),
            LeadingZeros => writer.u8(1),
            SwapBytes => writer.u8(2),
            CountOnes => writer.u8(3),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::ScalarBitOperation, CodecError> {
        use semantic_vocabulary::ScalarBitOperation::*;
        Ok(match reader.u8()? {
            0 => TrailingZeros,
            1 => LeadingZeros,
            2 => SwapBytes,
            3 => CountOnes,
            tag => return Err(CodecError::InvalidTag("ScalarBitOperation", tag)),
        })
    }
}

// @Volatile: Packed SIMD selector tags across `PackedIntegerBinary`, `PackedIntegerUnary`,
// `PackedFloatUnary`, `PackedFloatBinary`, `PackedIntegerTernary`, and `PackedFloatTernary`
// preserve historical numbering (including out-of-order additions and retired gaps); keep all
// six tables synchronized with `encoding.md` and `spec_tag_tables`. Immediates (shuffle lanes,
// shift/align counts) are range-checked on decode against their lane/vector width.
pub(crate) struct PackedIntegerBinary;
impl Field<semantic_vocabulary::PackedIntegerBinaryOperation> for PackedIntegerBinary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedIntegerBinaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedIntegerBinaryOperation::*;
        match value {
            WrappingAddI16x8 => writer.u8(0),
            WrappingSubI16x8 => writer.u8(1),
            ShuffleI16x8 { lanes } => {
                writer.u8(2);
                writer.bytes(lanes);
            }
            WrappingAddU8x16 => writer.u8(3),
            MinI16x8 => writer.u8(4),
            CmpGtI16x8 => writer.u8(5),
            BitAndI16x8 => writer.u8(6),
            BitAndNotI16x8 => writer.u8(7),
            WrappingAddU32x4 => writer.u8(8),
            UdotU8x16ToU32x4 => writer.u8(9),
            BitXorU64x2 => writer.u8(10),
            ClmulStepU64x2 => writer.u8(11),
            AbsDiffI16x8 => writer.u8(12),
            WrappingMulI16x8 => writer.u8(13),
            ShuffleBytesU8x16 => writer.u8(14),
            BitOrU8x16 => writer.u8(15),
            WrappingAddI32x4 => writer.u8(16),
            WrappingMulI32x4 => writer.u8(17),
            WrappingSubI32x4 => writer.u8(18),
            PackI32x4PairToI16x8Saturating => writer.u8(19),
            ConcatU8x8 => writer.u8(20),
            NarrowPairI16x8ToU8x16Saturating => writer.u8(21),
            CmpEqU8x16 => writer.u8(22),
            CmpGtI8x16 => writer.u8(23),
            BitAndU8x16 => writer.u8(24),
            BitAndU32x4 => writer.u8(25),
            BitAndNotU32x4 => writer.u8(26),
            BitXorU32x4 => writer.u8(27),
            BitOrU32x4 => writer.u8(28),
            UnpackLowDoublewordsU32x4 => writer.u8(29),
            UnpackHighDoublewordsU32x4 => writer.u8(30),
            UnpackLowQuadwordsU32x4 => writer.u8(31),
            UnpackHighQuadwordsU32x4 => writer.u8(32),
            WrappingSubU8x16 => writer.u8(33),
            MinU8x16 => writer.u8(34),
            MaxU8x16 => writer.u8(35),
            CmpEqU32x4 => writer.u8(36),
            CmpGtI32x4 => writer.u8(37),
            MulHighI16x8 => writer.u8(38),
            MulHighRoundScaleI16x8 => writer.u8(39),
            WrappingAddU64x2 => writer.u8(40),
            WrappingSubU64x2 => writer.u8(41),
            MaxI16x8 => writer.u8(42),
            CmpEqI16x8 => writer.u8(43),
            WrappingSubU32x4 => writer.u8(44),
            SaturatingAddU8x16 => writer.u8(45),
            SaturatingSubU8x16 => writer.u8(46),
            SaturatingAddI8x16 => writer.u8(47),
            SaturatingSubI8x16 => writer.u8(48),
            SaturatingAddI16x8 => writer.u8(49),
            SaturatingSubI16x8 => writer.u8(50),
            SaturatingAddU16x8 => writer.u8(51),
            SaturatingSubU16x8 => writer.u8(52),
            MinI8x16 => writer.u8(53),
            MaxI8x16 => writer.u8(54),
            MinU16x8 => writer.u8(55),
            MaxU16x8 => writer.u8(56),
            MinI32x4 => writer.u8(57),
            MaxI32x4 => writer.u8(58),
            MinU32x4 => writer.u8(59),
            MaxU32x4 => writer.u8(60),
            AvgU8x16 => writer.u8(61),
            AvgU16x8 => writer.u8(62),
            MulHighU16x8 => writer.u8(63),
            MulAddWordsToI32x4 => writer.u8(64),
            CmpEqU64x2 => writer.u8(65),
            CmpGtI64x2 => writer.u8(66),
            AlignRightBytesU8x16 { count } => {
                writer.u8(67);
                writer.u8(*count);
            }
            UnpackLowDoublewordsI32x4 => writer.u8(68),
            UnpackHighDoublewordsI32x4 => writer.u8(69),
            UnpackLowQuadwordsI32x4 => writer.u8(70),
            UnpackHighQuadwordsI32x4 => writer.u8(71),
            BitAndI32x4 => writer.u8(72),
            BitAndNotI32x4 => writer.u8(73),
            BitOrI32x4 => writer.u8(74),
            BitXorI32x4 => writer.u8(75),
            BitOrI16x8 => writer.u8(76),
            BitXorI16x8 => writer.u8(77),
            BitAndU16x8 => writer.u8(78),
            BitAndNotU16x8 => writer.u8(79),
            BitOrU16x8 => writer.u8(80),
            BitXorU16x8 => writer.u8(81),
            BitAndI8x16 => writer.u8(82),
            BitAndNotI8x16 => writer.u8(83),
            BitOrI8x16 => writer.u8(84),
            BitXorI8x16 => writer.u8(85),
            BitAndNotU8x16 => writer.u8(86),
            AvgU8x8 => writer.u8(87),
            WidenAddU8x8ToI16x8 => writer.u8(88),
            WidenAddLowU8x16ToI16x8 => writer.u8(89),
            WidenAddHighU8x16ToI16x8 => writer.u8(90),
            WidenMulU8x8ToU16x8 => writer.u8(91),
            WrappingAddI16x16 => writer.u8(92),
            WrappingSubI16x16 => writer.u8(93),
            MulAddWordsI16x16ToI32x8 => writer.u8(94),
            WrappingAddI32x8 => writer.u8(95),
            WrappingSubI32x8 => writer.u8(96),
            WrappingMulI32x8 => writer.u8(97),
            PackI32x8PairToI16x16Saturating => writer.u8(98),
            NarrowPairI16x16ToU8x32Saturating => writer.u8(99),
            WrappingAddU8x32 => writer.u8(100),
            WrappingSubU8x32 => writer.u8(101),
            BitXorU8x32 => writer.u8(102),
            BitAndU8x32 => writer.u8(103),
            BitOrU8x32 => writer.u8(104),
            MinU8x32 => writer.u8(105),
            ShuffleBytesU8x32 => writer.u8(131),
            MaxU8x32 => writer.u8(106),
            EqualU8x32 => writer.u8(107),
            UnpackLowWordsInLanesI16x16 => writer.u8(108),
            UnpackHighWordsInLanesI16x16 => writer.u8(109),
            PackI32x8PairInLanesToI16x16Saturating => writer.u8(110),
            UnpackLowDoublewordsInLanesI16x16 => writer.u8(111),
            UnpackHighDoublewordsInLanesI16x16 => writer.u8(112),
            UnpackLowQuadwordsInLanesI16x16 => writer.u8(113),
            UnpackHighQuadwordsInLanesI16x16 => writer.u8(114),
            NarrowPairInLanesI16x16ToU8x32Saturating => writer.u8(115),
            CmpGeU16x8 => writer.u8(116),
            CmpGtU16x8 => writer.u8(117),
            SubHalvingU16x8 => writer.u8(118),
            ShiftLanesI16x8 => writer.u8(119),
            ShiftLanesU16x8 => writer.u8(120),
            BroadcastPairI16x4ToI16x16 => writer.u8(121),
            ConcatPairU8x16ToU8x32 => writer.u8(122),
            WrappingMulI16x16 => writer.u8(123),
            MulHighRoundScaleI16x16 => writer.u8(124),
            UnpackLowDwordsInLanesI32x8 => writer.u8(125),
            UnpackHighDwordsInLanesI32x8 => writer.u8(126),
            UnpackLowBytesInLanesU8x32 => writer.u8(127),
            UnpackHighBytesInLanesU8x32 => writer.u8(128),
            UnpackLowWordsInLanesU8x32 => writer.u8(129),
            UnpackHighWordsInLanesU8x32 => writer.u8(130),
            MinI32x8 => writer.u8(139),
            MaxI32x8 => writer.u8(132),
            BitAndI32x8 => writer.u8(133),
            BitOrI32x8 => writer.u8(134),
            PermuteVarI32x8 => writer.u8(135),
            MinI16x16 => writer.u8(136),
            MaxI16x16 => writer.u8(137),
            BitOrI16x16 => writer.u8(138),
            CmpGtI16x16 => writer.u8(140),
            BitAndI16x16 => writer.u8(141),
            BitAndNotI16x16 => writer.u8(142),
            AbsDiffI16x16 => writer.u8(143),
            ConcatPairI16x8ToI16x16 => writer.u8(144),
            MulHighI16x16 => writer.u8(145),
            MulAddBytesU8x16I8x16SaturatingToI16x8 => writer.u8(146),
            MulAddBytesU8x32I8x32SaturatingToI16x16 => writer.u8(147),
            AlignRightBytesU8x32 { count } => {
                writer.u8(148);
                writer.u8(*count);
            }
            Permute2x128I16x16 { imm } => {
                writer.u8(149);
                writer.u8(*imm);
            }
            UnpackLowBytesU8x16 => writer.u8(150),
            UnpackHighBytesU8x16 => writer.u8(151),
            UnpackLowWordsU8x16 => writer.u8(152),
            UnpackHighWordsU8x16 => writer.u8(153),
            UnpackLowDoublewordsU8x16 => writer.u8(154),
            UnpackHighDoublewordsU8x16 => writer.u8(155),
            UnpackLowQuadwordsU8x16 => writer.u8(156),
            UnpackHighQuadwordsU8x16 => writer.u8(157),
            SaturatingAddU8x32 => writer.u8(158),
            SaturatingSubU8x32 => writer.u8(159),
            ConcatPairI32x4ToI32x8 => writer.u8(160),
            SaturatingAddI8x32 => writer.u8(161),
            SaturatingSubI8x32 => writer.u8(162),
            MinI8x32 => writer.u8(163),
            MaxI8x32 => writer.u8(164),
            CmpGtI8x32 => writer.u8(165),
            BitAndNotU8x32 => writer.u8(166),
            WrappingAddU16x16 => writer.u8(167),
            WrappingSubU16x16 => writer.u8(168),
            WrappingMulU16x16 => writer.u8(169),
            SaturatingAddU16x16 => writer.u8(170),
            SaturatingSubU16x16 => writer.u8(171),
            MinU16x16 => writer.u8(172),
            MaxU16x16 => writer.u8(173),
            CmpEqU16x16 => writer.u8(174),
            BitAndU16x16 => writer.u8(175),
            BitOrU16x16 => writer.u8(176),
            BitXorU16x16 => writer.u8(177),
            WrappingAddI64x4 => writer.u8(178),
            WrappingSubI64x4 => writer.u8(179),
            CmpEqI64x4 => writer.u8(180),
            CmpGtI64x4 => writer.u8(181),
            BitAndI64x4 => writer.u8(182),
            BitOrI64x4 => writer.u8(183),
            BitXorI64x4 => writer.u8(184),
            WrappingAddU16x32 => writer.u8(185),
            WrappingSubU16x32 => writer.u8(186),
            WrappingMulU16x32 => writer.u8(187),
            SaturatingAddU16x32 => writer.u8(188),
            SaturatingSubU16x32 => writer.u8(189),
            MinU16x32 => writer.u8(190),
            MaxU16x32 => writer.u8(191),
            BitAndU16x32 => writer.u8(192),
            BitOrU16x32 => writer.u8(193),
            BitXorU16x32 => writer.u8(194),
            WrappingAddI64x8 => writer.u8(195),
            WrappingSubI64x8 => writer.u8(196),
            BitAndI64x8 => writer.u8(197),
            BitOrI64x8 => writer.u8(198),
            BitXorI64x8 => writer.u8(199),
            WrappingAddI8x64 => writer.u8(200),
            WrappingSubI8x64 => writer.u8(201),
            SaturatingAddI8x64 => writer.u8(202),
            SaturatingSubI8x64 => writer.u8(203),
            MinI8x64 => writer.u8(204),
            MaxI8x64 => writer.u8(205),
            BitAndI8x64 => writer.u8(206),
            BitOrI8x64 => writer.u8(207),
            BitXorI8x64 => writer.u8(208),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedIntegerBinaryOperation, CodecError> {
        use semantic_vocabulary::PackedIntegerBinaryOperation::*;
        Ok(match reader.u8()? {
            0 => WrappingAddI16x8,
            1 => WrappingSubI16x8,
            2 => {
                let lanes = reader.array::<8>()?;
                if lanes.iter().any(|&index| index >= 16) {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shuffle index exceeds both input arrays",
                    ));
                }
                ShuffleI16x8 { lanes }
            }
            3 => WrappingAddU8x16,
            4 => MinI16x8,
            5 => CmpGtI16x8,
            6 => BitAndI16x8,
            7 => BitAndNotI16x8,
            8 => WrappingAddU32x4,
            9 => UdotU8x16ToU32x4,
            10 => BitXorU64x2,
            11 => ClmulStepU64x2,
            12 => AbsDiffI16x8,
            13 => WrappingMulI16x8,
            14 => ShuffleBytesU8x16,
            15 => BitOrU8x16,
            16 => WrappingAddI32x4,
            17 => WrappingMulI32x4,
            18 => WrappingSubI32x4,
            19 => PackI32x4PairToI16x8Saturating,
            20 => ConcatU8x8,
            21 => NarrowPairI16x8ToU8x16Saturating,
            22 => CmpEqU8x16,
            23 => CmpGtI8x16,
            24 => BitAndU8x16,
            25 => BitAndU32x4,
            26 => BitAndNotU32x4,
            27 => BitXorU32x4,
            28 => BitOrU32x4,
            29 => UnpackLowDoublewordsU32x4,
            30 => UnpackHighDoublewordsU32x4,
            31 => UnpackLowQuadwordsU32x4,
            32 => UnpackHighQuadwordsU32x4,
            33 => WrappingSubU8x16,
            34 => MinU8x16,
            35 => MaxU8x16,
            36 => CmpEqU32x4,
            37 => CmpGtI32x4,
            38 => MulHighI16x8,
            39 => MulHighRoundScaleI16x8,
            40 => WrappingAddU64x2,
            41 => WrappingSubU64x2,
            42 => MaxI16x8,
            43 => CmpEqI16x8,
            44 => WrappingSubU32x4,
            45 => SaturatingAddU8x16,
            46 => SaturatingSubU8x16,
            47 => SaturatingAddI8x16,
            48 => SaturatingSubI8x16,
            49 => SaturatingAddI16x8,
            50 => SaturatingSubI16x8,
            51 => SaturatingAddU16x8,
            52 => SaturatingSubU16x8,
            53 => MinI8x16,
            54 => MaxI8x16,
            55 => MinU16x8,
            56 => MaxU16x8,
            57 => MinI32x4,
            58 => MaxI32x4,
            59 => MinU32x4,
            60 => MaxU32x4,
            61 => AvgU8x16,
            62 => AvgU16x8,
            63 => MulHighU16x8,
            64 => MulAddWordsToI32x4,
            65 => CmpEqU64x2,
            66 => CmpGtI64x2,
            67 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed byte align count exceeds 16-byte width",
                    ));
                }
                AlignRightBytesU8x16 { count }
            }
            68 => UnpackLowDoublewordsI32x4,
            69 => UnpackHighDoublewordsI32x4,
            70 => UnpackLowQuadwordsI32x4,
            71 => UnpackHighQuadwordsI32x4,
            72 => BitAndI32x4,
            73 => BitAndNotI32x4,
            74 => BitOrI32x4,
            75 => BitXorI32x4,
            76 => BitOrI16x8,
            77 => BitXorI16x8,
            78 => BitAndU16x8,
            79 => BitAndNotU16x8,
            80 => BitOrU16x8,
            81 => BitXorU16x8,
            82 => BitAndI8x16,
            83 => BitAndNotI8x16,
            84 => BitOrI8x16,
            85 => BitXorI8x16,
            86 => BitAndNotU8x16,
            87 => AvgU8x8,
            88 => WidenAddU8x8ToI16x8,
            89 => WidenAddLowU8x16ToI16x8,
            90 => WidenAddHighU8x16ToI16x8,
            91 => WidenMulU8x8ToU16x8,
            92 => WrappingAddI16x16,
            93 => WrappingSubI16x16,
            94 => MulAddWordsI16x16ToI32x8,
            95 => WrappingAddI32x8,
            96 => WrappingSubI32x8,
            97 => WrappingMulI32x8,
            98 => PackI32x8PairToI16x16Saturating,
            99 => NarrowPairI16x16ToU8x32Saturating,
            100 => WrappingAddU8x32,
            101 => WrappingSubU8x32,
            102 => BitXorU8x32,
            103 => BitAndU8x32,
            104 => BitOrU8x32,
            105 => MinU8x32,
            131 => ShuffleBytesU8x32,
            106 => MaxU8x32,
            107 => EqualU8x32,
            108 => UnpackLowWordsInLanesI16x16,
            109 => UnpackHighWordsInLanesI16x16,
            110 => PackI32x8PairInLanesToI16x16Saturating,
            111 => UnpackLowDoublewordsInLanesI16x16,
            112 => UnpackHighDoublewordsInLanesI16x16,
            113 => UnpackLowQuadwordsInLanesI16x16,
            114 => UnpackHighQuadwordsInLanesI16x16,
            115 => NarrowPairInLanesI16x16ToU8x32Saturating,
            116 => CmpGeU16x8,
            117 => CmpGtU16x8,
            118 => SubHalvingU16x8,
            119 => ShiftLanesI16x8,
            120 => ShiftLanesU16x8,
            121 => BroadcastPairI16x4ToI16x16,
            122 => ConcatPairU8x16ToU8x32,
            123 => WrappingMulI16x16,
            124 => MulHighRoundScaleI16x16,
            125 => UnpackLowDwordsInLanesI32x8,
            126 => UnpackHighDwordsInLanesI32x8,
            127 => UnpackLowBytesInLanesU8x32,
            128 => UnpackHighBytesInLanesU8x32,
            129 => UnpackLowWordsInLanesU8x32,
            130 => UnpackHighWordsInLanesU8x32,
            139 => MinI32x8,
            132 => MaxI32x8,
            133 => BitAndI32x8,
            134 => BitOrI32x8,
            135 => PermuteVarI32x8,
            136 => MinI16x16,
            137 => MaxI16x16,
            138 => BitOrI16x16,
            140 => CmpGtI16x16,
            141 => BitAndI16x16,
            142 => BitAndNotI16x16,
            143 => AbsDiffI16x16,
            144 => ConcatPairI16x8ToI16x16,
            145 => MulHighI16x16,
            146 => MulAddBytesU8x16I8x16SaturatingToI16x8,
            147 => MulAddBytesU8x32I8x32SaturatingToI16x16,
            148 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed byte align count exceeds 16-byte lane width",
                    ));
                }
                AlignRightBytesU8x32 { count }
            }
            149 => {
                let imm = reader.u8()?;
                Permute2x128I16x16 { imm }
            }
            150 => UnpackLowBytesU8x16,
            151 => UnpackHighBytesU8x16,
            152 => UnpackLowWordsU8x16,
            153 => UnpackHighWordsU8x16,
            154 => UnpackLowDoublewordsU8x16,
            155 => UnpackHighDoublewordsU8x16,
            156 => UnpackLowQuadwordsU8x16,
            157 => UnpackHighQuadwordsU8x16,
            158 => SaturatingAddU8x32,
            159 => SaturatingSubU8x32,
            160 => ConcatPairI32x4ToI32x8,
            161 => SaturatingAddI8x32,
            162 => SaturatingSubI8x32,
            163 => MinI8x32,
            164 => MaxI8x32,
            165 => CmpGtI8x32,
            166 => BitAndNotU8x32,
            167 => WrappingAddU16x16,
            168 => WrappingSubU16x16,
            169 => WrappingMulU16x16,
            170 => SaturatingAddU16x16,
            171 => SaturatingSubU16x16,
            172 => MinU16x16,
            173 => MaxU16x16,
            174 => CmpEqU16x16,
            175 => BitAndU16x16,
            176 => BitOrU16x16,
            177 => BitXorU16x16,
            178 => WrappingAddI64x4,
            179 => WrappingSubI64x4,
            180 => CmpEqI64x4,
            181 => CmpGtI64x4,
            182 => BitAndI64x4,
            183 => BitOrI64x4,
            184 => BitXorI64x4,
            185 => WrappingAddU16x32,
            186 => WrappingSubU16x32,
            187 => WrappingMulU16x32,
            188 => SaturatingAddU16x32,
            189 => SaturatingSubU16x32,
            190 => MinU16x32,
            191 => MaxU16x32,
            192 => BitAndU16x32,
            193 => BitOrU16x32,
            194 => BitXorU16x32,
            195 => WrappingAddI64x8,
            196 => WrappingSubI64x8,
            197 => BitAndI64x8,
            198 => BitOrI64x8,
            199 => BitXorI64x8,
            200 => WrappingAddI8x64,
            201 => WrappingSubI8x64,
            202 => SaturatingAddI8x64,
            203 => SaturatingSubI8x64,
            204 => MinI8x64,
            205 => MaxI8x64,
            206 => BitAndI8x64,
            207 => BitOrI8x64,
            208 => BitXorI8x64,
            tag => return Err(CodecError::InvalidTag("PackedIntegerBinaryOperation", tag)),
        })
    }
}

pub(crate) struct PackedIntegerUnary;
impl Field<semantic_vocabulary::PackedIntegerUnaryOperation> for PackedIntegerUnary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedIntegerUnaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedIntegerUnaryOperation::*;
        match value {
            ShiftRightArithmeticI16x8 { count } => {
                writer.u8(0);
                writer.u8(*count);
            }
            WidenU8x8ToI16x8 => writer.u8(1),
            NarrowI16x8ToU8x8Saturating => writer.u8(2),
            LoadI16x4ZeroExtend => writer.u8(3),
            WidenU8x4ToI16x8 => writer.u8(4),
            NarrowI16x8ToU8x4Saturating => writer.u8(5),
            AbsI16x8 => writer.u8(6),
            ShiftRightArithmeticI32x4 { count } => {
                writer.u8(7);
                writer.u8(*count);
            }
            WidenI16x4ToI32x4 => writer.u8(8),
            NarrowI32x4ToI16x4Saturating => writer.u8(9),
            Deinterleave3U8x16 => writer.u8(10),
            Interleave3U8x16 => writer.u8(11),
            Deinterleave4U8x16 => writer.u8(12),
            Interleave4U8x16 => writer.u8(13),
            WidenDupU8x4ToI16x8 => writer.u8(14),
            RoundingShiftRightArithmeticI32x4 { count } => {
                writer.u8(15);
                writer.u8(*count);
            }
            WidenLowI16x8ToI32x4 => writer.u8(16),
            WidenHighI16x8ToI32x4 => writer.u8(17),
            Interleave4U8x8 => writer.u8(18),
            MovemaskU8x16 => writer.u8(19),
            ShiftLeftU32x4 { count } => {
                writer.u8(20);
                writer.u8(*count);
            }
            ShiftRightLogicalU32x4 { count } => {
                writer.u8(21);
                writer.u8(*count);
            }
            LoadLeU32x4 => writer.u8(22),
            ShiftLeftI16x8 { count } => {
                writer.u8(23);
                writer.u8(*count);
            }
            ShiftRightLogicalI16x8 { count } => {
                writer.u8(24);
                writer.u8(*count);
            }
            ShiftLeftU64x2 { count } => {
                writer.u8(25);
                writer.u8(*count);
            }
            ShiftRightLogicalU64x2 { count } => {
                writer.u8(26);
                writer.u8(*count);
            }
            AbsI8x16 => writer.u8(27),
            AbsI32x4 => writer.u8(28),
            ShiftLeftBytesU8x16 { count } => {
                writer.u8(29);
                writer.u8(*count);
            }
            ShiftRightBytesU8x16 { count } => {
                writer.u8(30);
                writer.u8(*count);
            }
            ShuffleU32x4 { control } => {
                writer.u8(31);
                writer.u8(*control);
            }
            ShiftLeftI32x4 { count } => {
                writer.u8(32);
                writer.u8(*count);
            }
            ShiftRightLogicalI32x4 { count } => {
                writer.u8(33);
                writer.u8(*count);
            }
            MovemaskU32x4 => writer.u8(34),
            MovemaskU64x2 => writer.u8(35),
            RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => {
                writer.u8(36);
                writer.u8(*count);
            }
            ShiftRightArithmeticI16x16 { count } => {
                writer.u8(37);
                writer.u8(*count);
            }
            ShiftRightArithmeticI32x8 { count } => {
                writer.u8(38);
                writer.u8(*count);
            }
            WidenU8x16ToI16x16 => writer.u8(39),
            WidenI16x8ToI32x8 => writer.u8(40),
            RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
                writer.u8(41);
                writer.u8(*count);
            }
            ReduceAddU8x16 => writer.u8(42),
            ReduceMinU8x16 => writer.u8(43),
            ReduceMaxU8x16 => writer.u8(44),
            ReduceAddI16x8 => writer.u8(45),
            ReduceMinI16x8 => writer.u8(46),
            ReduceMaxI16x8 => writer.u8(47),
            ReduceMinU16x8 => writer.u8(48),
            ReduceMaxU16x8 => writer.u8(49),
            ReduceAddI32x4 => writer.u8(50),
            ReduceMinI32x4 => writer.u8(51),
            ReduceMaxI32x4 => writer.u8(52),
            ReduceMinU32x4 => writer.u8(53),
            ReduceMaxU32x4 => writer.u8(54),
            LoadLeI16x8 => writer.u8(55),
            StoreLeI16x8 => writer.u8(56),
            LoadLeU16x8 => writer.u8(57),
            StoreLeU16x8 => writer.u8(58),
            LoadLeI32x4 => writer.u8(59),
            StoreLeI32x4 => writer.u8(60),
            StoreLeU32x4 => writer.u8(61),
            CastU16x8ToI16x8 => writer.u8(62),
            CastI16x8ToU16x8 => writer.u8(63),
            CastU32x4ToI32x4 => writer.u8(64),
            CastI32x4ToU32x4 => writer.u8(65),
            WidenLowInLanesU8x32ToI16x16 => writer.u8(66),
            WidenHighInLanesU8x32ToI16x16 => writer.u8(67),
            LowHalfU8x32 => writer.u8(68),
            HighHalfU8x32 => writer.u8(69),
            WidenU8x8ToI32x8 => writer.u8(70),
            ShiftRightLogicalI32x8 { count } => {
                writer.u8(71);
                writer.u8(*count);
            }
            BitcastI32x8ToU8x32 => writer.u8(72),
            ShiftLeftI16x16 { count } => {
                writer.u8(73);
                writer.u8(*count);
            }
            BitcastI16x16ToU8x32 => writer.u8(74),
            LoadLeI32x8 => writer.u8(75),
            CastU64x2ToU8x16 => writer.u8(76),
            CastU8x16ToU64x2 => writer.u8(77),
            LowHalfI16x16 => writer.u8(78),
            HighHalfI16x16 => writer.u8(79),
            LowHalfI32x8 => writer.u8(80),
            HighHalfI32x8 => writer.u8(81),
            AbsI8x32 => writer.u8(82),
            BitcastI8x32ToU8x32 => writer.u8(83),
            BitcastU8x32ToI8x32 => writer.u8(84),
            MovemaskU8x32 => writer.u8(85),
            ShiftRightLogicalI16x16 { count } => {
                writer.u8(86);
                writer.u8(*count);
            }
            BitcastU8x32ToI16x16 => writer.u8(87),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedIntegerUnaryOperation, CodecError> {
        use semantic_vocabulary::PackedIntegerUnaryOperation::*;
        Ok(match reader.u8()? {
            0 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightArithmeticI16x8 { count }
            }
            1 => WidenU8x8ToI16x8,
            2 => NarrowI16x8ToU8x8Saturating,
            3 => LoadI16x4ZeroExtend,
            4 => WidenU8x4ToI16x8,
            5 => NarrowI16x8ToU8x4Saturating,
            6 => AbsI16x8,
            7 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightArithmeticI32x4 { count }
            }
            8 => WidenI16x4ToI32x4,
            9 => NarrowI32x4ToI16x4Saturating,
            10 => Deinterleave3U8x16,
            11 => Interleave3U8x16,
            12 => Deinterleave4U8x16,
            13 => Interleave4U8x16,
            14 => WidenDupU8x4ToI16x8,
            15 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                RoundingShiftRightArithmeticI32x4 { count }
            }
            16 => WidenLowI16x8ToI32x4,
            17 => WidenHighI16x8ToI32x4,
            18 => Interleave4U8x8,
            19 => MovemaskU8x16,
            20 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftU32x4 { count }
            }
            21 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalU32x4 { count }
            }
            22 => LoadLeU32x4,
            23 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftI16x8 { count }
            }
            24 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalI16x8 { count }
            }
            25 => {
                let count = reader.u8()?;
                if count >= 64 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftU64x2 { count }
            }
            26 => {
                let count = reader.u8()?;
                if count >= 64 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalU64x2 { count }
            }
            27 => AbsI8x16,
            28 => AbsI32x4,
            29 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftBytesU8x16 { count }
            }
            30 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightBytesU8x16 { count }
            }
            31 => ShuffleU32x4 {
                control: reader.u8()?,
            },
            32 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftI32x4 { count }
            }
            33 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalI32x4 { count }
            }
            34 => MovemaskU32x4,
            35 => MovemaskU64x2,
            36 => {
                let count = reader.u8()?;
                if count > 8 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed rounding narrowing shift count exceeds 8",
                    ));
                }
                RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count }
            }
            37 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightArithmeticI16x16 { count }
            }
            38 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightArithmeticI32x8 { count }
            }
            39 => WidenU8x16ToI16x16,
            40 => WidenI16x8ToI32x8,
            41 => {
                let count = reader.u8()?;
                if count > 8 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed rounding narrowing shift count exceeds 8",
                    ));
                }
                RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count }
            }
            42 => ReduceAddU8x16,
            43 => ReduceMinU8x16,
            44 => ReduceMaxU8x16,
            45 => ReduceAddI16x8,
            46 => ReduceMinI16x8,
            47 => ReduceMaxI16x8,
            48 => ReduceMinU16x8,
            49 => ReduceMaxU16x8,
            50 => ReduceAddI32x4,
            51 => ReduceMinI32x4,
            52 => ReduceMaxI32x4,
            53 => ReduceMinU32x4,
            54 => ReduceMaxU32x4,
            55 => LoadLeI16x8,
            56 => StoreLeI16x8,
            57 => LoadLeU16x8,
            58 => StoreLeU16x8,
            59 => LoadLeI32x4,
            60 => StoreLeI32x4,
            61 => StoreLeU32x4,
            62 => CastU16x8ToI16x8,
            63 => CastI16x8ToU16x8,
            64 => CastU32x4ToI32x4,
            65 => CastI32x4ToU32x4,
            66 => WidenLowInLanesU8x32ToI16x16,
            67 => WidenHighInLanesU8x32ToI16x16,
            68 => LowHalfU8x32,
            69 => HighHalfU8x32,
            70 => WidenU8x8ToI32x8,
            71 => {
                let count = reader.u8()?;
                if count >= 32 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalI32x8 { count }
            }
            72 => BitcastI32x8ToU8x32,
            73 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftLeftI16x16 { count }
            }
            74 => BitcastI16x16ToU8x32,
            75 => LoadLeI32x8,
            76 => CastU64x2ToU8x16,
            77 => CastU8x16ToU64x2,
            78 => LowHalfI16x16,
            79 => HighHalfI16x16,
            80 => LowHalfI32x8,
            81 => HighHalfI32x8,
            82 => AbsI8x32,
            83 => BitcastI8x32ToU8x32,
            84 => BitcastU8x32ToI8x32,
            85 => MovemaskU8x32,
            86 => {
                let count = reader.u8()?;
                if count >= 16 {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "packed shift count exceeds the lane width",
                    ));
                }
                ShiftRightLogicalI16x16 { count }
            }
            87 => BitcastU8x32ToI16x16,
            tag => return Err(CodecError::InvalidTag("PackedIntegerUnaryOperation", tag)),
        })
    }
}

pub(crate) struct PackedFloatUnary;
impl Field<semantic_vocabulary::PackedFloatUnaryOperation> for PackedFloatUnary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedFloatUnaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedFloatUnaryOperation::*;
        match value {
            SplatF32x8 => writer.u8(0),
            HsumF32x8 => writer.u8(1),
            SqrtF32x4 => writer.u8(2),
            SqrtF64x2 => writer.u8(3),
            ConvertI32x4ToF32x4 => writer.u8(4),
            ConvertF32x4ToI32x4Saturating => writer.u8(5),
            NegF32x4 => writer.u8(6),
            ShuffleF32x4 { control } => {
                writer.u8(7);
                writer.u8(*control);
            }
            AbsF32x4 => writer.u8(8),
            AbsF64x2 => writer.u8(9),
            NegF64x2 => writer.u8(10),
            HsumF32x4 => writer.u8(11),
            HminF32x4 => writer.u8(12),
            HmaxF32x4 => writer.u8(13),
            HsumF64x2 => writer.u8(14),
            HminF64x2 => writer.u8(15),
            HmaxF64x2 => writer.u8(16),
            LoadLeF32x4 => writer.u8(17),
            StoreLeF32x4 => writer.u8(18),
            LoadLeF64x2 => writer.u8(19),
            StoreLeF64x2 => writer.u8(20),
            ConvertF16x4ToF32x4 => writer.u8(21),
            ConvertF16x8ToF32x8 => writer.u8(23),
            ConvertF32x4ToF16x4 => writer.u8(22),
            ConvertF32x8ToF16x8 => writer.u8(24),
            ConvertF32x8ToI32x8Saturating => writer.u8(25),
            ConvertI32x8ToF32x8 => writer.u8(26),
            LowHalfF32x8 => writer.u8(27),
            HighHalfF32x8 => writer.u8(28),
            NegF32x8 => writer.u8(29),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedFloatUnaryOperation, CodecError> {
        use semantic_vocabulary::PackedFloatUnaryOperation::*;
        Ok(match reader.u8()? {
            0 => SplatF32x8,
            1 => HsumF32x8,
            2 => SqrtF32x4,
            3 => SqrtF64x2,
            4 => ConvertI32x4ToF32x4,
            5 => ConvertF32x4ToI32x4Saturating,
            6 => NegF32x4,
            7 => ShuffleF32x4 {
                control: reader.u8()?,
            },
            8 => AbsF32x4,
            9 => AbsF64x2,
            10 => NegF64x2,
            11 => HsumF32x4,
            12 => HminF32x4,
            13 => HmaxF32x4,
            14 => HsumF64x2,
            15 => HminF64x2,
            16 => HmaxF64x2,
            17 => LoadLeF32x4,
            18 => StoreLeF32x4,
            19 => LoadLeF64x2,
            20 => StoreLeF64x2,
            21 => ConvertF16x4ToF32x4,
            23 => ConvertF16x8ToF32x8,
            22 => ConvertF32x4ToF16x4,
            24 => ConvertF32x8ToF16x8,
            25 => ConvertF32x8ToI32x8Saturating,
            26 => ConvertI32x8ToF32x8,
            27 => LowHalfF32x8,
            28 => HighHalfF32x8,
            29 => NegF32x8,
            tag => return Err(CodecError::InvalidTag("PackedFloatUnaryOperation", tag)),
        })
    }
}

pub(crate) struct PackedFloatBinary;
impl Field<semantic_vocabulary::PackedFloatBinaryOperation> for PackedFloatBinary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedFloatBinaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedFloatBinaryOperation::*;
        match value {
            AddF32x4 => writer.u8(0),
            SubF32x4 => writer.u8(1),
            MulF32x4 => writer.u8(2),
            AddF32x8 => writer.u8(4),
            AddF32x16 => writer.u8(25),
            SubF32x8 => writer.u8(5),
            MulF32x8 => writer.u8(6),
            MulF32x16 => writer.u8(26),
            DivF32x4 => writer.u8(8),
            AddF64x2 => writer.u8(9),
            SubF64x2 => writer.u8(10),
            MulF64x2 => writer.u8(11),
            DivF64x2 => writer.u8(12),
            CmpEqF32x4 => writer.u8(13),
            CmpLtF32x4 => writer.u8(14),
            CmpLeF32x4 => writer.u8(15),
            CmpEqF64x2 => writer.u8(16),
            CmpLtF64x2 => writer.u8(17),
            CmpLeF64x2 => writer.u8(18),
            MinF32x4 => writer.u8(19),
            MaxF32x4 => writer.u8(20),
            MinF64x2 => writer.u8(21),
            MaxF64x2 => writer.u8(22),
            MinF32x8 => writer.u8(23),
            MaxF32x8 => writer.u8(24),
            ConcatPairF32x4ToF32x8 => writer.u8(27),
            CmpEqF32x8 => writer.u8(28),
            CmpLtF32x8 => writer.u8(29),
            CmpLeF32x8 => writer.u8(30),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedFloatBinaryOperation, CodecError> {
        use semantic_vocabulary::PackedFloatBinaryOperation::*;
        Ok(match reader.u8()? {
            0 => AddF32x4,
            1 => SubF32x4,
            2 => MulF32x4,
            4 => AddF32x8,
            25 => AddF32x16,
            5 => SubF32x8,
            6 => MulF32x8,
            26 => MulF32x16,
            8 => DivF32x4,
            9 => AddF64x2,
            10 => SubF64x2,
            11 => MulF64x2,
            12 => DivF64x2,
            13 => CmpEqF32x4,
            14 => CmpLtF32x4,
            15 => CmpLeF32x4,
            16 => CmpEqF64x2,
            17 => CmpLtF64x2,
            18 => CmpLeF64x2,
            19 => MinF32x4,
            20 => MaxF32x4,
            21 => MinF64x2,
            22 => MaxF64x2,
            23 => MinF32x8,
            24 => MaxF32x8,
            27 => ConcatPairF32x4ToF32x8,
            28 => CmpEqF32x8,
            29 => CmpLtF32x8,
            30 => CmpLeF32x8,
            tag => return Err(CodecError::InvalidTag("PackedFloatBinaryOperation", tag)),
        })
    }
}

pub(crate) struct PackedIntegerTernary;
impl Field<semantic_vocabulary::PackedIntegerTernaryOperation> for PackedIntegerTernary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedIntegerTernaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedIntegerTernaryOperation::*;
        match value {
            TableLookup2U8x16 => writer.u8(0),
            MulAddI16x8 => writer.u8(1),
            MulSubI16x8 => writer.u8(2),
            WidenMulAddU8x8ToU16x8 => writer.u8(3),
            UdotAddU8x16ToU32x4 => writer.u8(4),
            SdotAddI8x16ToI32x4 => writer.u8(5),
            SdotAddI8x32ToI32x8 => writer.u8(7),
            UsdotAddU8I8x16ToI32x4 => writer.u8(6),
            UsdotAddU8I8x32ToI32x8 => writer.u8(8),
            UsdotAddU8I8x64ToI32x16 => writer.u8(9),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedIntegerTernaryOperation, CodecError> {
        use semantic_vocabulary::PackedIntegerTernaryOperation::*;
        Ok(match reader.u8()? {
            0 => TableLookup2U8x16,
            1 => MulAddI16x8,
            2 => MulSubI16x8,
            3 => WidenMulAddU8x8ToU16x8,
            4 => UdotAddU8x16ToU32x4,
            5 => SdotAddI8x16ToI32x4,
            7 => SdotAddI8x32ToI32x8,
            6 => UsdotAddU8I8x16ToI32x4,
            8 => UsdotAddU8I8x32ToI32x8,
            9 => UsdotAddU8I8x64ToI32x16,
            tag => {
                return Err(CodecError::InvalidTag("PackedIntegerTernaryOperation", tag));
            }
        })
    }
}

pub(crate) struct PackedFloatTernary;
impl Field<semantic_vocabulary::PackedFloatTernaryOperation> for PackedFloatTernary {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::PackedFloatTernaryOperation,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::PackedFloatTernaryOperation::*;
        match value {
            FmaF32x4 => writer.u8(0),
            FmaF32x8 => writer.u8(3),
            FmaF32x16 => writer.u8(7),
            FmaF64x2 => writer.u8(5),
            BitSelectF32x4 => writer.u8(6),
            BitSelectF32x8 => writer.u8(8),
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::PackedFloatTernaryOperation, CodecError> {
        use semantic_vocabulary::PackedFloatTernaryOperation::*;
        Ok(match reader.u8()? {
            0 => FmaF32x4,
            3 => FmaF32x8,
            7 => FmaF32x16,
            5 => FmaF64x2,
            6 => BitSelectF32x4,
            8 => BitSelectF32x8,
            tag => return Err(CodecError::InvalidTag("PackedFloatTernaryOperation", tag)),
        })
    }
}

delegated_fields! {
    Arguments: Vec<StructuralArgument> => encode_structural_arguments, decode_structural_arguments;
    ScalarTermField: ScalarTerm
        => super::super::scalar_term_wire::encode_scalar_term, super::super::scalar_term_wire::decode_scalar_term;
    ScalarTerms: Vec<ScalarTerm> => encode_scalar_terms, decode_scalar_terms;
    ProofTerms: Vec<ProofTerm> => encode_proof_terms, decode_proof_terms;
    StructuralType: terminal_psi::StructuralTypeDeclaration
        => super::super::structural_type_wire::encode_structural_type,
           super::super::structural_type_wire::decode_structural_type;
    CleanupAction: terminal_psi::TerminalAffineCleanupAction
        => super::super::structural_place_wire::encode_affine_cleanup_action,
           super::super::structural_place_wire::decode_affine_cleanup_action;
}

pub(crate) struct ReachArgument;
impl Field<terminal_psi::ClosedReachArgument> for ReachArgument {
    fn write(
        writer: &mut Writer,
        value: &terminal_psi::ClosedReachArgument,
    ) -> Result<(), CodecError> {
        super::super::reach_application_wire::encode_argument(writer, value);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<terminal_psi::ClosedReachArgument, CodecError> {
        super::super::reach_application_wire::decode_argument(reader)
    }
}

macro_rules! optional_packages {
    ($($marker:ident: $empty:literal;)*) => {$(
        pub(crate) struct $marker;
        impl Field<Option<semantic_vocabulary::PackageKeyIdentity>> for $marker {
            fn write(
                writer: &mut Writer,
                value: &Option<semantic_vocabulary::PackageKeyIdentity>,
            ) -> Result<(), CodecError> {
                writer.boolean(value.is_some());
                if let Some(package) = value {
                    writer.bytes(&package.digest());
                }
                Ok(())
            }
            fn read(
                reader: &mut Reader<'_>,
            ) -> Result<Option<semantic_vocabulary::PackageKeyIdentity>, CodecError> {
                if !reader.boolean()? {
                    return Ok(None);
                }
                semantic_vocabulary::PackageKeyIdentity::from_digest(reader.array()?)
                    .map(Some)
                    .ok_or(CodecError::MalformedStructuralFoundation($empty))
            }
        }
    )*};
}
optional_packages! {
    TaskPackage: "task requirement has a zero package identity";
    ExternalPackage: "empty external provider package identity";
    ProviderPackage: "empty provider source package identity";
    BoundaryPackage: "empty boundary package identity";
}

pub(crate) struct Custody;
impl Field<semantic_vocabulary::compiler_evaluation::DeclarationCustody> for Custody {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    ) -> Result<(), CodecError> {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        writer.u8(match value {
            DeclarationCustody::Package(_) => 1,
            DeclarationCustody::Toolchain => 2,
            DeclarationCustody::UnownedUser => 3,
            DeclarationCustody::Missing => 4,
            DeclarationCustody::ToolchainContract => 5,
        });
        if let DeclarationCustody::Package(package) = value {
            ProviderPackage::write(writer, &Some(*package))?;
        }
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::compiler_evaluation::DeclarationCustody, CodecError> {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        Ok(match reader.u8()? {
            1 => DeclarationCustody::Package(ProviderPackage::read(reader)?.ok_or(
                CodecError::MalformedStructuralFoundation(
                    "compiler-evaluation package custody is absent",
                ),
            )?),
            2 => DeclarationCustody::Toolchain,
            3 => DeclarationCustody::UnownedUser,
            4 => DeclarationCustody::Missing,
            5 => DeclarationCustody::ToolchainContract,
            tag => return Err(CodecError::InvalidTag("compiler-evaluation custody", tag)),
        })
    }
}

use terminal_psi::{FxStateOperation, GlobalDescriptorTableOperation, PrivilegeExitKind};
wire_enum! {
    GlobalDescriptorTable: GlobalDescriptorTableOperation, "GlobalDescriptorTableOperation" {
        0 => Store,
        1 => Load,
    }
    FxState: FxStateOperation, "FxStateOperation" {
        0 => Save,
        1 => Restore,
    }
    PrivilegeExit: PrivilegeExitKind, "PrivilegeExitKind" {
        0 => InterruptReturn,
        1 => SystemReturn,
        2 => InterruptReturnFullContext,
        3 => SystemReturnFullContext,
    }
}

use terminal_psi::{SegmentRegister, SegmentReload};
wire_enum! {
    SegmentReloadKind: SegmentReload, "SegmentReload" {
        0 => Code,
        1 => Data,
    }
    SegmentSelectorRegister: SegmentRegister, "SegmentRegister" {
        0 => Code,
        1 => Data,
        2 => Extra,
        3 => Stack,
        4 => Fs,
        5 => Gs,
    }
}

#[cfg(test)]
mod packed_operation_tests {
    use super::{
        Field, PackedFloatBinary, PackedFloatTernary, PackedFloatUnary, PackedIntegerBinary,
        PackedIntegerTernary, PackedIntegerUnary, Reader, Writer,
    };
    use semantic_vocabulary::{
        PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
        PackedIntegerBinaryOperation, PackedIntegerTernaryOperation, PackedIntegerUnaryOperation,
    };

    fn check_selectors<Codec: Field<Operation>, Operation: std::fmt::Debug + PartialEq>(
        selectors: &[(u8, Operation)],
        invalid: &[u8],
    ) {
        for (selector, operation) in selectors {
            let mut writer = Writer::default();
            Codec::write(&mut writer, operation).unwrap();
            let bytes = writer.finish();
            assert_eq!(bytes, [*selector]);
            let mut reader = Reader::new(&bytes);
            assert_eq!(&Codec::read(&mut reader).unwrap(), operation);
            assert_eq!(reader.remaining(), 0);
        }
        for &selector in invalid {
            assert!(matches!(
                Codec::read(&mut Reader::new(&[selector])),
                Err(super::CodecError::InvalidTag(_, tag)) if tag == selector
            ));
        }
    }

    #[test]
    fn packed_selectors_without_immediates_use_one_byte() {
        use PackedIntegerBinaryOperation::*;
        use PackedIntegerUnaryOperation::*;

        check_selectors::<PackedIntegerBinary, _>(
            &[
                (150, UnpackLowBytesU8x16),
                (151, UnpackHighBytesU8x16),
                (152, UnpackLowWordsU8x16),
                (153, UnpackHighWordsU8x16),
                (154, UnpackLowDoublewordsU8x16),
                (155, UnpackHighDoublewordsU8x16),
                (156, UnpackLowQuadwordsU8x16),
                (157, UnpackHighQuadwordsU8x16),
                (158, SaturatingAddU8x32),
                (159, SaturatingSubU8x32),
                (160, ConcatPairI32x4ToI32x8),
                (161, SaturatingAddI8x32),
                (162, SaturatingSubI8x32),
                (163, MinI8x32),
                (164, MaxI8x32),
                (165, CmpGtI8x32),
                (166, BitAndNotU8x32),
                (167, WrappingAddU16x16),
                (168, WrappingSubU16x16),
                (169, WrappingMulU16x16),
                (170, SaturatingAddU16x16),
                (171, SaturatingSubU16x16),
                (172, MinU16x16),
                (173, MaxU16x16),
                (174, CmpEqU16x16),
                (175, BitAndU16x16),
                (176, BitOrU16x16),
                (177, BitXorU16x16),
                (178, WrappingAddI64x4),
                (179, WrappingSubI64x4),
                (180, CmpEqI64x4),
                (181, CmpGtI64x4),
                (182, BitAndI64x4),
                (183, BitOrI64x4),
                (184, BitXorI64x4),
                (185, WrappingAddU16x32),
                (186, WrappingSubU16x32),
                (187, WrappingMulU16x32),
                (188, SaturatingAddU16x32),
                (189, SaturatingSubU16x32),
                (190, MinU16x32),
                (191, MaxU16x32),
                (192, BitAndU16x32),
                (193, BitOrU16x32),
                (194, BitXorU16x32),
                (195, WrappingAddI64x8),
                (196, WrappingSubI64x8),
                (197, BitAndI64x8),
                (198, BitOrI64x8),
                (199, BitXorI64x8),
                (200, WrappingAddI8x64),
                (201, WrappingSubI8x64),
                (202, SaturatingAddI8x64),
                (203, SaturatingSubI8x64),
                (204, MinI8x64),
                (205, MaxI8x64),
                (206, BitAndI8x64),
                (207, BitOrI8x64),
                (208, BitXorI8x64),
            ],
            &[209],
        );
        check_selectors::<PackedIntegerUnary, _>(
            &[
                (75, LoadLeI32x8),
                (76, CastU64x2ToU8x16),
                (77, CastU8x16ToU64x2),
                (78, LowHalfI16x16),
                (79, HighHalfI16x16),
                (80, LowHalfI32x8),
                (81, HighHalfI32x8),
                (82, AbsI8x32),
                (83, BitcastI8x32ToU8x32),
                (84, BitcastU8x32ToI8x32),
                (85, MovemaskU8x32),
                (87, BitcastU8x32ToI16x16),
            ],
            &[88],
        );
        check_selectors::<PackedIntegerTernary, _>(
            &[(9, PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16)],
            &[10],
        );
        check_selectors::<PackedFloatUnary, _>(
            &[
                (27, PackedFloatUnaryOperation::LowHalfF32x8),
                (28, PackedFloatUnaryOperation::HighHalfF32x8),
                (29, PackedFloatUnaryOperation::NegF32x8),
            ],
            &[30],
        );
        check_selectors::<PackedFloatBinary, _>(
            &[
                (25, PackedFloatBinaryOperation::AddF32x16),
                (26, PackedFloatBinaryOperation::MulF32x16),
                (27, PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8),
                (28, PackedFloatBinaryOperation::CmpEqF32x8),
                (29, PackedFloatBinaryOperation::CmpLtF32x8),
                (30, PackedFloatBinaryOperation::CmpLeF32x8),
            ],
            &[3, 7, 31],
        );
        check_selectors::<PackedFloatTernary, _>(
            &[
                (7, PackedFloatTernaryOperation::FmaF32x16),
                (8, PackedFloatTernaryOperation::BitSelectF32x8),
            ],
            &[1, 2, 4, 9],
        );
    }
}

#[cfg(test)]
mod invocation_site_tests {
    use super::wire::{Reader, Writer};
    use super::{Field, List, U32};
    use crate::CodecError;
    use semantic_vocabulary::{EdgeId, InvocationSite, OperationId};

    #[test]
    fn minimum_row_bytes_refuse_the_count_before_reading_any_row() {
        let bytes = [2, 0, 0, 0, 7, 0, 0, 0];
        let mut reader = Reader::new(&bytes);
        assert!(matches!(
            <List<U32, 4> as Field<Vec<u32>>>::read(&mut reader),
            Err(CodecError::UnexpectedEnd)
        ));
        assert_eq!(reader.remaining(), 4);
        let rows = vec![7, 9];
        let mut existing = Writer::default();
        <List<U32> as Field<Vec<u32>>>::write(&mut existing, &rows).unwrap();
        let mut bounded = Writer::default();
        <List<U32, 4> as Field<Vec<u32>>>::write(&mut bounded, &rows).unwrap();
        let bytes = bounded.finish();
        assert_eq!(bytes, existing.finish());
        assert_eq!(
            <List<U32, 4> as Field<Vec<u32>>>::read(&mut Reader::new(&bytes)).unwrap(),
            rows
        );
    }

    #[test]
    fn invocation_identity_retains_cleanup_edge_and_action_ordinal() {
        let mut encodings = Vec::new();
        for site in [
            InvocationSite::Operation(OperationId::new(1).unwrap()),
            InvocationSite::ExternalCompletion(EdgeId::new(2).unwrap()),
            InvocationSite::InvokeNoNormal(EdgeId::new(2).unwrap()),
            InvocationSite::Cleanup {
                edge: EdgeId::new(2).unwrap(),
                action_ordinal: 0,
            },
            InvocationSite::Cleanup {
                edge: EdgeId::new(2).unwrap(),
                action_ordinal: 1,
            },
            InvocationSite::Cleanup {
                edge: EdgeId::new(3).unwrap(),
                action_ordinal: 0,
            },
        ] {
            let mut writer = Writer::default();
            super::InvocationSite::write(&mut writer, &site).unwrap();
            let bytes = writer.finish();
            let mut expected = Vec::new();
            site.encode_identity(&mut expected);
            assert_eq!(bytes, expected);
            let mut reader = Reader::new(&bytes);
            assert_eq!(super::InvocationSite::read(&mut reader).unwrap(), site);
            assert_eq!(reader.remaining(), 0);
            assert!(!encodings.contains(&bytes));
            encodings.push(bytes);
        }
        let cleanup = encodings.last().unwrap();
        assert_eq!(cleanup.len(), 13);
        for length in 0..cleanup.len() {
            assert!(super::InvocationSite::read(&mut Reader::new(&cleanup[..length])).is_err());
        }
    }
}
