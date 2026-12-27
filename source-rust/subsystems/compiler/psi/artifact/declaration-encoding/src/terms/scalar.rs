// Postorder term-table codec for `ScalarTerm` expressions, including versioned
// field observations, wide integer literals, and structural read projections.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerType, PropositionError, ScalarReadProjection, ScalarTerm,
};

use crate::CodecError;
use crate::structural_fields::{
    decode_canonical_structural_field, decode_ieee_float_format, encode_canonical_structural_field,
    encode_ieee_float_format,
};
use crate::terms::scalar_types::{
    decode_integer_type, decode_integer_value, decode_scalar_type, encode_integer_type,
    encode_integer_value, encode_scalar_type,
};
use crate::terms::table::{
    ChildSink, TableChildren, TermEncoding, TermTableScratch, encode_term_table,
};
use crate::wire::{Reader, Writer};

pub fn encode_scalar_terms(writer: &mut Writer, terms: &[ScalarTerm]) -> Result<(), CodecError> {
    writer.len("scalar terms", terms.len())?;
    for term in terms {
        encode_scalar_term(writer, term)?;
    }
    Ok(())
}

/// Encodes one scalar term as a postorder table (`crate::terms::table`).
pub fn encode_scalar_term(writer: &mut Writer, term: &ScalarTerm) -> Result<(), CodecError> {
    encode_term_table::<ScalarTermTable>(writer, term)
}

pub fn decode_scalar_terms(reader: &mut Reader<'_>) -> Result<Vec<ScalarTerm>, CodecError> {
    let count = crate::wire::bounded_count(reader, 5)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
    let mut scratch = TermTableScratch::new();
    for _ in 0..count {
        values.push(decode_scalar_term_in(reader, &mut scratch)?);
    }
    Ok(values)
}

/// Canonical ordering retains symbolic widths during checking.
pub fn canonical_scalar_term_order_key(term: &ScalarTerm) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::checking_identity();
    encode_scalar_term(&mut writer, term)?;
    Ok(writer.finish())
}

pub fn decode_scalar_term(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    crate::terms::with_term_decode_scratch(|scratch| {
        decode_scalar_term_in(reader, &mut scratch.scalar)
    })
}

#[inline(always)]
fn decode_value_leaf(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<12>() {
        let raw_id = u64::from_le_bytes([
            chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
        ]);
        if let Some(value_id) = semantic_vocabulary::ValueId::new(raw_id)
            && chunk[8] == 2
            && (chunk[9] == 1 || chunk[9] == 2)
        {
            let bits = u16::from_le_bytes([chunk[10], chunk[11]]);
            if (1..=128).contains(&bits) {
                let sign = if chunk[9] == 1 {
                    semantic_vocabulary::IntegerSign::Signed
                } else {
                    semantic_vocabulary::IntegerSign::Unsigned
                };
                if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                    reader.skip(12);
                    if reader.tracks_integer_types() {
                        reader.record_integer_type(integer)?;
                    }
                    return Ok(ScalarTerm::value(
                        value_id,
                        semantic_vocabulary::ScalarType::Integer(integer),
                    ));
                }
            }
        }
    }
    Ok(ScalarTerm::value(
        reader.id("ValueId")?,
        decode_scalar_type(reader)?,
    ))
}

#[inline(always)]
fn decode_integer_leaf(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<20>()
        && (chunk[0] == 1 || chunk[0] == 2)
        && (chunk[3] == 1 || chunk[3] == 2)
    {
        let bits = u16::from_le_bytes([chunk[1], chunk[2]]);
        if (1..=128).contains(&bits) {
            let sign = if chunk[0] == 1 {
                semantic_vocabulary::IntegerSign::Signed
            } else {
                semantic_vocabulary::IntegerSign::Unsigned
            };
            if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                let raw_value = u128::from_le_bytes([
                    chunk[4], chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10],
                    chunk[11], chunk[12], chunk[13], chunk[14], chunk[15], chunk[16], chunk[17],
                    chunk[18], chunk[19],
                ]);
                let value = if chunk[3] == 1 {
                    semantic_vocabulary::IntegerValue::Signed(raw_value as i128)
                } else {
                    semantic_vocabulary::IntegerValue::Unsigned(raw_value)
                };
                if let Ok(term) = ScalarTerm::integer(integer, value) {
                    if reader.tracks_integer_types() {
                        reader.record_integer_type(integer)?;
                    }
                    reader.skip(20);
                    return Ok(term);
                }
            }
        }
    }
    let scalar_type = decode_integer_type(reader)?;
    let value = decode_integer_value(reader)?;
    ScalarTerm::integer(scalar_type, value).map_err(CodecError::MalformedProposition)
}

#[inline]
fn decode_scalar_leaf_with_tag(tag: u8, reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    match tag {
        1 => decode_value_leaf(reader),
        2 => Ok(ScalarTerm::boolean(reader.boolean()?)),
        3 => decode_integer_leaf(reader),
        34 | 42 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            Ok(ScalarTerm::BooleanField {
                version: if tag == 34 {
                    semantic_vocabulary::ContentPlaceVersion::Current
                } else {
                    semantic_vocabulary::ContentPlaceVersion::Entry
                },
                root,
                path,
            })
        }
        35 | 43 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            Ok(ScalarTerm::IntegerField {
                version: if tag == 35 {
                    semantic_vocabulary::ContentPlaceVersion::Current
                } else {
                    semantic_vocabulary::ContentPlaceVersion::Entry
                },
                root,
                path,
                scalar_type: decode_integer_type(reader)?,
            })
        }
        36 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            Ok(ScalarTerm::view_extent(
                root,
                path,
                decode_integer_type(reader)?,
            ))
        }
        41 => Ok(ScalarTerm::Application {
            application: reader.id("ScalarApplicationId")?,
            scalar_type: decode_scalar_type(reader)?,
        }),
        _ => {
            let mut children = TableChildren::empty(ScalarTermTable::LABEL);
            read_scalar_row_with_tag(tag, reader, &mut children)
        }
    }
}

#[inline]
pub fn decode_scalar_term_in(
    reader: &mut Reader<'_>,
    scratch: &mut TermTableScratch<ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    if let Some(prefix) = reader.peek_chunk::<5>()
        && prefix[0] == 1
        && prefix[1] == 0
        && prefix[2] == 0
        && prefix[3] == 0
    {
        match prefix[4] {
            1 => {
                if let Some(chunk) = reader.peek_chunk::<17>()
                    && chunk[13] == 2
                    && (chunk[14] == 1 || chunk[14] == 2)
                {
                    let raw_id = u64::from_le_bytes([
                        chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10], chunk[11],
                        chunk[12],
                    ]);
                    let bits = u16::from_le_bytes([chunk[15], chunk[16]]);
                    if (1..=128).contains(&bits)
                        && let Some(value_id) = semantic_vocabulary::ValueId::new(raw_id)
                    {
                        let sign = if chunk[14] == 1 {
                            semantic_vocabulary::IntegerSign::Signed
                        } else {
                            semantic_vocabulary::IntegerSign::Unsigned
                        };
                        if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                            reader.skip(17);
                            if reader.tracks_integer_types() {
                                crate::terms::scalar_types::record_tracked_integer_type(
                                    reader, integer,
                                )?;
                            }
                            return Ok(ScalarTerm::value(
                                value_id,
                                semantic_vocabulary::ScalarType::Integer(integer),
                            ));
                        }
                    }
                }
            }
            3 => {
                if let Some(chunk) = reader.peek_chunk::<25>()
                    && (chunk[5] == 1 || chunk[5] == 2)
                    && (chunk[8] == 1 || chunk[8] == 2)
                {
                    let bits = u16::from_le_bytes([chunk[6], chunk[7]]);
                    if (1..=128).contains(&bits) {
                        let sign = if chunk[5] == 1 {
                            semantic_vocabulary::IntegerSign::Signed
                        } else {
                            semantic_vocabulary::IntegerSign::Unsigned
                        };
                        if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                            let raw_value = u128::from_le_bytes([
                                chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14],
                                chunk[15], chunk[16], chunk[17], chunk[18], chunk[19], chunk[20],
                                chunk[21], chunk[22], chunk[23], chunk[24],
                            ]);
                            let value = if chunk[8] == 1 {
                                semantic_vocabulary::IntegerValue::Signed(raw_value as i128)
                            } else {
                                semantic_vocabulary::IntegerValue::Unsigned(raw_value)
                            };
                            if let Ok(term) = ScalarTerm::integer(integer, value) {
                                reader.skip(25);
                                if reader.tracks_integer_types() {
                                    crate::terms::scalar_types::record_tracked_integer_type(
                                        reader, integer,
                                    )?;
                                }
                                return Ok(term);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let count = crate::wire::bounded_count(reader, 1)?;
    if count == 1 {
        let tag = reader.u8()?;
        return decode_scalar_leaf_with_tag(tag, reader);
    }
    decode_scalar_term_multi_in(reader, count, scratch)
}

#[inline(never)]
fn decode_scalar_term_multi_in(
    reader: &mut Reader<'_>,
    count: usize,
    scratch: &mut TermTableScratch<ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    if count == 2
        && let Some(&[first_tag]) = reader.peek_chunk::<1>()
        && matches!(first_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41 | 42 | 43)
    {
        reader.skip(1);
        let first = decode_scalar_leaf_with_tag(first_tag, reader)?;
        if let Some(&[10, 0, 0, 0, 0]) = reader.peek_chunk::<5>() {
            reader.skip(5);
            return ScalarTerm::boolean_not(first).map_err(CodecError::MalformedProposition);
        }
        return scratch.finish_rows_from(
            ScalarTermTable::LABEL,
            2,
            read_scalar_row,
            reader,
            first,
            None,
        );
    }
    if count == 3
        && let Some(&[first_tag]) = reader.peek_chunk::<1>()
        && matches!(first_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41 | 42 | 43)
    {
        reader.skip(1);
        let first = decode_scalar_leaf_with_tag(first_tag, reader)?;
        if let Some(&[second_tag]) = reader.peek_chunk::<1>()
            && matches!(second_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41 | 42 | 43)
        {
            reader.skip(1);
            let second = decode_scalar_leaf_with_tag(second_tag, reader)?;
            if let Some(&[op_tag]) = reader.peek_chunk::<1>()
                && matches!(op_tag, 4..=9 | 11..=17 | 25..=33)
            {
                reader.skip(1);
                if op_tag == 11 {
                    if reader.peek_chunk::<8>() == Some(&[0, 0, 0, 0, 1, 0, 0, 0]) {
                        reader.skip(8);
                        return ScalarTerm::boolean_equal(first, second)
                            .map_err(CodecError::MalformedProposition);
                    }
                    let first_handle = reader.u32()?;
                    if first_handle != 0 {
                        return Err(if first_handle >= 2 {
                            CodecError::TermTableForwardReference(ScalarTermTable::LABEL)
                        } else {
                            CodecError::NonCanonicalTermTable(ScalarTermTable::LABEL)
                        });
                    }
                    let second_handle = reader.u32()?;
                    return Err(if second_handle >= 2 {
                        CodecError::TermTableForwardReference(ScalarTermTable::LABEL)
                    } else {
                        CodecError::NonCanonicalTermTable(ScalarTermTable::LABEL)
                    });
                }
                let scalar_type = decode_integer_type(reader)?;
                if reader.peek_chunk::<8>() == Some(&[0, 0, 0, 0, 1, 0, 0, 0]) {
                    reader.skip(8);
                    let result = match op_tag {
                        4 => ScalarTerm::wrapping_integer_add(scalar_type, first, second),
                        5 => ScalarTerm::saturating_integer_add(scalar_type, first, second),
                        6 => ScalarTerm::wrapping_integer_subtract(scalar_type, first, second),
                        7 => ScalarTerm::saturating_integer_subtract(scalar_type, first, second),
                        8 => ScalarTerm::wrapping_integer_multiply(scalar_type, first, second),
                        9 => ScalarTerm::saturating_integer_multiply(scalar_type, first, second),
                        12 => ScalarTerm::integer_equal(scalar_type, first, second),
                        13 => ScalarTerm::integer_less_than(scalar_type, first, second),
                        14 => ScalarTerm::integer_less_or_equal(scalar_type, first, second),
                        15 => ScalarTerm::integer_bitwise_and(scalar_type, first, second),
                        16 => ScalarTerm::integer_bitwise_or(scalar_type, first, second),
                        17 => ScalarTerm::integer_bitwise_xor(scalar_type, first, second),
                        25 => ScalarTerm::exact_integer_add(scalar_type, first, second),
                        26 => ScalarTerm::exact_integer_subtract(scalar_type, first, second),
                        27 => ScalarTerm::exact_integer_multiply(scalar_type, first, second),
                        28 => ScalarTerm::exact_integer_divide(scalar_type, first, second),
                        29 => ScalarTerm::exact_integer_remainder(scalar_type, first, second),
                        30 => ScalarTerm::wrapping_integer_divide(scalar_type, first, second),
                        31 => ScalarTerm::wrapping_integer_remainder(scalar_type, first, second),
                        32 => ScalarTerm::saturating_integer_divide(scalar_type, first, second),
                        33 => ScalarTerm::saturating_integer_remainder(scalar_type, first, second),
                        _ => unreachable!(),
                    };
                    return result.map_err(CodecError::MalformedProposition);
                }
                let first_handle = reader.u32()?;
                if first_handle != 0 {
                    return Err(if first_handle >= 2 {
                        CodecError::TermTableForwardReference(ScalarTermTable::LABEL)
                    } else {
                        CodecError::NonCanonicalTermTable(ScalarTermTable::LABEL)
                    });
                }
                let second_handle = reader.u32()?;
                return Err(if second_handle >= 2 {
                    CodecError::TermTableForwardReference(ScalarTermTable::LABEL)
                } else {
                    CodecError::NonCanonicalTermTable(ScalarTermTable::LABEL)
                });
            }
            return scratch.finish_rows_from(
                ScalarTermTable::LABEL,
                3,
                read_scalar_row,
                reader,
                first,
                Some(second),
            );
        }
        return scratch.finish_rows_from(
            ScalarTermTable::LABEL,
            3,
            read_scalar_row,
            reader,
            first,
            None,
        );
    }
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(ScalarTermTable::LABEL));
    }
    crate::terms::table::decode_term_table_in_with_count::<ScalarTermTable>(reader, count, scratch)
}

struct ScalarTermTable;

impl TermEncoding for ScalarTermTable {
    type Term = ScalarTerm;
    const LABEL: &'static str = "scalar term";

    #[inline]
    fn is_leaf(term: &Self::Term) -> bool {
        match term {
            semantic_vocabulary::scalar_term_leaf_pattern!() => true,
            ScalarTerm::DeclarationApplication { arguments, .. } => arguments.is_empty(),
            ScalarTerm::StructuralRead { path, .. } => !path
                .iter()
                .any(|segment| matches!(segment, ScalarReadProjection::Index(_))),
            semantic_vocabulary::scalar_term_unary_operand!()
            | semantic_vocabulary::scalar_term_binary_operands!() => false,
        }
    }

    #[inline(always)]
    fn try_encode_small(term: &Self::Term, writer: &mut Writer) -> Result<bool, CodecError> {
        match term {
            semantic_vocabulary::scalar_term_unary_operand!(operand) if Self::is_leaf(operand) => {
                writer.u32(2);
                write_scalar_row(writer, operand)?;
                write_scalar_row(writer, term)?;
                writer.bytes(&[0, 0, 0, 0]);
                Ok(true)
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right)
                if Self::is_leaf(left) && Self::is_leaf(right) =>
            {
                writer.u32(3);
                write_scalar_row(writer, left)?;
                write_scalar_row(writer, right)?;
                write_scalar_row(writer, term)?;
                writer.bytes(&[0, 0, 0, 0, 1, 0, 0, 0]);
                Ok(true)
            }
            semantic_vocabulary::scalar_term_leaf_pattern!()
            | semantic_vocabulary::scalar_term_unary_operand!()
            | semantic_vocabulary::scalar_term_binary_operands!()
            | ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::StructuralRead { .. } => Ok(false),
        }
    }

    fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>) {
        match term {
            semantic_vocabulary::scalar_term_leaf_pattern!() => {}
            ScalarTerm::DeclarationApplication { arguments, .. } => children.extend(arguments),
            ScalarTerm::StructuralRead { path, .. } => {
                for segment in path {
                    if let ScalarReadProjection::Index(index) = segment {
                        children.push(index);
                    }
                }
            }
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                children.push(operand.as_ref());
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                children.extend([left.as_ref(), right.as_ref()]);
            }
        }
    }

    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
        write_scalar_row(writer, term)
    }

    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError> {
        read_scalar_row(reader, children)
    }
}

/// One row: the form tag and fields; operand handles follow in the table.
/// Every node passes its local check, as the decoder's constructors require.
fn write_scalar_row(writer: &mut Writer, term: &ScalarTerm) -> Result<(), CodecError> {
    term.validate_after_operands()
        .map_err(CodecError::MalformedProposition)?;
    match term {
        ScalarTerm::DeclarationApplication {
            declaration,
            arguments,
            scalar_type,
        } => {
            if !writer.is_checking_identity() {
                return Err(CodecError::MalformedStructuralFoundation(
                    "an erased declaration application needs its checked signature for publication",
                ));
            }
            // @Volatile: Tag 42 is shared with `BooleanField { version: Entry }`,
            // which is safe only because `DeclarationApplication` is restricted
            // to `Writer::checking_identity()` and never decoded by `read_scalar_row`.
            writer.u8(42);
            encode_scalar_type(writer, *scalar_type)?;
            match declaration {
                semantic_vocabulary::ClauseDeclaration::Source { supplier, member } => {
                    writer.boolean(supplier.is_some());
                    if let Some((slot, generation)) = supplier {
                        writer.u32(*slot);
                        writer.u32(*generation);
                    }
                    writer.u32(member.0);
                    writer.u32(member.1);
                }
                semantic_vocabulary::ClauseDeclaration::Selected(selection) => {
                    writer.u8(2);
                    writer.bytes(selection);
                }
            }
            writer.len("erased declaration arguments", arguments.len())?;
        }
        ScalarTerm::Application {
            application,
            scalar_type,
        } => {
            writer.u8(41);
            writer.id(*application);
            encode_scalar_type(writer, *scalar_type)?;
        }
        ScalarTerm::StructuralRead {
            root,
            path,
            scalar_type,
        } => {
            writer.u8(40);
            writer.id(*root);
            encode_scalar_type(writer, *scalar_type)?;
            writer.reserve(4usize.saturating_add(path.len()));
            writer.len("scalar read path", path.len())?;
            for projection in path {
                match projection {
                    ScalarReadProjection::Referent => writer.u8(5),
                    ScalarReadProjection::Extent => writer.u8(6),
                    ScalarReadProjection::Alignment => writer.u8(7),
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(field)) => {
                        writer.u8(1);
                        writer.id(*field);
                    }
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(
                        index,
                    )) => {
                        writer.u8(2);
                        writer.u64(*index);
                    }
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::Case(case)) => {
                        writer.u8(3);
                        writer.id(*case);
                    }
                    ScalarReadProjection::Static(CanonicalStructuralPathSegment::Referent) => {
                        return Err(CodecError::MalformedProposition(
                            semantic_vocabulary::PropositionError::NonCanonicalScalarReadProjection,
                        ));
                    }
                    ScalarReadProjection::Index(_) => writer.u8(4),
                }
            }
        }
        ScalarTerm::IeeeFloatField {
            version,
            root,
            path,
            format,
        } => {
            writer.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 38,
                semantic_vocabulary::ContentPlaceVersion::Entry => 44,
            });
            encode_canonical_structural_field(writer, *root, path, "IEEE float field path")?;
            encode_ieee_float_format(writer, *format);
        }
        ScalarTerm::WideInteger { scalar_type, value } => {
            writer.u8(45);
            encode_integer_type(writer, *scalar_type)?;
            writer.boolean(value.is_negative());
            let words = value.magnitude_words();
            writer.reserve(4usize.saturating_add(words.len().saturating_mul(8)));
            writer.len("integer magnitude", words.len())?;
            for &word in words {
                writer.u64(word);
            }
        }
        ScalarTerm::IeeeFloatLiteral(value) => {
            writer.u8(37);
            match value {
                semantic_vocabulary::IeeeFloatValue::Binary32(bits) => {
                    writer.u8(1);
                    writer.u32(*bits);
                }
                semantic_vocabulary::IeeeFloatValue::Binary64(bits) => {
                    writer.u8(2);
                    writer.u64(*bits);
                }
            }
        }
        ScalarTerm::Value { id, scalar_type } => {
            writer.u8(1);
            writer.id(*id);
            encode_scalar_type(writer, *scalar_type)?;
        }
        ScalarTerm::BooleanField {
            version,
            root,
            path,
        } => {
            writer.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 34,
                semantic_vocabulary::ContentPlaceVersion::Entry => 42,
            });
            encode_canonical_structural_field(writer, *root, path, "Boolean field path")?;
        }
        ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type,
        } => {
            writer.u8(match version {
                semantic_vocabulary::ContentPlaceVersion::Current => 35,
                semantic_vocabulary::ContentPlaceVersion::Entry => 43,
            });
            encode_canonical_structural_field(writer, *root, path, "Integer field path")?;
            encode_integer_type(writer, *scalar_type)?;
        }
        ScalarTerm::ByteSequencePredicate {
            predicate,
            root,
            path,
        } => {
            writer.u8(39);
            writer.u8(predicate.mask_bit());
            encode_canonical_structural_field(writer, *root, path, "Byte predicate path")?;
        }
        ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        } => {
            writer.u8(36);
            encode_canonical_structural_field(writer, *root, path, "View extent path")?;
            encode_integer_type(writer, *scalar_type)?;
        }
        ScalarTerm::Boolean(value) => {
            writer.u8(2);
            writer.u8(u8::from(*value));
        }
        ScalarTerm::BooleanNot { .. } => writer.u8(10),
        ScalarTerm::BooleanEqual { .. } => writer.u8(11),
        ScalarTerm::IeeeFloatBits { format, .. } => {
            writer.u8(46);
            encode_ieee_float_format(writer, *format);
        }
        ScalarTerm::IntegerBitwiseNot { scalar_type, .. } => {
            writer.u8(20);
            encode_integer_type(writer, *scalar_type)?;
        }
        ScalarTerm::IntegerWiden {
            source_type,
            target_type,
            ..
        } => typed_pair_row(writer, 21, *source_type, *target_type)?,
        ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            ..
        } => typed_pair_row(writer, 22, *source_type, *target_type)?,
        ScalarTerm::WrappingIntegerShiftLeft {
            value_type,
            count_type,
            ..
        } => typed_pair_row(writer, 18, *value_type, *count_type)?,
        ScalarTerm::WrappingIntegerShiftRight {
            value_type,
            count_type,
            ..
        } => typed_pair_row(writer, 19, *value_type, *count_type)?,
        ScalarTerm::ExactIntegerShiftRight {
            value_type,
            count_type,
            ..
        } => typed_pair_row(writer, 23, *value_type, *count_type)?,
        ScalarTerm::ExactIntegerShiftLeft {
            value_type,
            count_type,
            ..
        } => typed_pair_row(writer, 24, *value_type, *count_type)?,
        ScalarTerm::Integer { scalar_type, value } => {
            writer.u8(3);
            encode_integer_type(writer, *scalar_type)?;
            encode_integer_value(writer, *value);
        }
        ScalarTerm::IntegerEqual { scalar_type, .. } => typed_row(writer, 12, *scalar_type)?,
        ScalarTerm::IntegerLessThan { scalar_type, .. } => typed_row(writer, 13, *scalar_type)?,
        ScalarTerm::IntegerLessOrEqual { scalar_type, .. } => typed_row(writer, 14, *scalar_type)?,
        ScalarTerm::IntegerBitwiseAnd { scalar_type, .. } => typed_row(writer, 15, *scalar_type)?,
        ScalarTerm::IntegerBitwiseOr { scalar_type, .. } => typed_row(writer, 16, *scalar_type)?,
        ScalarTerm::IntegerBitwiseXor { scalar_type, .. } => typed_row(writer, 17, *scalar_type)?,
        ScalarTerm::ExactIntegerAdd { scalar_type, .. } => typed_row(writer, 25, *scalar_type)?,
        ScalarTerm::ExactIntegerSubtract { scalar_type, .. } => {
            typed_row(writer, 26, *scalar_type)?
        }
        ScalarTerm::ExactIntegerMultiply { scalar_type, .. } => {
            typed_row(writer, 27, *scalar_type)?
        }
        ScalarTerm::ExactIntegerDivide { scalar_type, .. } => typed_row(writer, 28, *scalar_type)?,
        ScalarTerm::ExactIntegerRemainder { scalar_type, .. } => {
            typed_row(writer, 29, *scalar_type)?
        }
        ScalarTerm::WrappingIntegerDivide { scalar_type, .. } => {
            typed_row(writer, 30, *scalar_type)?
        }
        ScalarTerm::WrappingIntegerRemainder { scalar_type, .. } => {
            typed_row(writer, 31, *scalar_type)?
        }
        ScalarTerm::SaturatingIntegerDivide { scalar_type, .. } => {
            typed_row(writer, 32, *scalar_type)?
        }
        ScalarTerm::SaturatingIntegerRemainder { scalar_type, .. } => {
            typed_row(writer, 33, *scalar_type)?
        }
        ScalarTerm::WrappingIntegerAdd { scalar_type, .. } => typed_row(writer, 4, *scalar_type)?,
        ScalarTerm::SaturatingIntegerAdd { scalar_type, .. } => typed_row(writer, 5, *scalar_type)?,
        ScalarTerm::WrappingIntegerSubtract { scalar_type, .. } => {
            typed_row(writer, 6, *scalar_type)?
        }
        ScalarTerm::SaturatingIntegerSubtract { scalar_type, .. } => {
            typed_row(writer, 7, *scalar_type)?
        }
        ScalarTerm::WrappingIntegerMultiply { scalar_type, .. } => {
            typed_row(writer, 8, *scalar_type)?
        }
        ScalarTerm::SaturatingIntegerMultiply { scalar_type, .. } => {
            typed_row(writer, 9, *scalar_type)?
        }
    }
    Ok(())
}

fn typed_row(writer: &mut Writer, tag: u8, scalar_type: IntegerType) -> Result<(), CodecError> {
    writer.u8(tag);
    encode_integer_type(writer, scalar_type)?;
    Ok(())
}

fn typed_pair_row(
    writer: &mut Writer,
    tag: u8,
    first: IntegerType,
    second: IntegerType,
) -> Result<(), CodecError> {
    writer.u8(tag);
    encode_integer_type(writer, first)?;
    encode_integer_type(writer, second)?;
    Ok(())
}

#[inline(always)]
fn two(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<(ScalarTerm, ScalarTerm), CodecError> {
    children.take_two(reader)
}

#[inline(always)]
fn one(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    children.take_one(reader)
}

#[inline(always)]
fn binary_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
    constructor: impl FnOnce(
        IntegerType,
        ScalarTerm,
        ScalarTerm,
    ) -> Result<ScalarTerm, PropositionError>,
) -> Result<ScalarTerm, CodecError> {
    let scalar_type = decode_integer_type(reader)?;
    let (left, right) = two(reader, children)?;
    constructor(scalar_type, left, right).map_err(CodecError::MalformedProposition)
}

#[inline(always)]
fn typed_pair_binary_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
    constructor: impl FnOnce(
        IntegerType,
        IntegerType,
        ScalarTerm,
        ScalarTerm,
    ) -> Result<ScalarTerm, PropositionError>,
) -> Result<ScalarTerm, CodecError> {
    let first = decode_integer_type(reader)?;
    let second = decode_integer_type(reader)?;
    let (value, count) = two(reader, children)?;
    constructor(first, second, value, count).map_err(CodecError::MalformedProposition)
}

#[inline(always)]
fn typed_pair_unary_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
    constructor: impl FnOnce(
        IntegerType,
        IntegerType,
        ScalarTerm,
    ) -> Result<ScalarTerm, PropositionError>,
) -> Result<ScalarTerm, CodecError> {
    let source = decode_integer_type(reader)?;
    let target = decode_integer_type(reader)?;
    let operand = one(reader, children)?;
    constructor(source, target, operand).map_err(CodecError::MalformedProposition)
}

fn read_scalar_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    let tag = reader.u8()?;
    read_scalar_row_with_tag(tag, reader, children)
}

#[inline]
fn read_scalar_row_with_tag(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    Ok(match tag {
        1 => decode_value_leaf(reader)?,
        2 => ScalarTerm::boolean(reader.boolean()?),
        3 => decode_integer_leaf(reader)?,
        4 => binary_row(reader, children, ScalarTerm::wrapping_integer_add)?,
        5 => binary_row(reader, children, ScalarTerm::saturating_integer_add)?,
        6 => binary_row(reader, children, ScalarTerm::wrapping_integer_subtract)?,
        7 => binary_row(reader, children, ScalarTerm::saturating_integer_subtract)?,
        8 => binary_row(reader, children, ScalarTerm::wrapping_integer_multiply)?,
        9 => binary_row(reader, children, ScalarTerm::saturating_integer_multiply)?,
        10 => ScalarTerm::boolean_not(one(reader, children)?)
            .map_err(CodecError::MalformedProposition)?,
        11 => {
            let (left, right) = two(reader, children)?;
            ScalarTerm::boolean_equal(left, right).map_err(CodecError::MalformedProposition)?
        }
        12 => binary_row(reader, children, ScalarTerm::integer_equal)?,
        13 => binary_row(reader, children, ScalarTerm::integer_less_than)?,
        14 => binary_row(reader, children, ScalarTerm::integer_less_or_equal)?,
        15 => binary_row(reader, children, ScalarTerm::integer_bitwise_and)?,
        16 => binary_row(reader, children, ScalarTerm::integer_bitwise_or)?,
        17 => binary_row(reader, children, ScalarTerm::integer_bitwise_xor)?,
        25 => binary_row(reader, children, ScalarTerm::exact_integer_add)?,
        26 => binary_row(reader, children, ScalarTerm::exact_integer_subtract)?,
        27 => binary_row(reader, children, ScalarTerm::exact_integer_multiply)?,
        28 => binary_row(reader, children, ScalarTerm::exact_integer_divide)?,
        29 => binary_row(reader, children, ScalarTerm::exact_integer_remainder)?,
        34 | 42 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            ScalarTerm::BooleanField {
                version: if tag == 34 {
                    semantic_vocabulary::ContentPlaceVersion::Current
                } else {
                    semantic_vocabulary::ContentPlaceVersion::Entry
                },
                root,
                path,
            }
        }
        35 | 43 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            ScalarTerm::IntegerField {
                version: if tag == 35 {
                    semantic_vocabulary::ContentPlaceVersion::Current
                } else {
                    semantic_vocabulary::ContentPlaceVersion::Entry
                },
                root,
                path,
                scalar_type: decode_integer_type(reader)?,
            }
        }
        36 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            ScalarTerm::view_extent(root, path, decode_integer_type(reader)?)
        }
        _ => return read_scalar_row_cold(tag, reader, children),
    })
}

#[cold]
#[inline(never)]
fn read_scalar_row_cold(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    Ok(match tag {
        41 => ScalarTerm::Application {
            application: reader.id("ScalarApplicationId")?,
            scalar_type: decode_scalar_type(reader)?,
        },
        18 => typed_pair_binary_row(reader, children, ScalarTerm::wrapping_integer_shift_left)?,
        19 => typed_pair_binary_row(reader, children, ScalarTerm::wrapping_integer_shift_right)?,
        20 => {
            let scalar_type = decode_integer_type(reader)?;
            let operand = one(reader, children)?;
            ScalarTerm::integer_bitwise_not(scalar_type, operand)
                .map_err(CodecError::MalformedProposition)?
        }
        46 => {
            let format = decode_ieee_float_format(reader)?;
            let operand = one(reader, children)?;
            ScalarTerm::ieee_float_bits(format, operand)
                .map_err(CodecError::MalformedProposition)?
        }
        21 => typed_pair_unary_row(reader, children, ScalarTerm::integer_widen)?,
        22 => typed_pair_unary_row(reader, children, ScalarTerm::integer_exact_cast)?,
        23 => typed_pair_binary_row(reader, children, ScalarTerm::exact_integer_shift_right)?,
        24 => typed_pair_binary_row(reader, children, ScalarTerm::exact_integer_shift_left)?,
        30 => binary_row(reader, children, ScalarTerm::wrapping_integer_divide)?,
        31 => binary_row(reader, children, ScalarTerm::wrapping_integer_remainder)?,
        32 => binary_row(reader, children, ScalarTerm::saturating_integer_divide)?,
        33 => binary_row(reader, children, ScalarTerm::saturating_integer_remainder)?,
        37 => ScalarTerm::IeeeFloatLiteral(match reader.u8()? {
            1 => semantic_vocabulary::IeeeFloatValue::Binary32(reader.u32()?),
            2 => semantic_vocabulary::IeeeFloatValue::Binary64(reader.u64()?),
            tag => return Err(CodecError::InvalidTag("IeeeFloatValue", tag)),
        }),
        38 | 44 => {
            let (root, path) = decode_canonical_structural_field(reader)?;
            let term = ScalarTerm::IeeeFloatField {
                version: if tag == 38 {
                    semantic_vocabulary::ContentPlaceVersion::Current
                } else {
                    semantic_vocabulary::ContentPlaceVersion::Entry
                },
                root,
                path,
                format: decode_ieee_float_format(reader)?,
            };
            term.validate_after_operands()
                .map_err(CodecError::MalformedProposition)?;
            term
        }
        39 => {
            let predicate = match reader.u8()? {
                1 => semantic_vocabulary::ByteSequencePredicate::ValidUtf8,
                2 => semantic_vocabulary::ByteSequencePredicate::NoNul,
                4 => semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
                8 => semantic_vocabulary::ByteSequencePredicate::NonEmpty,
                tag => return Err(CodecError::InvalidTag("ByteSequencePredicate", tag)),
            };
            let (root, path) = decode_canonical_structural_field(reader)?;
            ScalarTerm::byte_sequence_predicate(predicate, root, path)
        }
        40 => {
            let root = reader.id("PlaceId")?;
            let scalar_type = decode_scalar_type(reader)?;
            let segment_count = crate::wire::bounded_count(reader, 1)?;
            let mut path = Vec::new();
            if segment_count > 0 {
                path.try_reserve_exact(segment_count)
                    .map_err(|_| CodecError::CollectionTooLong("scalar read path"))?;
            }
            // Dynamic `Index` projections store their child terms in the outer
            // postorder table rather than inline, so we record placeholder slots
            // during the path scan and backfill them in order after reading.
            let mut dynamic_slots = Vec::new();
            for segment_index in 0..segment_count {
                let projection = match reader.u8()? {
                    1 => ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(
                        reader.id("StructuralFieldId")?,
                    )),
                    2 => ScalarReadProjection::Static(CanonicalStructuralPathSegment::FixedIndex(
                        reader.u64()?,
                    )),
                    3 => ScalarReadProjection::Static(CanonicalStructuralPathSegment::Case(
                        reader.id("StructuralCaseId")?,
                    )),
                    4 => {
                        dynamic_slots.push(segment_index);
                        ScalarReadProjection::Referent
                    }
                    5 => ScalarReadProjection::Referent,
                    6 => ScalarReadProjection::Extent,
                    7 => ScalarReadProjection::Alignment,
                    tag => return Err(CodecError::InvalidTag("ScalarReadProjection", tag)),
                };
                path.push(projection);
            }
            if !dynamic_slots.is_empty() {
                let indices = children.take(reader, dynamic_slots.len())?;
                for (slot_index, index_term) in dynamic_slots.into_iter().zip(indices) {
                    path[slot_index] = ScalarReadProjection::Index(Box::new(index_term));
                }
            }
            let term = ScalarTerm::StructuralRead {
                root,
                path,
                scalar_type,
            };
            term.validate_after_operands()
                .map_err(CodecError::MalformedProposition)?;
            term
        }
        45 => {
            let scalar_type = decode_integer_type(reader)?;
            let negative = reader.boolean()?;
            if matches!(
                scalar_type.width(),
                Some(semantic_vocabulary::IntegerWidth::Parameter(_))
            ) || (negative && scalar_type.sign() == semantic_vocabulary::IntegerSign::Unsigned)
            {
                return Err(CodecError::MalformedProposition(
                    PropositionError::InvalidWideIntegerLiteral,
                ));
            }
            let count = crate::wire::bounded_count(reader, 8)?;
            let mut words = Vec::new();
            if count > 0 {
                let raw_bytes = reader.take(count * 8)?;
                words
                    .try_reserve_exact(count)
                    .map_err(|_| CodecError::CollectionTooLong("integer magnitude"))?;
                for chunk in raw_bytes.as_chunks::<8>().0 {
                    words.push(u64::from_le_bytes(*chunk));
                }
            }
            let value = bignum::BigInt::from_canonical_words(negative, words)
                .map_err(CodecError::MalformedStructuralFoundation)?;
            let term = ScalarTerm::WideInteger {
                scalar_type,
                value: Box::new(value),
            };
            term.validate_after_operands()
                .map_err(CodecError::MalformedProposition)?;
            term
        }
        tag => return Err(CodecError::InvalidTag("ScalarTerm", tag)),
    })
}

#[cfg(test)]
mod scalar_read_projection_tests {
    use super::*;
    use semantic_vocabulary::{PlaceId, ScalarType};

    #[test]
    fn entry_field_observations_remain_distinct_on_the_wire() {
        use semantic_vocabulary::{ContentPlaceVersion, IeeeFloatFormat, IntegerSign, IntegerType};
        let root = PlaceId::new(1).unwrap();
        let path = vec![CanonicalStructuralPathSegment::Field(
            semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
        )];
        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        for (current, current_tag, entry_tag) in [
            (ScalarTerm::boolean_field_path(root, path.clone()), 34, 42),
            (
                ScalarTerm::integer_field_path(root, path.clone(), integer),
                35,
                43,
            ),
            (
                ScalarTerm::ieee_float_field_path(root, path.clone(), IeeeFloatFormat::Binary32),
                38,
                44,
            ),
        ] {
            let mut entry = current.clone();
            if let ScalarTerm::BooleanField { version, .. }
            | ScalarTerm::IntegerField { version, .. }
            | ScalarTerm::IeeeFloatField { version, .. } = &mut entry
            {
                *version = ContentPlaceVersion::Entry;
            } else {
                unreachable!("the cases are scalar field observations");
            }
            let mut encoded = Vec::new();
            for (term, tag) in [(&current, current_tag), (&entry, entry_tag)] {
                let mut row = Writer::default();
                write_scalar_row(&mut row, term).unwrap();
                assert_eq!(row.finish()[0], tag);
                let mut writer = Writer::default();
                encode_scalar_term(&mut writer, term).unwrap();
                let bytes = writer.finish();
                let mut reader = Reader::new(&bytes);
                assert_eq!(decode_scalar_term(&mut reader).unwrap(), *term);
                assert_eq!(reader.remaining(), 0);
                encoded.push(bytes);
            }
            assert_ne!(
                encoded[0], encoded[1],
                "an entry read cannot become a current read"
            );
        }
    }

    #[test]
    fn unbounded_integer_literals_roundtrip_with_their_sign_and_all_limbs() {
        use semantic_vocabulary::{IntegerSign, IntegerType};
        let mut encodings = Vec::new();
        for (sign, negative, words) in [
            (IntegerSign::Unsigned, false, vec![1, 0, 1]),
            (IntegerSign::Signed, false, vec![1, 0, 1]),
            (IntegerSign::Signed, true, vec![1, 0, 1]),
            (IntegerSign::Signed, true, vec![1, 0, 2]),
        ] {
            let term = ScalarTerm::WideInteger {
                scalar_type: IntegerType::unbounded(sign),
                value: Box::new(bignum::BigInt::from_canonical_words(negative, words).unwrap()),
            };
            let mut writer = Writer::default();
            encode_scalar_term(&mut writer, &term).unwrap();
            let bytes = writer.finish();
            assert!(!encodings.contains(&bytes));
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_scalar_term(&mut reader).unwrap(), term);
            assert_eq!(reader.remaining(), 0);
            encodings.push(bytes);
        }
        // A zero high limb is another byte spelling of the same number.
        let mut forged = encodings.pop().unwrap();
        let end = forged.len();
        forged[end - 8..].fill(0);
        assert!(decode_scalar_term(&mut Reader::new(&forged)).is_err());
    }

    #[test]
    fn float_representation_bits_roundtrip_with_their_format() {
        use semantic_vocabulary::{IeeeFloatFormat, ValueId};
        for format in [IeeeFloatFormat::Binary32, IeeeFloatFormat::Binary64] {
            let float = ScalarTerm::value(ValueId::FIRST, ScalarType::IeeeFloat(format));
            let term = ScalarTerm::ieee_float_bits(format, float).unwrap();
            let mut row = Writer::default();
            write_scalar_row(&mut row, &term).unwrap();
            assert_eq!(row.finish()[0], 46);
            let mut writer = Writer::default();
            encode_scalar_term(&mut writer, &term).unwrap();
            let bytes = writer.finish();
            let mut reader = Reader::new(&bytes);
            assert_eq!(decode_scalar_term(&mut reader).unwrap(), term);
            assert_eq!(reader.remaining(), 0);
        }
    }

    #[test]
    fn explicit_reference_read_has_an_exact_canonical_wire_roundtrip() {
        let term = ScalarTerm::structural_read(
            PlaceId::new(1).unwrap(),
            vec![ScalarReadProjection::Referent],
            ScalarType::Boolean,
        )
        .unwrap();
        let mut writer = Writer::default();
        encode_scalar_term(&mut writer, &term).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let decoded = decode_scalar_term(&mut reader).unwrap();
        assert_eq!(decoded, term);
        assert_eq!(reader.remaining(), 0);
        let mut repeated = Writer::default();
        encode_scalar_term(&mut repeated, &decoded).unwrap();
        assert_eq!(repeated.finish(), bytes);
    }

    #[test]
    fn alignment_projection_roundtrips_only_as_a_terminal_u64_observation() {
        use semantic_vocabulary::{IntegerSign, IntegerType};
        let root = PlaceId::new(3).unwrap();
        let count = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let path = vec![
            ScalarReadProjection::Referent,
            ScalarReadProjection::Alignment,
        ];
        let term = ScalarTerm::structural_read(root, path.clone(), count).unwrap();
        let mut writer = Writer::default();
        encode_scalar_term(&mut writer, &term).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_scalar_term(&mut reader).unwrap(), term);
        assert_eq!(reader.remaining(), 0);
        assert!(ScalarTerm::structural_read(root, path.clone(), ScalarType::Boolean).is_err());
        let mut continued = path;
        continued.push(ScalarReadProjection::Extent);
        assert!(ScalarTerm::structural_read(root, continued, count).is_err());
    }

    #[test]
    fn static_reference_alias_cannot_be_published_on_the_scalar_read_wire() {
        let term = ScalarTerm::StructuralRead {
            root: PlaceId::new(1).unwrap(),
            path: vec![ScalarReadProjection::Static(
                CanonicalStructuralPathSegment::Referent,
            )],
            scalar_type: ScalarType::Boolean,
        };
        assert!(matches!(
            encode_scalar_term(&mut Writer::default(), &term),
            Err(CodecError::MalformedProposition(
                PropositionError::NonCanonicalScalarReadProjection
            ))
        ));
    }
}
