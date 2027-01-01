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
    decode_fixed_integer_type_bytes, decode_ieee_float_value, decode_integer_type,
    decode_integer_value, decode_scalar_type, encode_ieee_float_value, encode_integer_type,
    encode_integer_value, encode_scalar_type, record_tracked_integer_type,
};
use crate::terms::table::{
    ChildSink, TableChildren, TermEncoding, TermTableScratch, encode_term_table,
    reject_three_node_pair_handles,
};
use crate::wire::{Reader, Writer};

macro_rules! define_binary_integer_scalar_ops {
    (
        $dollar:tt;
        hot: [$(($hot_tag:literal, $hot_var:ident, $hot_ctor:ident)),* $(,)?],
        cold: [$(($cold_tag:literal, $cold_var:ident, $cold_ctor:ident)),* $(,)?],
    ) => {
        #[inline(always)]
        fn construct_binary_integer_op(
            op_tag: u8,
            scalar_type: IntegerType,
            first: ScalarTerm,
            second: ScalarTerm,
        ) -> Result<ScalarTerm, CodecError> {
            let result = match op_tag {
                $($hot_tag => ScalarTerm::$hot_ctor(scalar_type, first, second),)*
                $($cold_tag => ScalarTerm::$cold_ctor(scalar_type, first, second),)*
                _ => unreachable!(),
            };
            result.map_err(CodecError::MalformedProposition)
        }

        #[inline(always)]
        fn try_read_hot_binary_integer_row(
            tag: u8,
            reader: &mut Reader<'_>,
            children: &mut TableChildren<'_, ScalarTerm>,
        ) -> Option<Result<ScalarTerm, CodecError>> {
            match tag {
                $($hot_tag => Some(binary_row(reader, children, ScalarTerm::$hot_ctor)),)*
                _ => None,
            }
        }

        #[inline(always)]
        fn try_read_cold_binary_integer_row(
            tag: u8,
            reader: &mut Reader<'_>,
            children: &mut TableChildren<'_, ScalarTerm>,
        ) -> Option<Result<ScalarTerm, CodecError>> {
            match tag {
                $($cold_tag => Some(binary_row(reader, children, ScalarTerm::$cold_ctor)),)*
                _ => None,
            }
        }

        macro_rules! match_scalar_row_with_binary_ops {
            ($dollar writer:expr, $dollar term:expr, { $dollar ($dollar other_arms:tt)* }) => {
                match $dollar term {
                    $dollar ($dollar other_arms)*
                    $(ScalarTerm::$hot_var { scalar_type, .. } => {
                        typed_row($dollar writer, $hot_tag, *scalar_type)?
                    })*
                    $(ScalarTerm::$cold_var { scalar_type, .. } => {
                        typed_row($dollar writer, $cold_tag, *scalar_type)?
                    })*
                }
            };
        }
    };
}

define_binary_integer_scalar_ops! {
    $;
    hot: [
        (4, WrappingIntegerAdd, wrapping_integer_add),
        (5, SaturatingIntegerAdd, saturating_integer_add),
        (6, WrappingIntegerSubtract, wrapping_integer_subtract),
        (7, SaturatingIntegerSubtract, saturating_integer_subtract),
        (8, WrappingIntegerMultiply, wrapping_integer_multiply),
        (9, SaturatingIntegerMultiply, saturating_integer_multiply),
        (12, IntegerEqual, integer_equal),
        (13, IntegerLessThan, integer_less_than),
        (14, IntegerLessOrEqual, integer_less_or_equal),
        (15, IntegerBitwiseAnd, integer_bitwise_and),
        (16, IntegerBitwiseOr, integer_bitwise_or),
        (17, IntegerBitwiseXor, integer_bitwise_xor),
        (25, ExactIntegerAdd, exact_integer_add),
        (26, ExactIntegerSubtract, exact_integer_subtract),
        (27, ExactIntegerMultiply, exact_integer_multiply),
        (28, ExactIntegerDivide, exact_integer_divide),
        (29, ExactIntegerRemainder, exact_integer_remainder),
    ],
    cold: [
        (30, WrappingIntegerDivide, wrapping_integer_divide),
        (31, WrappingIntegerRemainder, wrapping_integer_remainder),
        (32, SaturatingIntegerDivide, saturating_integer_divide),
        (33, SaturatingIntegerRemainder, saturating_integer_remainder),
    ],
}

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
pub(crate) fn try_decode_value_leaf_bytes(
    reader: &mut Reader<'_>,
    id_bytes: [u8; 8],
    type_bytes: [u8; 4],
    total_skip: usize,
) -> Result<Option<ScalarTerm>, CodecError> {
    if type_bytes[0] == 2
        && let Some(value_id) = semantic_vocabulary::ValueId::new(u64::from_le_bytes(id_bytes))
        && let Some(integer) =
            decode_fixed_integer_type_bytes(type_bytes[1], type_bytes[2], type_bytes[3])
    {
        reader.skip(total_skip);
        if reader.tracks_integer_types() {
            record_tracked_integer_type(reader, integer)?;
        }
        return Ok(Some(ScalarTerm::value(
            value_id,
            semantic_vocabulary::ScalarType::Integer(integer),
        )));
    }
    Ok(None)
}

#[inline(always)]
pub(crate) fn try_decode_integer_leaf_bytes(
    reader: &mut Reader<'_>,
    chunk: &[u8; 20],
    total_skip: usize,
) -> Result<Option<ScalarTerm>, CodecError> {
    if (chunk[3] == 1 || chunk[3] == 2)
        && let Some(integer) = decode_fixed_integer_type_bytes(chunk[0], chunk[1], chunk[2])
    {
        let raw_value = u128::from_le_bytes([
            chunk[4], chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10], chunk[11],
            chunk[12], chunk[13], chunk[14], chunk[15], chunk[16], chunk[17], chunk[18], chunk[19],
        ]);
        let value = if chunk[3] == 1 {
            semantic_vocabulary::IntegerValue::Signed(raw_value as i128)
        } else {
            semantic_vocabulary::IntegerValue::Unsigned(raw_value)
        };
        if let Ok(term) = ScalarTerm::integer(integer, value) {
            reader.skip(total_skip);
            if reader.tracks_integer_types() {
                record_tracked_integer_type(reader, integer)?;
            }
            return Ok(Some(term));
        }
    }
    Ok(None)
}

#[inline(always)]
fn decode_value_leaf(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    if !reader.has_id_widths()
        && let Some(chunk) = reader.peek_chunk::<12>()
        && let Some(term) = try_decode_value_leaf_bytes(
            reader,
            [
                chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
            ],
            [chunk[8], chunk[9], chunk[10], chunk[11]],
            12,
        )?
    {
        return Ok(term);
    }
    Ok(ScalarTerm::value(
        reader.id("ValueId")?,
        decode_scalar_type(reader)?,
    ))
}

#[inline(always)]
fn decode_integer_leaf(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<20>()
        && let Some(term) = try_decode_integer_leaf_bytes(reader, chunk, 20)?
    {
        return Ok(term);
    }
    let scalar_type = decode_integer_type(reader)?;
    let value = decode_integer_value(reader)?;
    ScalarTerm::integer(scalar_type, value).map_err(CodecError::MalformedProposition)
}

#[inline]
pub(super) fn encode_content_place_version(
    writer: &mut Writer,
    version: semantic_vocabulary::ContentPlaceVersion,
) {
    writer.u8(match version {
        semantic_vocabulary::ContentPlaceVersion::Entry => 1,
        semantic_vocabulary::ContentPlaceVersion::Current => 2,
    });
}

#[inline]
pub(super) fn decode_content_place_version(
    reader: &mut Reader<'_>,
) -> Result<semantic_vocabulary::ContentPlaceVersion, CodecError> {
    match reader.u8()? {
        1 => Ok(semantic_vocabulary::ContentPlaceVersion::Entry),
        2 => Ok(semantic_vocabulary::ContentPlaceVersion::Current),
        tag => Err(CodecError::InvalidTag("ContentPlaceVersion", tag)),
    }
}

#[inline]
fn encode_boolean_width(writer: &mut Writer, width: semantic_vocabulary::BooleanWidth) {
    writer.u16(width.bits());
}

#[inline]
fn decode_boolean_width(
    reader: &mut Reader<'_>,
) -> Result<semantic_vocabulary::BooleanWidth, CodecError> {
    let bits = reader.u16()?;
    semantic_vocabulary::BooleanWidth::new(u64::from(bits)).ok_or(
        CodecError::MalformedStructuralFoundation("invalid boolean width"),
    )
}

#[inline]
fn decode_scalar_leaf_with_tag(tag: u8, reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
    match tag {
        1 => decode_value_leaf(reader),
        2 => Ok(ScalarTerm::boolean(reader.boolean()?)),
        3 => decode_integer_leaf(reader),
        34 => {
            let version = decode_content_place_version(reader)?;
            let (root, path) = decode_canonical_structural_field(reader)?;
            let width = decode_boolean_width(reader)?;
            Ok(ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            })
        }
        35 => {
            let version = decode_content_place_version(reader)?;
            let (root, path) = decode_canonical_structural_field(reader)?;
            Ok(ScalarTerm::IntegerField {
                version,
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
    if !reader.has_id_widths()
        && let Some(prefix) = reader.peek_chunk::<5>()
        && prefix[..4] == [1, 0, 0, 0]
    {
        match prefix[4] {
            1 => {
                if let Some(chunk) = reader.peek_chunk::<17>()
                    && let Some(term) = try_decode_value_leaf_bytes(
                        reader,
                        [
                            chunk[5], chunk[6], chunk[7], chunk[8], chunk[9], chunk[10], chunk[11],
                            chunk[12],
                        ],
                        [chunk[13], chunk[14], chunk[15], chunk[16]],
                        17,
                    )?
                {
                    return Ok(term);
                }
            }
            3 => {
                if let Some(chunk) = reader.peek_chunk::<25>()
                    && let Some(term) = try_decode_integer_leaf_bytes(
                        reader,
                        chunk[5..25].try_into().expect("20-byte slice"),
                        25,
                    )?
                {
                    return Ok(term);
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
        && matches!(first_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41)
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
        && matches!(first_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41)
    {
        reader.skip(1);
        let first = decode_scalar_leaf_with_tag(first_tag, reader)?;
        if let Some(&[second_tag]) = reader.peek_chunk::<1>()
            && matches!(second_tag, 1 | 2 | 3 | 34 | 35 | 36 | 41)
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
                    return Err(reject_three_node_pair_handles(
                        reader,
                        ScalarTermTable::LABEL,
                    ));
                }
                let scalar_type = decode_integer_type(reader)?;
                if reader.peek_chunk::<8>() == Some(&[0, 0, 0, 0, 1, 0, 0, 0]) {
                    reader.skip(8);
                    return construct_binary_integer_op(op_tag, scalar_type, first, second);
                }
                return Err(reject_three_node_pair_handles(
                    reader,
                    ScalarTermTable::LABEL,
                ));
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
    match_scalar_row_with_binary_ops!(writer, term, {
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
            // Tag 47 is reserved for `Writer::checking_identity()` keys and
            // never appears on the published wire (`read_scalar_row` rejects it).
            writer.u8(47);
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
            version,
            root,
            path,
            scalar_type,
        } => {
            writer.u8(40);
            encode_content_place_version(writer, *version);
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
            writer.u8(38);
            encode_content_place_version(writer, *version);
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
            encode_ieee_float_value(writer, *value);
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
            width,
        } => {
            writer.u8(34);
            encode_content_place_version(writer, *version);
            encode_canonical_structural_field(writer, *root, path, "Boolean field path")?;
            encode_boolean_width(writer, *width);
        }
        ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type,
        } => {
            writer.u8(35);
            encode_content_place_version(writer, *version);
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
        ScalarTerm::IntegerBitwiseNot { scalar_type, .. } => typed_row(writer, 20, *scalar_type)?,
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
    });
    Ok(())
}

fn typed_row(writer: &mut Writer, tag: u8, scalar_type: IntegerType) -> Result<(), CodecError> {
    writer.u8(tag);
    encode_integer_type(writer, scalar_type)
}

fn typed_pair_row(
    writer: &mut Writer,
    tag: u8,
    first: IntegerType,
    second: IntegerType,
) -> Result<(), CodecError> {
    writer.u8(tag);
    encode_integer_type(writer, first)?;
    encode_integer_type(writer, second)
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
    let (left, right) = children.take_two(reader)?;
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
    let (value, count) = children.take_two(reader)?;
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
    let operand = children.take_one(reader)?;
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
    if let Some(result) = try_read_hot_binary_integer_row(tag, reader, children) {
        return result;
    }
    match tag {
        1 | 2 | 3 | 34 | 35 | 36 => decode_scalar_leaf_with_tag(tag, reader),
        10 => ScalarTerm::boolean_not(children.take_one(reader)?)
            .map_err(CodecError::MalformedProposition),
        11 => {
            let (left, right) = children.take_two(reader)?;
            ScalarTerm::boolean_equal(left, right).map_err(CodecError::MalformedProposition)
        }
        _ => read_scalar_row_cold(tag, reader, children),
    }
}

#[cold]
#[inline(never)]
fn read_scalar_row_cold(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ScalarTerm>,
) -> Result<ScalarTerm, CodecError> {
    if let Some(result) = try_read_cold_binary_integer_row(tag, reader, children) {
        return result;
    }
    Ok(match tag {
        41 => ScalarTerm::Application {
            application: reader.id("ScalarApplicationId")?,
            scalar_type: decode_scalar_type(reader)?,
        },
        18 => typed_pair_binary_row(reader, children, ScalarTerm::wrapping_integer_shift_left)?,
        19 => typed_pair_binary_row(reader, children, ScalarTerm::wrapping_integer_shift_right)?,
        20 => {
            let scalar_type = decode_integer_type(reader)?;
            let operand = children.take_one(reader)?;
            ScalarTerm::integer_bitwise_not(scalar_type, operand)
                .map_err(CodecError::MalformedProposition)?
        }
        46 => {
            let format = decode_ieee_float_format(reader)?;
            let operand = children.take_one(reader)?;
            ScalarTerm::ieee_float_bits(format, operand)
                .map_err(CodecError::MalformedProposition)?
        }
        21 => typed_pair_unary_row(reader, children, ScalarTerm::integer_widen)?,
        22 => typed_pair_unary_row(reader, children, ScalarTerm::integer_exact_cast)?,
        23 => typed_pair_binary_row(reader, children, ScalarTerm::exact_integer_shift_right)?,
        24 => typed_pair_binary_row(reader, children, ScalarTerm::exact_integer_shift_left)?,
        37 => ScalarTerm::IeeeFloatLiteral(decode_ieee_float_value(reader)?),
        38 => {
            let version = decode_content_place_version(reader)?;
            let (root, path) = decode_canonical_structural_field(reader)?;
            let term = ScalarTerm::IeeeFloatField {
                version,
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
            let version = decode_content_place_version(reader)?;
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
                version,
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

    fn round_trip(term: &ScalarTerm) -> Vec<u8> {
        let mut writer = Writer::default();
        encode_scalar_term(&mut writer, term).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        assert_eq!(decode_scalar_term(&mut reader).unwrap(), *term);
        assert_eq!(reader.remaining(), 0);
        bytes
    }

    fn row_tag(term: &ScalarTerm) -> u8 {
        let mut row = Writer::default();
        write_scalar_row(&mut row, term).unwrap();
        row.finish()[0]
    }

    #[test]
    fn entry_field_observations_remain_distinct_on_the_wire() {
        use semantic_vocabulary::{
            BooleanWidth, ContentPlaceVersion, IeeeFloatFormat, IntegerSign, IntegerType,
        };
        let root = PlaceId::new(1).unwrap();
        let path = vec![CanonicalStructuralPathSegment::Field(
            semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
        )];
        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        for (current, tag) in [
            (
                ScalarTerm::BooleanField {
                    version: ContentPlaceVersion::Current,
                    root,
                    path: path.clone(),
                    width: BooleanWidth::BYTE,
                },
                34,
            ),
            (
                ScalarTerm::BooleanField {
                    version: ContentPlaceVersion::Current,
                    root,
                    path: path.clone(),
                    width: BooleanWidth::new(16).unwrap(),
                },
                34,
            ),
            (
                ScalarTerm::integer_field_path(root, path.clone(), integer),
                35,
            ),
            (
                ScalarTerm::ieee_float_field_path(root, path.clone(), IeeeFloatFormat::Binary32),
                38,
            ),
            (
                ScalarTerm::structural_read(
                    root,
                    path.iter()
                        .copied()
                        .map(ScalarReadProjection::from)
                        .collect(),
                    ScalarType::Integer(integer),
                )
                .unwrap(),
                40,
            ),
        ] {
            let mut entry = current.clone();
            if let ScalarTerm::StructuralRead { version, .. }
            | ScalarTerm::BooleanField { version, .. }
            | ScalarTerm::IntegerField { version, .. }
            | ScalarTerm::IeeeFloatField { version, .. } = &mut entry
            {
                *version = ContentPlaceVersion::Entry;
            } else {
                unreachable!("the cases are scalar field observations");
            }
            for (term, expected_version_byte) in [(&current, 2u8), (&entry, 1u8)] {
                let mut row = Writer::default();
                write_scalar_row(&mut row, term).unwrap();
                let row_bytes = row.finish();
                assert_eq!(row_bytes[0], tag);
                assert_eq!(row_bytes[1], expected_version_byte);
            }
            assert_ne!(
                round_trip(&current),
                round_trip(&entry),
                "an entry read cannot become a current read"
            );
        }
        for retired_tag in [42u8, 43, 44, 47] {
            let bytes = [1u8, 0, 0, 0, retired_tag];
            assert_eq!(
                decode_scalar_term(&mut Reader::new(&bytes)),
                Err(CodecError::InvalidTag("ScalarTerm", retired_tag))
            );
        }
        for invalid_version in [0u8, 3] {
            let bytes = [1u8, 0, 0, 0, 34, invalid_version];
            assert_eq!(
                decode_scalar_term(&mut Reader::new(&bytes)),
                Err(CodecError::InvalidTag(
                    "ContentPlaceVersion",
                    invalid_version
                ))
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
            let bytes = round_trip(&term);
            assert!(!encodings.contains(&bytes));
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
            assert_eq!(row_tag(&term), 46);
            round_trip(&term);
        }
    }

    #[test]
    fn explicit_reference_read_has_an_exact_canonical_wire_roundtrip() {
        let term = ScalarTerm::structural_read(
            PlaceId::new(1).unwrap(),
            vec![ScalarReadProjection::Referent],
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
        .unwrap();
        let bytes = round_trip(&term);
        let decoded = decode_scalar_term(&mut Reader::new(&bytes)).unwrap();
        assert_eq!(round_trip(&decoded), bytes);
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
        round_trip(&term);
        assert!(
            ScalarTerm::structural_read(
                root,
                path.clone(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            )
            .is_err()
        );
        let mut continued = path;
        continued.push(ScalarReadProjection::Extent);
        assert!(ScalarTerm::structural_read(root, continued, count).is_err());
    }

    #[test]
    fn static_reference_alias_cannot_be_published_on_the_scalar_read_wire() {
        let term = ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![ScalarReadProjection::Static(
                CanonicalStructuralPathSegment::Referent,
            )],
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        };
        assert!(matches!(
            encode_scalar_term(&mut Writer::default(), &term),
            Err(CodecError::MalformedProposition(
                PropositionError::NonCanonicalScalarReadProjection
            ))
        ));
    }
}
