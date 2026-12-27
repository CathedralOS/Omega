// Postorder term-table codec for unbounded `IntegerMathTerm` expressions.

use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm};

use crate::CodecError;
use crate::terms::scalar::{decode_scalar_term, decode_scalar_term_in, encode_scalar_term};
use crate::terms::scalar_types::{decode_integer_type, encode_integer_type};
use crate::terms::table::{
    ChildSink, TableChildren, TermEncoding, TermTableScratch,
    decode_term_table_with_count_and_scratch, encode_term_table,
};
use crate::wire::{Reader, Writer};

/// Encodes one integer math term as a postorder table; an embedded scalar
/// term is its own scalar table inside the embedding row.
pub fn encode_integer_math_term(
    writer: &mut Writer,
    term: &IntegerMathTerm,
) -> Result<(), CodecError> {
    encode_term_table::<IntegerMathTable>(writer, term)
}

pub fn decode_integer_math_term(reader: &mut Reader<'_>) -> Result<IntegerMathTerm, CodecError> {
    crate::terms::with_term_decode_scratch(|scratch| {
        decode_integer_math_term_in(reader, &mut scratch.integer, &mut scratch.scalar)
    })
}

#[inline]
fn decode_integer_math_leaf(
    tag: u8,
    reader: &mut Reader<'_>,
    scalar_scratch: &mut TermTableScratch<semantic_vocabulary::ScalarTerm>,
) -> Result<IntegerMathTerm, CodecError> {
    Ok(match tag {
        1 => {
            if let Some(chunk) = reader.peek_chunk::<17>()
                && chunk[0] <= 1
            {
                let negative = chunk[0] == 1;
                let magnitude = u128::from_le_bytes([
                    chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7], chunk[8],
                    chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15],
                    chunk[16],
                ]);
                let literal = IntegerMathLiteral::new(negative, magnitude)
                    .map_err(CodecError::MalformedProposition)?;
                reader.skip(17);
                IntegerMathTerm::IntegerLiteral(literal)
            } else {
                IntegerMathTerm::IntegerLiteral(
                    IntegerMathLiteral::new(
                        match reader.u8()? {
                            0 => false,
                            1 => true,
                            bool_tag => return Err(CodecError::InvalidTag("Boolean", bool_tag)),
                        },
                        u128::from_le_bytes(reader.array()?),
                    )
                    .map_err(CodecError::MalformedProposition)?,
                )
            }
        }
        2 => IntegerMathTerm::MathValue {
            source_type: decode_integer_type(reader)?,
            value: reader.id("ValueId")?,
        },
        7 => IntegerMathTerm::Embed(Box::new(decode_scalar_term_in(reader, scalar_scratch)?)),
        3..=6 | 8 | 9 => return Err(CodecError::NonCanonicalTermTable(IntegerMathTable::LABEL)),
        unknown_tag => return Err(CodecError::InvalidTag("IntegerMathTerm", unknown_tag)),
    })
}

#[inline]
pub fn decode_integer_math_term_in(
    reader: &mut Reader<'_>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    scalar_scratch: &mut TermTableScratch<semantic_vocabulary::ScalarTerm>,
) -> Result<IntegerMathTerm, CodecError> {
    if let Some(prefix) = reader.peek_chunk::<5>()
        && prefix[0] == 1
        && prefix[1] == 0
        && prefix[2] == 0
        && prefix[3] == 0
    {
        match prefix[4] {
            2 => {
                if let Some(chunk) = reader.peek_chunk::<16>()
                    && (chunk[5] == 1 || chunk[5] == 2)
                {
                    let bits = u16::from_le_bytes([chunk[6], chunk[7]]);
                    let raw_id = u64::from_le_bytes([
                        chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14],
                        chunk[15],
                    ]);
                    if (1..=128).contains(&bits)
                        && let Some(value) = semantic_vocabulary::ValueId::new(raw_id)
                    {
                        let sign = if chunk[5] == 1 {
                            semantic_vocabulary::IntegerSign::Signed
                        } else {
                            semantic_vocabulary::IntegerSign::Unsigned
                        };
                        if let Ok(source_type) = semantic_vocabulary::IntegerType::new(sign, bits) {
                            reader.skip(16);
                            if reader.tracks_integer_types() {
                                crate::terms::scalar_types::record_tracked_integer_type(
                                    reader,
                                    source_type,
                                )?;
                            }
                            return Ok(IntegerMathTerm::MathValue { source_type, value });
                        }
                    }
                }
            }
            1 => {
                if let Some(chunk) = reader.peek_chunk::<22>()
                    && chunk[5] <= 1
                {
                    let negative = chunk[5] == 1;
                    let magnitude = u128::from_le_bytes([
                        chunk[6], chunk[7], chunk[8], chunk[9], chunk[10], chunk[11], chunk[12],
                        chunk[13], chunk[14], chunk[15], chunk[16], chunk[17], chunk[18],
                        chunk[19], chunk[20], chunk[21],
                    ]);
                    if let Ok(literal) = IntegerMathLiteral::new(negative, magnitude) {
                        reader.skip(22);
                        return Ok(IntegerMathTerm::IntegerLiteral(literal));
                    }
                }
            }
            7 => {
                if let Some(chunk) = reader.peek_chunk::<22>()
                    && chunk[5] == 1
                    && chunk[6] == 0
                    && chunk[7] == 0
                    && chunk[8] == 0
                    && chunk[9] == 1
                    && chunk[18] == 2
                    && (chunk[19] == 1 || chunk[19] == 2)
                {
                    let raw_id = u64::from_le_bytes([
                        chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15],
                        chunk[16], chunk[17],
                    ]);
                    let bits = u16::from_le_bytes([chunk[20], chunk[21]]);
                    if (1..=128).contains(&bits)
                        && let Some(value_id) = semantic_vocabulary::ValueId::new(raw_id)
                    {
                        let sign = if chunk[19] == 1 {
                            semantic_vocabulary::IntegerSign::Signed
                        } else {
                            semantic_vocabulary::IntegerSign::Unsigned
                        };
                        if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                            reader.skip(22);
                            if reader.tracks_integer_types() {
                                crate::terms::scalar_types::record_tracked_integer_type(
                                    reader, integer,
                                )?;
                            }
                            return Ok(IntegerMathTerm::Embed(Box::new(
                                semantic_vocabulary::ScalarTerm::value(
                                    value_id,
                                    semantic_vocabulary::ScalarType::Integer(integer),
                                ),
                            )));
                        }
                    }
                } else if let Some(chunk) = reader.peek_chunk::<30>()
                    && chunk[5] == 1
                    && chunk[6] == 0
                    && chunk[7] == 0
                    && chunk[8] == 0
                    && chunk[9] == 3
                    && (chunk[10] == 1 || chunk[10] == 2)
                    && (chunk[13] == 1 || chunk[13] == 2)
                {
                    let bits = u16::from_le_bytes([chunk[11], chunk[12]]);
                    if (1..=128).contains(&bits) {
                        let sign = if chunk[10] == 1 {
                            semantic_vocabulary::IntegerSign::Signed
                        } else {
                            semantic_vocabulary::IntegerSign::Unsigned
                        };
                        if let Ok(integer) = semantic_vocabulary::IntegerType::new(sign, bits) {
                            let raw_value = u128::from_le_bytes([
                                chunk[14], chunk[15], chunk[16], chunk[17], chunk[18], chunk[19],
                                chunk[20], chunk[21], chunk[22], chunk[23], chunk[24], chunk[25],
                                chunk[26], chunk[27], chunk[28], chunk[29],
                            ]);
                            let value = if chunk[13] == 1 {
                                semantic_vocabulary::IntegerValue::Signed(raw_value as i128)
                            } else {
                                semantic_vocabulary::IntegerValue::Unsigned(raw_value)
                            };
                            if let Ok(scalar) =
                                semantic_vocabulary::ScalarTerm::integer(integer, value)
                            {
                                reader.skip(30);
                                if reader.tracks_integer_types() {
                                    crate::terms::scalar_types::record_tracked_integer_type(
                                        reader, integer,
                                    )?;
                                }
                                return Ok(IntegerMathTerm::Embed(Box::new(scalar)));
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
        return decode_integer_math_leaf(tag, reader, scalar_scratch);
    }
    decode_integer_math_term_multi_in(reader, count, integer_scratch, scalar_scratch)
}

#[inline(never)]
fn decode_integer_math_term_multi_in(
    reader: &mut Reader<'_>,
    count: usize,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
    scalar_scratch: &mut TermTableScratch<semantic_vocabulary::ScalarTerm>,
) -> Result<IntegerMathTerm, CodecError> {
    if count == 3
        && let Some(&[first_tag]) = reader.peek_chunk::<1>()
        && matches!(first_tag, 1 | 2 | 7)
    {
        reader.skip(1);
        let left = decode_integer_math_leaf(first_tag, reader, scalar_scratch)?;
        let second_tag = reader.u8()?;
        let right = decode_integer_math_leaf(second_tag, reader, scalar_scratch)?;
        let op_tag = reader.u8()?;
        match op_tag {
            3..=6 | 8 | 9 => {
                if reader.peek_chunk::<8>() == Some(&[0, 0, 0, 0, 1, 0, 0, 0]) {
                    reader.skip(8);
                } else {
                    let first_handle = reader.u32()?;
                    if first_handle != 0 {
                        return Err(if first_handle >= 2 {
                            CodecError::TermTableForwardReference(IntegerMathTable::LABEL)
                        } else {
                            CodecError::NonCanonicalTermTable(IntegerMathTable::LABEL)
                        });
                    }
                    let second_handle = reader.u32()?;
                    if second_handle >= 2 {
                        return Err(CodecError::TermTableForwardReference(
                            IntegerMathTable::LABEL,
                        ));
                    }
                    return Err(CodecError::NonCanonicalTermTable(IntegerMathTable::LABEL));
                }
                let left = Box::new(left);
                let right = Box::new(right);
                return Ok(match op_tag {
                    3 => IntegerMathTerm::Add(left, right),
                    4 => IntegerMathTerm::Subtract(left, right),
                    5 => IntegerMathTerm::Multiply(left, right),
                    6 => IntegerMathTerm::ShiftLeft {
                        value: left,
                        count: right,
                    },
                    8 => IntegerMathTerm::Quotient(left, right),
                    9 => IntegerMathTerm::Remainder(left, right),
                    _ => unreachable!(),
                });
            }
            1 | 2 | 7 => {
                let _ = decode_integer_math_leaf(op_tag, reader, scalar_scratch)?;
                return Err(CodecError::NonCanonicalTermTable(IntegerMathTable::LABEL));
            }
            unknown_tag => return Err(CodecError::InvalidTag("IntegerMathTerm", unknown_tag)),
        }
    }
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(IntegerMathTable::LABEL));
    }
    decode_term_table_with_count_and_scratch(
        reader,
        count,
        IntegerMathTable::LABEL,
        integer_scratch,
        |reader, children| read_integer_row_with_scratch(reader, children, scalar_scratch),
    )
}

struct IntegerMathTable;

impl TermEncoding for IntegerMathTable {
    type Term = IntegerMathTerm;
    const LABEL: &'static str = "integer math term";

    #[inline]
    fn is_leaf(term: &Self::Term) -> bool {
        matches!(
            term,
            IntegerMathTerm::Embed(_)
                | IntegerMathTerm::IntegerLiteral(_)
                | IntegerMathTerm::MathValue { .. }
        )
    }

    #[inline(always)]
    fn try_encode_small(term: &Self::Term, writer: &mut Writer) -> Result<bool, CodecError> {
        let (op_tag, left, right) = match term {
            IntegerMathTerm::Add(left, right) => (3u8, left.as_ref(), right.as_ref()),
            IntegerMathTerm::Subtract(left, right) => (4, left.as_ref(), right.as_ref()),
            IntegerMathTerm::Multiply(left, right) => (5, left.as_ref(), right.as_ref()),
            IntegerMathTerm::ShiftLeft { value, count } => (6, value.as_ref(), count.as_ref()),
            IntegerMathTerm::Quotient(left, right) => (8, left.as_ref(), right.as_ref()),
            IntegerMathTerm::Remainder(left, right) => (9, left.as_ref(), right.as_ref()),
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::MathValue { .. } => return Ok(false),
        };
        if Self::is_leaf(left) && Self::is_leaf(right) {
            writer.u32(3);
            Self::write_row(left, writer)?;
            Self::write_row(right, writer)?;
            writer.bytes(&[op_tag, 0, 0, 0, 0, 1, 0, 0, 0]);
            return Ok(true);
        }
        Ok(false)
    }

    fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>) {
        match term {
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right)
            | IntegerMathTerm::ShiftLeft {
                value: left,
                count: right,
            } => children.extend([left.as_ref(), right.as_ref()]),
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::MathValue { .. } => {}
        }
    }

    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
        match term {
            IntegerMathTerm::Embed(term) => {
                writer.u8(7);
                encode_scalar_term(writer, term)?;
            }
            IntegerMathTerm::IntegerLiteral(literal) => {
                writer.u8(1);
                writer.boolean(literal.negative());
                writer.bytes(&literal.magnitude().to_le_bytes());
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                writer.u8(2);
                encode_integer_type(writer, *source_type)?;
                writer.id(*value);
            }
            IntegerMathTerm::Add(_, _) => writer.u8(3),
            IntegerMathTerm::Subtract(_, _) => writer.u8(4),
            IntegerMathTerm::Multiply(_, _) => writer.u8(5),
            IntegerMathTerm::ShiftLeft { .. } => writer.u8(6),
            IntegerMathTerm::Quotient(_, _) => writer.u8(8),
            IntegerMathTerm::Remainder(_, _) => writer.u8(9),
        }
        Ok(())
    }

    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError> {
        read_integer_row_inner(reader, children, decode_scalar_term)
    }
}

#[inline(always)]
fn read_integer_row_with_scratch(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, IntegerMathTerm>,
    scalar_scratch: &mut TermTableScratch<semantic_vocabulary::ScalarTerm>,
) -> Result<IntegerMathTerm, CodecError> {
    read_integer_row_inner(reader, children, |reader| {
        decode_scalar_term_in(reader, scalar_scratch)
    })
}

#[inline(always)]
fn read_integer_row_inner(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, IntegerMathTerm>,
    decode_scalar: impl FnOnce(&mut Reader<'_>) -> Result<semantic_vocabulary::ScalarTerm, CodecError>,
) -> Result<IntegerMathTerm, CodecError> {
    let mut pair = |reader: &mut Reader<'_>| {
        let (left, right) = children.take_two(reader)?;
        Ok::<_, CodecError>((Box::new(left), Box::new(right)))
    };
    Ok(match reader.u8()? {
        7 => IntegerMathTerm::Embed(Box::new(decode_scalar(reader)?)),
        1 => IntegerMathTerm::IntegerLiteral(
            IntegerMathLiteral::new(
                match reader.u8()? {
                    0 => false,
                    1 => true,
                    tag => return Err(CodecError::InvalidTag("Boolean", tag)),
                },
                u128::from_le_bytes(reader.array()?),
            )
            .map_err(CodecError::MalformedProposition)?,
        ),
        2 => IntegerMathTerm::MathValue {
            source_type: decode_integer_type(reader)?,
            value: reader.id("ValueId")?,
        },
        3 => {
            let (left, right) = pair(reader)?;
            IntegerMathTerm::Add(left, right)
        }
        4 => {
            let (left, right) = pair(reader)?;
            IntegerMathTerm::Subtract(left, right)
        }
        5 => {
            let (left, right) = pair(reader)?;
            IntegerMathTerm::Multiply(left, right)
        }
        6 => {
            let (value, count) = pair(reader)?;
            IntegerMathTerm::ShiftLeft { value, count }
        }
        8 => {
            let (left, right) = pair(reader)?;
            IntegerMathTerm::Quotient(left, right)
        }
        9 => {
            let (left, right) = pair(reader)?;
            IntegerMathTerm::Remainder(left, right)
        }
        tag => return Err(CodecError::InvalidTag("IntegerMathTerm", tag)),
    })
}
