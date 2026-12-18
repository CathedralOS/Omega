// Encodes and decodes `ContentProjectionExpression` and postorder
// `ContentProjectionScalar` term tables.
use crate::{
    CodecError,
    terms::table::{ChildSink, TableChildren, TermEncoding, decode_term_table, encode_term_table},
    wire::{Reader, Writer, decode_counted},
};
use semantic_vocabulary::{ContentProjectionExpression, ContentProjectionScalar};

pub fn encode_content_projection_expression(
    writer: &mut Writer,
    capacity: &ContentProjectionExpression,
) -> Result<(), CodecError> {
    match capacity {
        ContentProjectionExpression::IntervalSet(members) => {
            writer.u8(1);
            writer.len("program-local interval members", members.len())?;
            for (start, end) in members {
                encode_capacity_scalar(writer, start)?;
                encode_capacity_scalar(writer, end)?;
            }
        }
        ContentProjectionExpression::CountedQuantity(magnitude) => {
            writer.u8(2);
            encode_capacity_scalar(writer, magnitude)?;
        }
    }
    Ok(())
}

// Encodes `ContentProjectionScalar` as a flat postorder term table so deeply
// nested capacity expressions do not recurse on the Rust call stack.
fn encode_capacity_scalar(
    writer: &mut Writer,
    scalar: &ContentProjectionScalar,
) -> Result<(), CodecError> {
    encode_term_table::<CapacityTable>(writer, scalar)
}

pub fn decode_capacity_scalar(
    reader: &mut Reader<'_>,
) -> Result<ContentProjectionScalar, CodecError> {
    decode_term_table::<CapacityTable>(reader)
}

struct CapacityTable;

impl TermEncoding for CapacityTable {
    type Term = ContentProjectionScalar;
    const LABEL: &'static str = "capacity scalar";

    fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>) {
        match term {
            ContentProjectionScalar::Successor(inner) => children.push(inner),
            ContentProjectionScalar::Add(left, right)
            | ContentProjectionScalar::Subtract(left, right)
            | ContentProjectionScalar::Multiply(left, right) => {
                children.extend([left.as_ref(), right.as_ref()])
            }
            ContentProjectionScalar::SubjectField(_)
            | ContentProjectionScalar::RuntimeScalarEmbedding(_)
            | ContentProjectionScalar::Natural(_) => {}
        }
    }

    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
        match term {
            ContentProjectionScalar::SubjectField(path) => {
                writer.u8(1);
                writer.strings("program-local capacity field path", path)?;
            }
            ContentProjectionScalar::RuntimeScalarEmbedding(path) => {
                writer.u8(2);
                writer.strings("program-local capacity field path", path)?;
            }
            ContentProjectionScalar::Natural(value) => {
                writer.u8(3);
                writer.string("program-local natural", value)?;
            }
            ContentProjectionScalar::Successor(_) => writer.u8(4),
            ContentProjectionScalar::Add(_, _) => writer.u8(5),
            ContentProjectionScalar::Subtract(_, _) => writer.u8(6),
            ContentProjectionScalar::Multiply(_, _) => writer.u8(7),
        }
        Ok(())
    }

    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError> {
        let tag = reader.u8()?;
        Ok(match tag {
            1 => ContentProjectionScalar::SubjectField(
                reader.strings("program-local capacity field path")?,
            ),
            2 => ContentProjectionScalar::RuntimeScalarEmbedding(
                reader.strings("program-local capacity field path")?,
            ),
            3 => ContentProjectionScalar::Natural(reader.string("program-local natural")?),
            4 => ContentProjectionScalar::Successor(Box::new(children.take_one(reader)?)),
            5 => {
                let (left, right) = children.take_two(reader)?;
                ContentProjectionScalar::Add(Box::new(left), Box::new(right))
            }
            6 => {
                let (left, right) = children.take_two(reader)?;
                ContentProjectionScalar::Subtract(Box::new(left), Box::new(right))
            }
            7 => {
                let (left, right) = children.take_two(reader)?;
                ContentProjectionScalar::Multiply(Box::new(left), Box::new(right))
            }
            tag => return Err(CodecError::InvalidTag("ContentProjectionScalar", tag)),
        })
    }
}

pub fn decode_content_projection_expression(
    reader: &mut Reader<'_>,
) -> Result<ContentProjectionExpression, CodecError> {
    match reader.u8()? {
        1 => Ok(ContentProjectionExpression::IntervalSet(decode_counted(
            reader,
            |reader| {
                Ok((
                    decode_capacity_scalar(reader)?,
                    decode_capacity_scalar(reader)?,
                ))
            },
        )?)),
        2 => Ok(ContentProjectionExpression::CountedQuantity(
            decode_capacity_scalar(reader)?,
        )),
        tag => Err(CodecError::InvalidTag("ContentProjectionExpression", tag)),
    }
}
