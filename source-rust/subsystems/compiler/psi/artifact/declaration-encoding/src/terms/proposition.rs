// Postorder term-table codec for `Proposition` values and `ClauseIdentity`
// equations, enforcing the publication-vs-checking boundary on non-portable
// identity operands.

use semantic_vocabulary::{ContentConservation, Proposition, PropositionId, StructuralCaseSubject};

use crate::CodecError;
use crate::structural_fields::{
    decode_canonical_structural_field, decode_ieee_float_comparison_kind, decode_ieee_float_field,
    decode_ieee_float_format, encode_canonical_structural_field, encode_ieee_float_comparison_kind,
    encode_ieee_float_field, encode_ieee_float_format,
};
use crate::terms::content::{
    decode_content_algebra, decode_content_term, encode_content_algebra, encode_content_term,
};
use crate::terms::integer::{decode_integer_math_term_in, encode_integer_math_term};
use crate::terms::scalar::{decode_scalar_term, decode_scalar_term_in, encode_scalar_term};
use crate::terms::scalar_types::{decode_integer_type, encode_integer_type};
use crate::terms::table::{
    ChildSink, TableChildren, TermEncoding, TermTableScratch, decode_term_table_in,
    encode_term_table,
};
use crate::wire::{Reader, Writer, bounded_count};

use crate::fields::{CpuFeatureField, Field, List, u32_newtypes, wire_enum, wire_record};
use crate::terms::float_meaning as float_meaning_wire;
use semantic_vocabulary::{
    FloatIntegerConversion, FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot,
    IeeeFloatFormat, IntegerMathTerm, ScalarTerm,
};

struct MeaningSource;
impl Field<ScalarTerm> for MeaningSource {
    fn write(writer: &mut Writer, source: &ScalarTerm) -> Result<(), CodecError> {
        encode_scalar_term(writer, source)
    }
    fn read(reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
        decode_scalar_term(reader)
    }
}
u32_newtypes! { MeaningSlot: FloatMeaningSlot; }
wire_record! {
    IntegerConversion: FloatIntegerConversion {
        source: MeaningSource, result: MeaningSource,
        projection: float_meaning_wire::ProjectionContract,
        operation: float_meaning_wire::ApplicationContract,
    }
}
wire_enum! {
    MeaningValue: FloatMeaningClauseValue, "FloatMeaningClauseValue" {
        0 => Projection { source: MeaningSource, contract: float_meaning_wire::ProjectionContract },
        1 => Application { contract: float_meaning_wire::ApplicationContract, format: float_meaning_wire::Format, operands: List<MeaningOperand> },
    }
    MeaningOperand: FloatMeaningClauseOperand, "FloatMeaningClauseOperand" {
        0 => Format(format: float_meaning_wire::Format),
        1 => Meaning(slot: MeaningSlot),
        2 => Integer(source: MeaningSource),
    }
}

/// Encodes one proposition as a postorder table (`crate::terms::table`);
/// its scalar, integer math and content operands are their own encodings
/// inside the row.
pub fn encode_proposition(
    writer: &mut Writer,
    proposition: &Proposition,
) -> Result<(), CodecError> {
    encode_term_table::<PropositionTable>(writer, proposition)
}

/// Canonical ordering retains symbolic widths during checking.
pub fn canonical_proposition_order_key(proposition: &Proposition) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::checking_identity();
    encode_proposition(&mut writer, proposition)?;
    Ok(writer.finish())
}

pub fn decode_proposition(reader: &mut Reader<'_>) -> Result<Proposition, CodecError> {
    crate::terms::with_term_decode_scratch(|scratch| {
        decode_proposition_with_scratch(
            reader,
            &mut scratch.proposition,
            &mut scratch.scalar,
            &mut scratch.integer,
        )
    })
}

pub fn decode_proposition_in(
    reader: &mut Reader<'_>,
    scratch: &mut TermTableScratch<Proposition>,
) -> Result<Proposition, CodecError> {
    decode_term_table_in::<PropositionTable>(reader, scratch)
}

#[inline]
fn is_fast_proposition_leaf_tag(tag: u8) -> bool {
    matches!(tag, 1..=6 | 14..=16)
}

#[inline]
fn decode_proposition_leaf_with_tag(
    tag: u8,
    reader: &mut Reader<'_>,
    scratch: &mut impl PropositionOperandScratch,
) -> Result<Proposition, CodecError> {
    Ok(match tag {
        1 => Proposition::Truth,
        2 => Proposition::Falsehood,
        3 => Proposition::Atom(reader.id::<PropositionId>("PropositionId")?),
        4 => Proposition::Equal(scratch.read_scalar(reader)?, scratch.read_scalar(reader)?),
        5 => Proposition::LessThan(scratch.read_scalar(reader)?, scratch.read_scalar(reader)?),
        6 => Proposition::LessOrEqual(scratch.read_scalar(reader)?, scratch.read_scalar(reader)?),
        14 => Proposition::IntegerMathEqual(
            scratch.read_integer(reader)?,
            scratch.read_integer(reader)?,
        ),
        15 => Proposition::IntegerMathLessThan(
            scratch.read_integer(reader)?,
            scratch.read_integer(reader)?,
        ),
        16 => Proposition::IntegerMathLessOrEqual(
            scratch.read_integer(reader)?,
            scratch.read_integer(reader)?,
        ),
        _ => unreachable!(),
    })
}

#[inline]
pub fn decode_proposition_with_scratch(
    reader: &mut Reader<'_>,
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<Proposition, CodecError> {
    if let Some(prefix) = reader.peek_chunk::<5>()
        && prefix[..4] == [1, 0, 0, 0]
        && is_fast_proposition_leaf_tag(prefix[4])
    {
        reader.skip(5);
        let mut scratch = WithTermScratch {
            scalar: scalar_scratch,
            integer: integer_scratch,
        };
        return decode_proposition_leaf_with_tag(prefix[4], reader, &mut scratch);
    }
    let count = bounded_count(reader, 1)?;
    if count == 1 {
        let tag = reader.u8()?;
        let mut scratch = WithTermScratch {
            scalar: scalar_scratch,
            integer: integer_scratch,
        };
        if is_fast_proposition_leaf_tag(tag) {
            return decode_proposition_leaf_with_tag(tag, reader, &mut scratch);
        }
        let mut children = TableChildren::empty(PropositionTable::LABEL);
        return read_proposition_row_with_tag(tag, reader, &mut children, &mut scratch);
    }
    decode_proposition_multi_with_scratch(
        reader,
        count,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )
}

#[inline(never)]
fn decode_proposition_multi_with_scratch(
    reader: &mut Reader<'_>,
    count: usize,
    prop_scratch: &mut TermTableScratch<Proposition>,
    scalar_scratch: &mut TermTableScratch<ScalarTerm>,
    integer_scratch: &mut TermTableScratch<IntegerMathTerm>,
) -> Result<Proposition, CodecError> {
    if count == 3
        && let Some(&[first_tag]) = reader.peek_chunk::<1>()
        && is_fast_proposition_leaf_tag(first_tag)
    {
        reader.skip(1);
        let mut operand_scratch = WithTermScratch {
            scalar: scalar_scratch,
            integer: integer_scratch,
        };
        let first = decode_proposition_leaf_with_tag(first_tag, reader, &mut operand_scratch)?;
        if let Some(&[second_tag]) = reader.peek_chunk::<1>()
            && is_fast_proposition_leaf_tag(second_tag)
        {
            reader.skip(1);
            let second =
                decode_proposition_leaf_with_tag(second_tag, reader, &mut operand_scratch)?;
            if let Some(&[third_tag]) = reader.peek_chunk::<1>() {
                if third_tag == 8
                    && reader
                        .peek_chunk::<9>()
                        .is_some_and(|chunk| chunk == &[8, 0, 0, 0, 0, 1, 0, 0, 0])
                {
                    reader.skip(9);
                    return Ok(Proposition::Implication {
                        premise: Box::new(first),
                        conclusion: Box::new(second),
                    });
                }
                if (third_tag == 7 || third_tag == 10)
                    && reader.peek_chunk::<13>().is_some_and(|chunk| {
                        chunk == &[third_tag, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
                    })
                {
                    reader.skip(13);
                    return Ok(if third_tag == 7 {
                        Proposition::Conjunction(vec![first, second])
                    } else {
                        Proposition::Disjunction(vec![first, second])
                    });
                }
            }
            return prop_scratch.finish_rows_from(
                PropositionTable::LABEL,
                3,
                |reader, children| {
                    read_proposition_row_inner(reader, children, &mut operand_scratch)
                },
                reader,
                first,
                Some(second),
            );
        }
        return prop_scratch.finish_rows_from(
            PropositionTable::LABEL,
            3,
            |reader, children| read_proposition_row_inner(reader, children, &mut operand_scratch),
            reader,
            first,
            None,
        );
    }
    if count == 0 {
        return Err(CodecError::NonCanonicalTermTable(PropositionTable::LABEL));
    }
    let mut operand_scratch = WithTermScratch {
        scalar: scalar_scratch,
        integer: integer_scratch,
    };
    crate::terms::table::decode_term_table_with_count_and_scratch(
        reader,
        count,
        PropositionTable::LABEL,
        prop_scratch,
        |reader, children| read_proposition_row_inner(reader, children, &mut operand_scratch),
    )
}

struct PropositionTable;

impl TermEncoding for PropositionTable {
    type Term = Proposition;
    const LABEL: &'static str = "proposition";

    #[inline]
    fn is_leaf(term: &Self::Term) -> bool {
        !matches!(
            term,
            Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
        )
    }

    #[inline(always)]
    fn try_encode_small(term: &Self::Term, writer: &mut Writer) -> Result<bool, CodecError> {
        match term {
            Proposition::Implication {
                premise,
                conclusion,
            } if Self::is_leaf(premise) && Self::is_leaf(conclusion) => {
                writer.u32(3);
                write_proposition_row(writer, premise)?;
                write_proposition_row(writer, conclusion)?;
                writer.bytes(&[8, 0, 0, 0, 0, 1, 0, 0, 0]);
                Ok(true)
            }
            Proposition::Conjunction(members) | Proposition::Disjunction(members)
                if members.len() == 2
                    && Self::is_leaf(&members[0])
                    && Self::is_leaf(&members[1]) =>
            {
                let tag = if matches!(term, Proposition::Conjunction(_)) {
                    7
                } else {
                    10
                };
                writer.u32(3);
                write_proposition_row(writer, &members[0])?;
                write_proposition_row(writer, &members[1])?;
                writer.bytes(&[tag, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]);
                Ok(true)
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => Ok(false),
        }
    }

    fn children<'term>(term: &'term Self::Term, children: &mut ChildSink<'term, Self::Term>) {
        match term {
            Proposition::Conjunction(members) | Proposition::Disjunction(members) => {
                children.extend(members)
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => children.extend([premise.as_ref(), conclusion.as_ref()]),
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => children.push(inner.as_ref()),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(_, _)
            | Proposition::LessThan(_, _)
            | Proposition::LessOrEqual(_, _)
            | Proposition::IntegerMathEqual(_, _)
            | Proposition::IntegerMathLessThan(_, _)
            | Proposition::IntegerMathLessOrEqual(_, _)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }

    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
        write_proposition_row(writer, term)
    }

    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError> {
        read_proposition_row(reader, children)
    }
}

/// One layout serves both writers: a module publishes an Identity of inputs
/// and scalar terms, and the checker's ordering key, which never leaves the
/// compiler, may also name type parameters, formals and applications.
fn write_identity(
    writer: &mut Writer,
    clause: &semantic_vocabulary::ClauseIdentity,
) -> Result<(), CodecError> {
    use semantic_vocabulary::{ClauseCarrier, ClauseOperand};
    clause
        .validate()
        .map_err(CodecError::MalformedProposition)?;
    writer.u8(23);
    writer.len("clause operands", clause.values.len())?;
    for value in &clause.values {
        match value.carrier {
            ClauseCarrier::Parameter(binder) => {
                writer.u8(0);
                writer.u32(binder);
            }
            ClauseCarrier::Scalar(ty) => {
                writer.u8(1);
                crate::terms::scalar_types::encode_scalar_type(writer, ty)?;
            }
            ClauseCarrier::Structural(ty) => {
                writer.u8(2);
                writer.id(ty);
            }
            ClauseCarrier::FloatMeaning(format) => {
                writer.u8(3);
                <float_meaning_wire::Format as Field<IeeeFloatFormat>>::write(writer, &format)?;
            }
            ClauseCarrier::ByteContents => {
                writer.u8(4);
            }
        }
        match &value.operand {
            ClauseOperand::ProjectedInput(subject) => {
                // Internal ordering key for a generic obligation. Published clauses
                // have already substituted the selected callback's guarantee.
                writer.u8(6);
                writer.id(subject.root);
                writer.len("projected input", subject.path.len())?;
                for step in &subject.path {
                    if let semantic_vocabulary::ScalarReadProjection::Index(index) = step {
                        writer.u8(1);
                        encode_scalar_term(writer, index)?;
                    } else {
                        let segment =
                            step.static_segment()
                                .ok_or(CodecError::MalformedProposition(
                                    semantic_vocabulary::PropositionError::InvalidClauseIdentity,
                                ))?;
                        writer.u8(0);
                        crate::structural_fields::encode_canonical_structural_path(
                            writer,
                            &[segment],
                            "input projection",
                        )?;
                    }
                }
            }
            ClauseOperand::Input(subject) => {
                if subject.version() != semantic_vocabulary::ContentPlaceVersion::Current {
                    return Err(CodecError::MalformedProposition(
                        semantic_vocabulary::PropositionError::InvalidClauseIdentity,
                    ));
                }
                writer.u8(0);
                encode_canonical_structural_field(
                    writer,
                    subject.root(),
                    subject.path(),
                    "identity subject",
                )?;
            }
            ClauseOperand::Scalar(term) => {
                writer.u8(1);
                encode_scalar_term(writer, term)?;
            }
            ClauseOperand::Formal(position) => {
                writer.u8(2);
                writer.u32(*position);
            }
            ClauseOperand::Application {
                declaration,
                arguments,
            } => {
                match declaration {
                    semantic_vocabulary::ClauseDeclaration::Source { supplier, member } => {
                        writer.u8(3);
                        writer.boolean(supplier.is_some());
                        if let Some((slot, generation)) = supplier {
                            writer.u32(*slot);
                            writer.u32(*generation);
                        }
                        writer.u32(member.0);
                        writer.u32(member.1);
                    }
                    semantic_vocabulary::ClauseDeclaration::Selected(selection) => {
                        writer.u8(5);
                        writer.bytes(selection);
                    }
                }
                writer.reserve(4usize.saturating_add(arguments.len().saturating_mul(4)));
                writer.len("clause arguments", arguments.len())?;
                for &argument in arguments {
                    writer.u32(argument);
                }
            }
            ClauseOperand::FloatMeaning(row) => {
                writer.u8(4);
                MeaningValue::write(writer, row)?;
            }
            ClauseOperand::MathematicalApplication { .. } => {
                return Err(CodecError::NonCanonicalTermTable(
                    "source mathematical application",
                ));
            }
            // Only the checking identity of a lowered program carries a
            // construction; the reader never admits one.
            ClauseOperand::Construction { case, arguments } => {
                if !writer.is_checking_identity() {
                    return Err(CodecError::NonCanonicalTermTable(
                        "source construction of data with storage",
                    ));
                }
                writer.u8(7);
                writer.boolean(case.is_some());
                if let Some(case) = case {
                    writer.id(*case);
                }
                writer.reserve(4usize.saturating_add(arguments.len().saturating_mul(4)));
                writer.len("clause arguments", arguments.len())?;
                for &argument in arguments {
                    writer.u32(argument);
                }
            }
            // Likewise for a case test of a value that is no place.
            ClauseOperand::CaseTest { case, subject } => {
                if !writer.is_checking_identity() {
                    return Err(CodecError::NonCanonicalTermTable(
                        "source case test of a computed value",
                    ));
                }
                writer.u8(8);
                writer.id(*case);
                writer.u32(*subject);
            }
            ClauseOperand::ByteContents(contents) => {
                writer.u8(9);
                match contents {
                    semantic_vocabulary::ByteContentsClauseValue::Observation {
                        version,
                        root,
                        path,
                    } => {
                        writer.u8(0);
                        crate::terms::scalar::encode_content_place_version(writer, *version);
                        writer.id(*root);
                        writer.len("byte-contents path", path.len())?;
                        for step in path {
                            match step {
                                semantic_vocabulary::ScalarReadProjection::Static(
                                    semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                        field,
                                    ),
                                ) => {
                                    writer.u8(1);
                                    writer.id(*field);
                                }
                                semantic_vocabulary::ScalarReadProjection::Static(
                                    semantic_vocabulary::CanonicalStructuralPathSegment::FixedIndex(
                                        index,
                                    ),
                                ) => {
                                    writer.u8(2);
                                    writer.u64(*index);
                                }
                                semantic_vocabulary::ScalarReadProjection::Static(
                                    semantic_vocabulary::CanonicalStructuralPathSegment::Case(case),
                                ) => {
                                    writer.u8(3);
                                    writer.id(*case);
                                }
                                semantic_vocabulary::ScalarReadProjection::Index(index) => {
                                    writer.u8(4);
                                    encode_scalar_term(writer, index)?;
                                }
                                semantic_vocabulary::ScalarReadProjection::Referent => {
                                    writer.u8(5);
                                }
                                semantic_vocabulary::ScalarReadProjection::Static(
                                    semantic_vocabulary::CanonicalStructuralPathSegment::Referent,
                                ) => {
                                    return Err(CodecError::MalformedProposition(
                                        semantic_vocabulary::PropositionError::NonCanonicalScalarReadProjection,
                                    ));
                                }
                                semantic_vocabulary::ScalarReadProjection::Extent
                                | semantic_vocabulary::ScalarReadProjection::Alignment => {
                                    return Err(CodecError::MalformedProposition(
                                        semantic_vocabulary::PropositionError::InvalidClauseIdentity,
                                    ));
                                }
                            }
                        }
                    }
                    semantic_vocabulary::ByteContentsClauseValue::Literal(bytes) => {
                        writer.u8(1);
                        writer.len("byte-contents literal", bytes.len())?;
                        writer.bytes(bytes);
                    }
                }
            }
        }
    }
    writer.u32(clause.left);
    writer.u32(clause.right);
    Ok(())
}

/// A published Identity: each value an input at its data type, a scalar term
/// at its scalar type, a float meaning, or a byte-contents observation/literal.
/// The forms only the checker's ordering key holds are refused by tag.
fn read_identity(
    reader: &mut Reader<'_>,
    scratch: &mut impl PropositionOperandScratch,
) -> Result<semantic_vocabulary::ClauseIdentity, CodecError> {
    use semantic_vocabulary::{
        ByteContentsClauseValue, CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity,
        ClauseOperand, ClauseValue, ScalarReadProjection,
    };
    let count = bounded_count(reader, 2)?;
    let mut values = Vec::new();
    if count > 0 {
        values
            .try_reserve_exact(count)
            .map_err(|_| CodecError::CollectionTooLong("clause operands"))?;
    }
    for _ in 0..count {
        let carrier = match reader.u8()? {
            1 => ClauseCarrier::Scalar(crate::terms::scalar_types::decode_scalar_type(reader)?),
            2 => ClauseCarrier::Structural(reader.id("StructuralTypeId")?),
            3 => ClauseCarrier::FloatMeaning(<float_meaning_wire::Format as Field<
                IeeeFloatFormat,
            >>::read(reader)?),
            4 => ClauseCarrier::ByteContents,
            tag => return Err(CodecError::InvalidTag("Identity carrier", tag)),
        };
        let operand = match reader.u8()? {
            0 => {
                let (root, path) = decode_canonical_structural_field(reader)?;
                ClauseOperand::Input(StructuralCaseSubject::new(root, path))
            }
            1 => ClauseOperand::Scalar(scratch.read_scalar(reader)?),
            4 => ClauseOperand::FloatMeaning(MeaningValue::read(reader)?),
            5 => {
                let declaration = semantic_vocabulary::ClauseDeclaration::Selected(reader.array()?);
                let argument_count = bounded_count(reader, 4)?;
                let mut arguments = Vec::new();
                if argument_count > 0 {
                    let raw_bytes = reader.take(argument_count * 4)?;
                    arguments
                        .try_reserve_exact(argument_count)
                        .map_err(|_| CodecError::CollectionTooLong("clause arguments"))?;
                    for chunk in raw_bytes.as_chunks::<4>().0 {
                        arguments.push(u32::from_le_bytes(*chunk));
                    }
                }
                ClauseOperand::Application {
                    declaration,
                    arguments,
                }
            }
            9 => match reader.u8()? {
                0 => {
                    let version = crate::terms::scalar::decode_content_place_version(reader)?;
                    let root = reader.id("PlaceId")?;
                    let step_count = bounded_count(reader, 1)?;
                    let mut path = Vec::new();
                    if step_count > 0 {
                        path.try_reserve_exact(step_count)
                            .map_err(|_| CodecError::CollectionTooLong("byte-contents path"))?;
                    }
                    for _ in 0..step_count {
                        let step = match reader.u8()? {
                            1 => {
                                ScalarReadProjection::Static(CanonicalStructuralPathSegment::Field(
                                    reader.id("StructuralFieldId")?,
                                ))
                            }
                            2 => ScalarReadProjection::Static(
                                CanonicalStructuralPathSegment::FixedIndex(reader.u64()?),
                            ),
                            3 => {
                                ScalarReadProjection::Static(CanonicalStructuralPathSegment::Case(
                                    reader.id("StructuralCaseId")?,
                                ))
                            }
                            4 => {
                                ScalarReadProjection::Index(Box::new(scratch.read_scalar(reader)?))
                            }
                            5 => ScalarReadProjection::Referent,
                            tag => {
                                return Err(CodecError::InvalidTag("ByteContentsProjection", tag));
                            }
                        };
                        path.push(step);
                    }
                    ClauseOperand::ByteContents(ByteContentsClauseValue::Observation {
                        version,
                        root,
                        path,
                    })
                }
                1 => {
                    let byte_len = bounded_count(reader, 1)?;
                    let bytes = reader.take(byte_len)?.to_vec();
                    ClauseOperand::ByteContents(ByteContentsClauseValue::Literal(bytes))
                }
                tag => return Err(CodecError::InvalidTag("ByteContentsOperand", tag)),
            },
            tag => return Err(CodecError::InvalidTag("Identity operand", tag)),
        };
        values.push(ClauseValue { carrier, operand });
    }
    let clause = ClauseIdentity {
        values,
        left: reader.u32()?,
        right: reader.u32()?,
    };
    clause
        .validate()
        .map_err(CodecError::MalformedProposition)?;
    if !clause.is_portable() {
        return Err(CodecError::MalformedStructuralFoundation(
            "a published Identity pairs an operand with another carrier",
        ));
    }
    Ok(clause)
}

fn write_proposition_row(writer: &mut Writer, proposition: &Proposition) -> Result<(), CodecError> {
    match proposition {
        Proposition::Truth => writer.u8(1),
        Proposition::Falsehood => writer.u8(2),
        Proposition::CpuSupports(feature) => {
            writer.u8(30);
            CpuFeatureField::write(writer, feature)?;
        }
        Proposition::Atom(id) => {
            writer.u8(3);
            writer.id(*id);
        }
        Proposition::Equal(left, right) => {
            writer.u8(4);
            encode_scalar_term(writer, left)?;
            encode_scalar_term(writer, right)?;
        }
        Proposition::LessThan(left, right) => {
            writer.u8(5);
            encode_scalar_term(writer, left)?;
            encode_scalar_term(writer, right)?;
        }
        Proposition::LessOrEqual(left, right) => {
            writer.u8(6);
            encode_scalar_term(writer, left)?;
            encode_scalar_term(writer, right)?;
        }
        Proposition::IntegerMathEqual(left, right) => {
            writer.u8(14);
            encode_integer_math_term(writer, left)?;
            encode_integer_math_term(writer, right)?;
        }
        Proposition::IntegerMathLessThan(left, right) => {
            writer.u8(15);
            encode_integer_math_term(writer, left)?;
            encode_integer_math_term(writer, right)?;
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            writer.u8(16);
            encode_integer_math_term(writer, left)?;
            encode_integer_math_term(writer, right)?;
        }
        Proposition::Conjunction(conjuncts) => {
            writer.u8(7);
            writer.len("conjuncts", conjuncts.len())?;
        }
        Proposition::Implication { .. } => writer.u8(8),
        Proposition::ContentConservation(conservation) => {
            writer.u8(9);
            encode_content_algebra(writer, conservation.algebra())?;
            encode_content_term(writer, conservation.left())?;
            encode_content_term(writer, conservation.right())?;
        }
        Proposition::Disjunction(disjuncts) => {
            writer.u8(10);
            writer.len("disjuncts", disjuncts.len())?;
        }
        Proposition::IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            writer.u8(11);
            encode_ieee_float_comparison_kind(writer, *kind);
            encode_ieee_float_format(writer, *format);
            encode_ieee_float_field(writer, left)?;
            encode_ieee_float_field(writer, right)?;
        }
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            writer.u8(17);
            encode_ieee_float_comparison_kind(writer, *kind);
            encode_ieee_float_format(writer, *format);
            encode_scalar_term(writer, left)?;
            encode_scalar_term(writer, right)?;
        }
        Proposition::StructuralCaseMembership { subject, case } => {
            writer.u8(13);
            crate::terms::scalar::encode_content_place_version(writer, subject.version());
            encode_canonical_structural_field(
                writer,
                subject.root(),
                subject.path(),
                "structural case subject path",
            )?;
            writer.id(*case);
        }
        Proposition::DeclarationIdentity(clause) => {
            if !writer.is_checking_identity() && !clause.is_portable() {
                return Err(CodecError::MalformedStructuralFoundation(
                    "a declaration Identity needs its checked mathematical signature for publication",
                ));
            }
            write_identity(writer, clause)?;
        }
        Proposition::FloatIntegerConversion(clause) => {
            writer.u8(20);
            IntegerConversion::write(writer, clause)?;
        }
        Proposition::IeeeFloatIntegerExact { source, target } => {
            writer.u8(21);
            encode_scalar_term(writer, source)?;
            encode_integer_type(writer, *target)?;
        }
        Proposition::IntegerIeeeFloatExact { source, target } => {
            writer.u8(22);
            encode_scalar_term(writer, source)?;
            encode_ieee_float_format(writer, *target);
        }
        Proposition::IsMere(_) => writer.u8(24),
        Proposition::Squash(_) => writer.u8(26),
        Proposition::Boxed(_) => writer.u8(27),
        Proposition::Universal {
            carrier, binder, ..
        } => {
            writer.u8(25);
            writer.id(*carrier);
            writer.id(*binder);
        }
        Proposition::PortWritten { port, byte } => {
            writer.u8(28);
            encode_scalar_term(writer, port)?;
            encode_scalar_term(writer, byte)?;
        }
        Proposition::ModelSpecificWritten { index, value } => {
            writer.u8(29);
            encode_scalar_term(writer, index)?;
            encode_scalar_term(writer, value)?;
        }
    }
    Ok(())
}

trait PropositionOperandScratch {
    fn read_scalar(&mut self, reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError>;
    fn read_integer(&mut self, reader: &mut Reader<'_>) -> Result<IntegerMathTerm, CodecError>;
}

struct NoTermScratch;
impl PropositionOperandScratch for NoTermScratch {
    fn read_scalar(&mut self, reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
        decode_scalar_term(reader)
    }
    fn read_integer(&mut self, reader: &mut Reader<'_>) -> Result<IntegerMathTerm, CodecError> {
        crate::terms::integer::decode_integer_math_term(reader)
    }
}

struct WithTermScratch<'a> {
    scalar: &'a mut TermTableScratch<ScalarTerm>,
    integer: &'a mut TermTableScratch<IntegerMathTerm>,
}
impl PropositionOperandScratch for WithTermScratch<'_> {
    #[inline(always)]
    fn read_scalar(&mut self, reader: &mut Reader<'_>) -> Result<ScalarTerm, CodecError> {
        decode_scalar_term_in(reader, self.scalar)
    }
    #[inline(always)]
    fn read_integer(&mut self, reader: &mut Reader<'_>) -> Result<IntegerMathTerm, CodecError> {
        decode_integer_math_term_in(reader, self.integer, self.scalar)
    }
}

fn read_proposition_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Proposition>,
) -> Result<Proposition, CodecError> {
    read_proposition_row_inner(reader, children, &mut NoTermScratch)
}

#[inline]
fn read_proposition_row_inner(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Proposition>,
    scratch: &mut impl PropositionOperandScratch,
) -> Result<Proposition, CodecError> {
    // Tags 12, 18, and 19 are retired structural byte-sequence and float-meaning
    // forms and must remain rejected (see `identity_tests`).
    let tag = reader.u8()?;
    read_proposition_row_with_tag(tag, reader, children, scratch)
}

#[inline]
fn read_proposition_row_with_tag(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Proposition>,
    scratch: &mut impl PropositionOperandScratch,
) -> Result<Proposition, CodecError> {
    match tag {
        1..=6 | 14..=16 => decode_proposition_leaf_with_tag(tag, reader, scratch),
        7 => {
            let count = bounded_count(reader, 4)?;
            Ok(Proposition::Conjunction(children.take(reader, count)?))
        }
        8 => {
            let (premise, conclusion) = children.take_two(reader)?;
            Ok(Proposition::Implication {
                premise: Box::new(premise),
                conclusion: Box::new(conclusion),
            })
        }
        10 => {
            let count = bounded_count(reader, 4)?;
            Ok(Proposition::Disjunction(children.take(reader, count)?))
        }
        _ => read_proposition_row_cold(tag, reader, children, scratch),
    }
}

#[cold]
#[inline(never)]
fn read_proposition_row_cold(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Proposition>,
    scratch: &mut impl PropositionOperandScratch,
) -> Result<Proposition, CodecError> {
    Ok(match tag {
        9 => {
            let algebra = decode_content_algebra(reader)?;
            let left = decode_content_term(reader)?;
            let right = decode_content_term(reader)?;
            if left > right {
                return Err(CodecError::NonCanonicalEncoding);
            }
            Proposition::ContentConservation(ContentConservation::new(algebra, left, right))
        }
        11 => Proposition::IeeeFloatComparison {
            kind: decode_ieee_float_comparison_kind(reader)?,
            format: decode_ieee_float_format(reader)?,
            left: decode_ieee_float_field(reader)?,
            right: decode_ieee_float_field(reader)?,
        },
        13 => {
            let version = crate::terms::scalar::decode_content_place_version(reader)?;
            let (root, path) = decode_canonical_structural_field(reader)?;
            Proposition::StructuralCaseMembership {
                subject: StructuralCaseSubject::with_version(version, root, path),
                case: reader.id("StructuralCaseId")?,
            }
        }
        17 => Proposition::ScalarIeeeFloatComparison {
            kind: decode_ieee_float_comparison_kind(reader)?,
            format: decode_ieee_float_format(reader)?,
            left: scratch.read_scalar(reader)?,
            right: scratch.read_scalar(reader)?,
        },
        20 => Proposition::FloatIntegerConversion(Box::new(IntegerConversion::read(reader)?)),
        21 => Proposition::IeeeFloatIntegerExact {
            source: scratch.read_scalar(reader)?,
            target: decode_integer_type(reader)?,
        },
        22 => Proposition::IntegerIeeeFloatExact {
            source: scratch.read_scalar(reader)?,
            target: decode_ieee_float_format(reader)?,
        },
        23 => Proposition::DeclarationIdentity(read_identity(reader, scratch)?),
        24 => Proposition::IsMere(Box::new(children.take_one(reader)?)),
        26 => Proposition::Squash(Box::new(children.take_one(reader)?)),
        27 => Proposition::Boxed(Box::new(children.take_one(reader)?)),
        25 => {
            let carrier = reader.id("StructuralTypeId")?;
            let binder = reader.id("PlaceId")?;
            let body = Box::new(children.take_one(reader)?);
            Proposition::Universal {
                carrier,
                binder,
                body,
            }
        }
        30 => Proposition::CpuSupports(CpuFeatureField::read(reader)?),
        28 => Proposition::PortWritten {
            port: scratch.read_scalar(reader)?,
            byte: scratch.read_scalar(reader)?,
        },
        29 => Proposition::ModelSpecificWritten {
            index: scratch.read_scalar(reader)?,
            value: scratch.read_scalar(reader)?,
        },
        tag => return Err(CodecError::InvalidTag("Proposition", tag)),
    })
}

#[cfg(test)]
fn encode_and_decode_proposition(
    original: &Proposition,
) -> Result<(Vec<u8>, Proposition), CodecError> {
    let mut writer = Writer::default();
    encode_proposition(&mut writer, original)?;
    let bytes = writer.finish();
    let mut reader = Reader::new(&bytes);
    let decoded = decode_proposition(&mut reader)?;
    assert_eq!(reader.remaining(), 0);
    Ok((bytes, decoded))
}

#[cfg(test)]
mod meaning_equation_tests {
    use super::*;
    use numerics::float_semantics::{
        FloatSemanticOperation,
        FloatSemanticValueKind::{Format, Meaning},
    };
    use semantic_vocabulary::{ClauseIdentity, IeeeFloatFormat, ScalarType, ValueId};

    fn flip_commitment_byte(bytes: &[u8], commitment: &[u8]) -> Vec<u8> {
        let mut changed = bytes.to_vec();
        let position = changed
            .windows(commitment.len())
            .position(|window| window == commitment)
            .unwrap();
        changed[position] ^= 1;
        changed
    }

    #[test]
    fn integer_conversion_predicates_round_trip_the_complete_contract_and_carriers() {
        use numerics::float_semantics::FloatSemanticValueKind;
        use numerics::integer_carrier::FixedInteger;
        use semantic_vocabulary::{FloatIntegerConversion, IntegerSign, IntegerType};
        let target = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let source = ScalarTerm::value(
            ValueId::new(1).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        );
        let result = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(target));
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "to_i32",
            &[Meaning],
            FloatSemanticValueKind::Integer(FixedInteger::signed(32)),
        )
        .unwrap();
        let graph =
            FloatIntegerConversion::new(source.clone(), result, operation.contract_identity())
                .unwrap();
        for original in [
            Proposition::IntegerIeeeFloatExact {
                source: ScalarTerm::integer(target, semantic_vocabulary::IntegerValue::Signed(42))
                    .unwrap(),
                target: IeeeFloatFormat::Binary32,
            },
            Proposition::FloatIntegerConversion(Box::new(graph.clone())),
            Proposition::IeeeFloatIntegerExact { source, target },
        ] {
            let (bytes, decoded) = encode_and_decode_proposition(&original).unwrap();
            decoded.validate().unwrap();
            assert_eq!(decoded, original);
            if matches!(original, Proposition::FloatIntegerConversion(_)) {
                for commitment in [graph.operation.commitment, graph.projection.commitment] {
                    let changed = flip_commitment_byte(&bytes, &commitment);
                    assert!(
                        decode_proposition(&mut Reader::new(&changed))
                            .unwrap()
                            .validate()
                            .is_err()
                    );
                }
            }
        }
    }

    #[test]
    fn integer_float_meaning_operands_round_trip_and_reject_carrier_substitution() {
        use numerics::float_semantics::FloatSemanticValueKind::Integer;
        use numerics::integer_carrier::FixedInteger;
        let carrier = FixedInteger::signed(32);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "from_integer",
            &[Format, Integer(carrier)],
            Meaning,
        )
        .unwrap();
        let original = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                ScalarTerm::value(
                    ValueId::new(2).unwrap(),
                    ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                ),
                operation.contract_identity(),
                IeeeFloatFormat::Binary64,
                [ScalarTerm::value(
                    ValueId::new(1).unwrap(),
                    ScalarType::Integer(
                        semantic_vocabulary::IntegerType::from_fixed(carrier).unwrap(),
                    ),
                )],
            )
            .unwrap(),
        );
        let (_, mut decoded) = encode_and_decode_proposition(&original).unwrap();
        decoded.validate().unwrap();
        assert_eq!(decoded, original);
        let Proposition::DeclarationIdentity(ref mut clause) = decoded else {
            unreachable!()
        };
        let FloatMeaningClauseValue::Application { operands, .. } =
            clause.float_meaning_rows_mut().next_back().unwrap()
        else {
            unreachable!()
        };
        operands[1] = FloatMeaningClauseOperand::Integer(ScalarTerm::value(
            ValueId::new(1).unwrap(),
            ScalarType::Integer(
                semantic_vocabulary::IntegerType::from_fixed(FixedInteger::unsigned(32)).unwrap(),
            ),
        ));
        // An Identity is checked before it is written, so a changed integer
        // carrier never reaches the wire.
        assert!(matches!(
            encode_proposition(&mut Writer::default(), &decoded),
            Err(CodecError::MalformedProposition(_))
        ));
    }

    #[test]
    fn float_meaning_equations_round_trip_the_full_catalog_and_scalar_sources() {
        let format = IeeeFloatFormat::Binary64;
        let scalar = ScalarType::IeeeFloat(format);
        let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar);
        let operation = FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "divide",
            &[Format, Meaning, Meaning],
            Meaning,
        )
        .unwrap();
        let original = Proposition::DeclarationIdentity(
            ClauseIdentity::float_result_equation(
                value(3),
                operation.contract_identity(),
                format,
                [value(1), value(2)],
            )
            .unwrap(),
        );
        let (bytes, decoded) = encode_and_decode_proposition(&original).unwrap();
        decoded.validate().unwrap();
        assert_eq!(decoded, original);
        let changed = flip_commitment_byte(&bytes, &operation.contract_identity().commitment);
        assert!(
            matches!(
                decode_proposition(&mut Reader::new(&changed)),
                Err(CodecError::MalformedProposition(_))
            ),
            "catalog commitment mutation cannot become an opaque accepted equality"
        );
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue,
        IntegerSign, IntegerType, PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
        ValueId,
    };

    fn identity(values: Vec<ClauseValue>) -> Proposition {
        Proposition::DeclarationIdentity(ClauseIdentity {
            values,
            left: 0,
            right: 1,
        })
    }

    fn round_trip(original: &Proposition) -> Result<Proposition, CodecError> {
        encode_and_decode_proposition(original).map(|(_, decoded)| decoded)
    }

    #[test]
    fn an_identity_of_inputs_and_scalar_terms_is_published_as_tag_23() {
        let record = ClauseCarrier::Structural(StructuralTypeId::new(3).unwrap());
        let input = |root, path| ClauseValue {
            carrier: record,
            operand: ClauseOperand::Input(StructuralCaseSubject::new(
                PlaceId::new(root).unwrap(),
                path,
            )),
        };
        let field = vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(2).unwrap(),
        )];
        let integer = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let scalar = |id| ClauseValue {
            carrier: ClauseCarrier::Scalar(integer),
            operand: ClauseOperand::Scalar(ScalarTerm::value(ValueId::new(id).unwrap(), integer)),
        };
        for original in [
            identity(vec![input(1, Vec::new()), input(2, field.clone())]),
            identity(vec![scalar(1), scalar(2)]),
        ] {
            assert_eq!(round_trip(&original).unwrap(), original);
        }
        // An applied declaration or a type parameter names what only the
        // source checker's signature defines, so a module refuses it.
        let applied = ClauseValue {
            carrier: record,
            operand: ClauseOperand::Application {
                declaration: semantic_vocabulary::ClauseDeclaration::Source {
                    supplier: None,
                    member: (1, 1),
                },
                arguments: vec![0],
            },
        };
        let parameter = ClauseValue {
            carrier: ClauseCarrier::Parameter(0),
            operand: ClauseOperand::Formal(0),
        };
        for unpublished in [
            identity(vec![input(1, Vec::new()), applied]),
            identity(vec![parameter.clone(), parameter]),
        ] {
            assert_eq!(
                round_trip(&unpublished),
                Err(CodecError::MalformedStructuralFoundation(
                    "a declaration Identity needs its checked mathematical signature for publication",
                ))
            );
        }
    }

    #[test]
    fn the_retired_structural_byte_sequence_and_float_meaning_tags_are_rejected() {
        for retired in [12, 18, 19] {
            let mut writer = Writer::default();
            encode_proposition(&mut writer, &Proposition::Truth).unwrap();
            let mut bytes = writer.finish();
            *bytes.last_mut().unwrap() = retired;
            assert_eq!(
                decode_proposition(&mut Reader::new(&bytes)),
                Err(CodecError::InvalidTag("Proposition", retired))
            );
        }
    }

    #[test]
    fn non_canonical_content_separation_and_conservation_are_rejected() {
        use semantic_vocabulary::{
            ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentPlaceSegment,
            ContentPlaceVersion, ContentProjectionIdentity, ContentStructuralPlace, ContentTerm,
        };
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::IntervalSet,
            parameter: std::sync::Arc::from(""),
        };
        let make_projection = |domain_raw: u64| ContentTerm::Projection {
            projection: ContentProjectionIdentity {
                domain: ContentDomainId::new(domain_raw).unwrap(),
                projection_report_fingerprint: 1,
            },
            subject: ContentStructuralPlace {
                version: ContentPlaceVersion::Entry,
                root: semantic_vocabulary::PlaceId::new(1).unwrap(),
                segments: vec![ContentPlaceSegment::Field(std::sync::Arc::from("field"))],
            },
        };
        let first = make_projection(1);
        let second = make_projection(2);
        assert!(first < second);

        // Unsorted ContentTerm::Separate([second, first]).
        let mut sep_writer = Writer::default();
        sep_writer.u8(2);
        sep_writer.len("terms", 2).unwrap();
        crate::terms::content::encode_content_term(&mut sep_writer, &second).unwrap();
        crate::terms::content::encode_content_term(&mut sep_writer, &first).unwrap();
        assert_eq!(
            crate::terms::content::decode_content_term(&mut Reader::new(&sep_writer.finish())),
            Err(CodecError::NonCanonicalEncoding)
        );

        // Swapped ContentConservation { left: second, right: first }.
        let mut cons_writer = Writer::default();
        cons_writer.u32(1);
        cons_writer.u8(9);
        crate::terms::content::encode_content_algebra(&mut cons_writer, &algebra).unwrap();
        crate::terms::content::encode_content_term(&mut cons_writer, &second).unwrap();
        crate::terms::content::encode_content_term(&mut cons_writer, &first).unwrap();
        assert_eq!(
            decode_proposition(&mut Reader::new(&cons_writer.finish())),
            Err(CodecError::NonCanonicalEncoding)
        );
    }

    #[test]
    fn structural_case_membership_round_trips_entry_and_current_versions_and_rejects_invalid_version()
     {
        use semantic_vocabulary::{
            CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, StructuralCaseId,
            StructuralCaseSubject, StructuralFieldId,
        };
        let root = PlaceId::new(2).unwrap();
        let path = vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(4).unwrap(),
        )];
        let case = StructuralCaseId::new(7).unwrap();
        let entry_prop = Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::with_version(
                ContentPlaceVersion::Entry,
                root,
                path.clone(),
            ),
            case,
        };
        let current_prop = Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::with_version(ContentPlaceVersion::Current, root, path),
            case,
        };

        let mut entry_writer = Writer::default();
        encode_proposition(&mut entry_writer, &entry_prop).unwrap();
        let entry_bytes = entry_writer.finish();

        let mut current_writer = Writer::default();
        encode_proposition(&mut current_writer, &current_prop).unwrap();
        let current_bytes = current_writer.finish();

        assert_ne!(entry_bytes, current_bytes);
        assert_eq!(
            decode_proposition(&mut Reader::new(&entry_bytes)).unwrap(),
            entry_prop
        );
        assert_eq!(
            decode_proposition(&mut Reader::new(&current_bytes)).unwrap(),
            current_prop
        );

        let mut invalid_version = entry_bytes.clone();
        // 4-byte row count + 1-byte proposition tag (13) -> index 5 is the version byte.
        assert_eq!(invalid_version[4], 13);
        invalid_version[5] = 9;
        assert_eq!(
            decode_proposition(&mut Reader::new(&invalid_version)),
            Err(CodecError::InvalidTag("ContentPlaceVersion", 9))
        );
    }
}
