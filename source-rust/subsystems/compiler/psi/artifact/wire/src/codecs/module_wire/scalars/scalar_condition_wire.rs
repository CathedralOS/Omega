// Wire codecs for `ScalarConditions`: canonical `BigInt` bounds, range requirements,
// postfix `IntegerBoundStep` stacks, nested predicates, and completion conditions.

use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer};
use super::super::super::super::wire_fields::{Field, Id, List, Scalar, U64, wire_enum};
use bignum::BigInt;
use numerics::integer_bounds::IntegerBoundStep;
use semantic_vocabulary::ScalarConditionRole;
use terminal_psi::{
    ProofDeclarationId, ScalarCompletionCondition, ScalarConditionSubject, ScalarConditions,
    ScalarRangeCondition, ScalarRangeObservation, ScalarRangeRequirement,
};

struct DeclId;
impl Field<ProofDeclarationId> for DeclId {
    fn write(writer: &mut Writer, value: &ProofDeclarationId) -> Result<(), CodecError> {
        writer.u32(value.0);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<ProofDeclarationId, CodecError> {
        Ok(ProofDeclarationId(reader.u32()?))
    }
}

// Sign-magnitude encoding for `BigInt`; `from_canonical_words` rejects negative zero and
// trailing zero words on decode so every integer has a single wire representation.
pub(crate) struct BigIntField;
impl Field<BigInt> for BigIntField {
    fn write(writer: &mut Writer, value: &BigInt) -> Result<(), CodecError> {
        writer.boolean(value.is_negative());
        writer.len("bound magnitude words", value.magnitude_words().len())?;
        for word in value.magnitude_words() {
            writer.u64(*word);
        }
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<BigInt, CodecError> {
        let negative = reader.boolean()?;
        let words = List::<U64, 8>::read(reader)?;
        BigInt::from_canonical_words(negative, words)
            .map_err(CodecError::MalformedStructuralFoundation)
    }
}

#[cfg(test)]
pub(crate) fn encode_integer(writer: &mut Writer, value: &BigInt) -> Result<(), CodecError> {
    BigIntField::write(writer, value)
}

#[cfg(test)]
pub(crate) fn decode_integer(reader: &mut Reader<'_>) -> Result<BigInt, CodecError> {
    BigIntField::read(reader)
}

wire_enum! {
    Role: ScalarConditionRole, "ScalarConditionRole" {
        1 => Prerequisite,
        2 => Result,
    }
    Subject: ScalarConditionSubject, "ScalarConditionSubject" {
        1 => Module,
        2 => Declaration(declaration: DeclId),
        4 => Application(application: Id),
    }
    RangeReq: ScalarRangeRequirement, "ScalarRangeRequirement" {
        1 => Fixed { minimum: BigIntField, maximum: BigIntField },
        2 => AddressModel,
    }
}

#[cfg(test)]
pub(crate) fn encode_role(writer: &mut Writer, role: ScalarConditionRole) {
    let _ = Role::write(writer, &role);
}

#[cfg(test)]
pub(crate) fn encode_subject(writer: &mut Writer, subject: ScalarConditionSubject) {
    let _ = Subject::write(writer, &subject);
}

pub(crate) fn encode_observation(
    writer: &mut Writer,
    observation: &ScalarRangeObservation,
) -> Result<(), CodecError> {
    match observation {
        ScalarRangeObservation::Missing => Err(CodecError::MalformedStructuralFoundation(
            "scalar condition contains an absent observation",
        )),
        ScalarRangeObservation::Literal(value) => {
            writer.u8(1);
            BigIntField::write(writer, value)
        }
        ScalarRangeObservation::Application(application) => {
            writer.u8(2);
            Id::write(writer, application)
        }
        ScalarRangeObservation::EntryResult {
            application,
            machine,
            result,
            scalar_type,
        } => {
            writer.u8(3);
            Id::write(writer, application)?;
            Id::write(writer, machine)?;
            Id::write(writer, result)?;
            Scalar::write(writer, scalar_type)
        }
    }
}

pub(crate) fn decode_observation(
    reader: &mut Reader<'_>,
) -> Result<ScalarRangeObservation, CodecError> {
    Ok(match reader.u8()? {
        1 => ScalarRangeObservation::Literal(BigIntField::read(reader)?),
        2 => ScalarRangeObservation::Application(Id::read(reader)?),
        3 => ScalarRangeObservation::EntryResult {
            application: Id::read(reader)?,
            machine: Id::read(reader)?,
            result: Id::read(reader)?,
            scalar_type: Scalar::read(reader)?,
        },
        tag => return Err(CodecError::InvalidTag("ScalarRangeObservation", tag)),
    })
}

pub(crate) fn encode(writer: &mut Writer, conditions: &ScalarConditions) -> Result<(), CodecError> {
    writer.len("scalar range conditions", conditions.ranges().len())?;
    for condition in conditions.ranges() {
        let ScalarRangeCondition::Range {
            subject,
            role,
            requirement,
            ..
        } = condition
        else {
            return Err(CodecError::MalformedStructuralFoundation(
                "scalar condition is absent",
            ));
        };
        Subject::write(writer, subject)?;
        Role::write(writer, role)?;
        RangeReq::write(writer, requirement)?;
        let steps = conditions
            .steps(condition)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        writer.len("scalar bound steps", steps.len())?;
        for step in steps {
            match step {
                IntegerBoundStep::Missing => {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "scalar condition contains an absent step",
                    ));
                }
                IntegerBoundStep::Bounds { low, high } => {
                    writer.u8(1);
                    BigIntField::write(writer, low)?;
                    BigIntField::write(writer, high)?;
                }
                IntegerBoundStep::Observation(obs) => {
                    writer.u8(2);
                    encode_observation(writer, obs)?;
                }
                IntegerBoundStep::Add => writer.u8(3),
                IntegerBoundStep::Subtract => writer.u8(4),
                IntegerBoundStep::Multiply => writer.u8(5),
                IntegerBoundStep::Union => writer.u8(6),
                IntegerBoundStep::Interval => writer.u8(7),
                IntegerBoundStep::Intersect => writer.u8(8),
                IntegerBoundStep::Equal => writer.u8(9),
                IntegerBoundStep::LessThan => writer.u8(10),
            }
        }
    }
    super::super::scalar_predicate_wire::encode(writer, conditions)?;
    writer.len(
        "scalar completion conditions",
        conditions.completions().len(),
    )?;
    for condition in conditions.completions() {
        let ScalarCompletionCondition::Complete {
            subject,
            application,
        } = condition
        else {
            return Err(CodecError::MalformedStructuralFoundation(
                "scalar completion is absent",
            ));
        };
        Subject::write(writer, subject)?;
        Id::write(writer, application)?;
    }
    Ok(())
}

pub(crate) fn decode(reader: &mut Reader<'_>) -> Result<ScalarConditions, CodecError> {
    let mut conditions = ScalarConditions::default();
    let range_count = usize::try_from(reader.count()?).map_err(|_| CodecError::UnexpectedEnd)?;
    if range_count > reader.remaining() {
        return Err(CodecError::UnexpectedEnd);
    }
    for _ in 0..range_count {
        let subject = Subject::read(reader)?;
        let role = Role::read(reader)?;
        let requirement = RangeReq::read(reader)?;
        let step_count = usize::try_from(reader.count()?).map_err(|_| CodecError::UnexpectedEnd)?;
        if step_count > reader.remaining() {
            return Err(CodecError::UnexpectedEnd);
        }
        let mut steps = Vec::with_capacity(step_count);
        for _ in 0..step_count {
            steps.push(match reader.u8()? {
                1 => IntegerBoundStep::Bounds {
                    low: BigIntField::read(reader)?,
                    high: BigIntField::read(reader)?,
                },
                2 => IntegerBoundStep::Observation(decode_observation(reader)?),
                3 => IntegerBoundStep::Add,
                4 => IntegerBoundStep::Subtract,
                5 => IntegerBoundStep::Multiply,
                6 => IntegerBoundStep::Union,
                7 => IntegerBoundStep::Interval,
                8 => IntegerBoundStep::Intersect,
                9 => IntegerBoundStep::Equal,
                10 => IntegerBoundStep::LessThan,
                tag => return Err(CodecError::InvalidTag("IntegerBoundStep", tag)),
            });
        }
        conditions
            .retain_range(subject, role, requirement, steps)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    super::super::scalar_predicate_wire::decode(reader, &mut conditions)?;
    let completion_count =
        usize::try_from(reader.count()?).map_err(|_| CodecError::UnexpectedEnd)?;
    if completion_count > reader.remaining() {
        return Err(CodecError::UnexpectedEnd);
    }
    for _ in 0..completion_count {
        let subject = Subject::read(reader)?;
        let application = Id::read(reader)?;
        conditions.retain_completion(subject, application);
    }
    Ok(conditions)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, ScalarApplicationId, ScalarConditionRole, ScalarType,
        ValueId,
    };
    use terminal_psi::ProofDeclarationId;

    #[test]
    fn scalar_conditions_round_trip_subjects_observations_and_bound_operations() {
        let application = ScalarApplicationId::new(3).unwrap();
        let machine = MachineId::new(7).unwrap();
        let entry_result = ScalarRangeObservation::EntryResult {
            application,
            machine,
            result: ValueId::new(11).unwrap(),
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
        };
        let wide = BigInt::from_u64(1).shl_bits(260);
        let mut steps = vec![IntegerBoundStep::Observation(
            ScalarRangeObservation::Application(application),
        )];
        for operation in [
            IntegerBoundStep::Add,
            IntegerBoundStep::Subtract,
            IntegerBoundStep::Multiply,
            IntegerBoundStep::Union,
            IntegerBoundStep::Interval,
            IntegerBoundStep::Intersect,
            IntegerBoundStep::Equal,
            IntegerBoundStep::LessThan,
        ] {
            steps.push(IntegerBoundStep::Observation(entry_result.clone()));
            steps.push(operation);
        }
        steps.extend([
            IntegerBoundStep::Bounds {
                low: wide.negate(),
                high: wide.clone(),
            },
            IntegerBoundStep::Intersect,
            IntegerBoundStep::Observation(ScalarRangeObservation::Literal(BigInt::from_u64(5))),
            IntegerBoundStep::Union,
        ]);
        let mut conditions = ScalarConditions::default();
        for subject in [
            ScalarConditionSubject::Module,
            ScalarConditionSubject::Declaration(ProofDeclarationId(7)),
            ScalarConditionSubject::Application(application),
        ] {
            conditions.retain_completion(subject, application);
            for (requirement, role) in [
                ScalarRangeRequirement::AddressModel,
                ScalarRangeRequirement::Fixed {
                    minimum: wide.negate(),
                    maximum: wide.clone(),
                },
            ]
            .into_iter()
            .zip([
                ScalarConditionRole::Prerequisite,
                ScalarConditionRole::Result,
            ]) {
                conditions
                    .retain_range(subject, role, requirement, steps.clone())
                    .unwrap();
            }
        }
        let mut writer = Writer::default();
        encode(&mut writer, &conditions).unwrap();
        let bytes = writer.finish();
        let mut reader = Reader::new(&bytes);
        let decoded = decode(&mut reader).unwrap();
        assert_eq!(decoded, conditions);
        for (condition, role) in decoded.ranges().iter().zip(
            [
                ScalarConditionRole::Prerequisite,
                ScalarConditionRole::Result,
            ]
            .into_iter()
            .cycle(),
        ) {
            assert!(
                matches!(condition, ScalarRangeCondition::Range { role: retained, .. } if *retained == role)
            );
        }
        assert_eq!(reader.remaining(), 0);
        let mut writer = Writer::default();
        encode(&mut writer, &decoded).unwrap();
        assert_eq!(writer.finish(), bytes);
    }

    #[test]
    fn scalar_conditions_reject_semantic_marker_without_explicit_roles() {
        for marker in [236_u16, 237] {
            let mut bytes = super::super::super::super::super::MAGIC.to_vec();
            bytes.extend_from_slice(&marker.to_le_bytes());
            assert!(matches!(
                super::super::super::super::super::decode_module(&bytes),
                Err(CodecError::UnsupportedFormatMarker(actual)) if actual == marker
            ));
        }
    }

    #[test]
    fn scalar_conditions_reject_absent_or_unknown_roles() {
        for role in [0, 3, u8::MAX] {
            let mut writer = Writer::default();
            writer.u32(1);
            encode_subject(&mut writer, ScalarConditionSubject::Module);
            writer.u8(role);
            assert!(matches!(
                decode(&mut Reader::new(&writer.finish())),
                Err(CodecError::InvalidTag("ScalarConditionRole", rejected)) if rejected == role
            ));
        }
    }

    #[test]
    fn scalar_conditions_reject_malformed_bound_stack() {
        let mut writer = Writer::default();
        writer.u32(1);
        writer.u8(1);
        encode_role(
            &mut writer,
            semantic_vocabulary::ScalarConditionRole::Prerequisite,
        );
        writer.u8(2);
        writer.u32(1);
        writer.u8(3);
        assert!(matches!(
            decode(&mut Reader::new(&writer.finish())),
            Err(CodecError::MalformedStructuralFoundation(
                "scalar condition has missing bound operands"
            ))
        ));
    }

    #[test]
    fn scalar_conditions_reject_noncanonical_and_truncated_integers() {
        for (negative, words) in [(true, vec![]), (false, vec![0]), (false, vec![9, 0])] {
            let mut writer = Writer::default();
            writer.boolean(negative);
            writer.len("words", words.len()).unwrap();
            for word in words {
                writer.u64(word);
            }
            assert!(matches!(
                decode_integer(&mut Reader::new(&writer.finish())),
                Err(CodecError::MalformedStructuralFoundation(
                    "integer magnitude is not canonical"
                ))
            ));
        }
        let mut writer = Writer::default();
        writer.boolean(false);
        writer.u32(u32::MAX);
        assert!(matches!(
            decode_integer(&mut Reader::new(&writer.finish())),
            Err(CodecError::UnexpectedEnd)
        ));
    }
}
