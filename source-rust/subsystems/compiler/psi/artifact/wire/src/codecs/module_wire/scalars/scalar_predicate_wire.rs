// Wire codec for DAG-structured `ScalarPredicateNode` trees in `ScalarConditions`, enforcing
// backward-only node coordinates so cycles and forward edges reject on decode.

use super::super::super::super::wire_fields::{Field, wire_enum};
use super::super::super::super::{
    CodecError,
    wire::{Reader, Writer},
};
use super::super::scalar_condition_wire::{
    BigIntField, Role, Subject, decode_observation, encode_observation,
};
#[cfg(test)]
use super::super::scalar_condition_wire::{encode_integer, encode_role, encode_subject};
use arena::{Arena, Handle};
use numerics::scalar_predicates::{PredicateNode, PredicateOperator, ScalarValue};
use terminal_psi::{ScalarConditions, ScalarPredicateNode};

wire_enum! {
    Operator: PredicateOperator, "PredicateOperator" {
        1 => And, 2 => Or, 3 => Equal, 4 => NotEqual,
        5 => Less, 6 => LessOrEqual, 7 => Greater, 8 => GreaterOrEqual,
    }
}

// A slot may have been recycled. Only the exact live handle becomes visible,
// and only after its node has been emitted in arena iteration order.
fn coordinate(
    emitted: &[(u32, u32)],
    reference: Handle<ScalarPredicateNode>,
) -> Result<u32, CodecError> {
    reference
        .arena_index()
        .checked_sub(1)
        .and_then(|slot| emitted.get(slot as usize))
        .filter(|(generation, _)| *generation != 0 && *generation == reference.generation())
        .map(|(_, ordinal)| *ordinal)
        .ok_or(CodecError::MalformedStructuralFoundation(
            "scalar predicate lost a preceding child",
        ))
}

fn reference(
    reader: &mut Reader<'_>,
    references: &[Handle<ScalarPredicateNode>],
) -> Result<Handle<ScalarPredicateNode>, CodecError> {
    references.get(reader.u32()? as usize).copied().ok_or(
        CodecError::MalformedStructuralFoundation("scalar predicate lost a preceding child"),
    )
}

pub(crate) fn encode(writer: &mut Writer, conditions: &ScalarConditions) -> Result<(), CodecError> {
    writer.len("scalar predicates", conditions.predicates().len())?;
    for condition in conditions.predicates() {
        Subject::write(writer, &condition.subject)?;
        Role::write(writer, &condition.role)?;
        writer.string("scalar predicate description", &condition.description)?;
        writer.len("scalar predicate nodes", condition.nodes().len())?;
        let mut emitted = vec![(0, 0); condition.nodes().storage_slice().len()];
        for (ordinal, (handle, node)) in condition.nodes().iter().enumerate() {
            match &node.0 {
                PredicateNode::Missing | PredicateNode::Value(ScalarValue::Unknown) => {
                    return Err(CodecError::MalformedStructuralFoundation(
                        "scalar predicate contains an absent value",
                    ));
                }
                PredicateNode::Value(ScalarValue::Integer(value)) => {
                    writer.u8(1);
                    BigIntField::write(writer, value)?;
                }
                PredicateNode::Value(ScalarValue::Boolean(value)) => {
                    writer.u8(2);
                    writer.boolean(*value);
                }
                PredicateNode::Leaf(observation) => {
                    writer.u8(3);
                    encode_observation(writer, observation)?;
                }
                PredicateNode::Forward(child) | PredicateNode::Not(child) => {
                    writer.u8(if matches!(node.0, PredicateNode::Forward(_)) {
                        4
                    } else {
                        5
                    });
                    writer.u32(coordinate(&emitted, *child)?);
                }
                PredicateNode::Binary {
                    operator,
                    left,
                    right,
                } => {
                    writer.u8(6);
                    Operator::write(writer, operator)?;
                    writer.u32(coordinate(&emitted, *left)?);
                    writer.u32(coordinate(&emitted, *right)?);
                }
            }
            emitted[handle.arena_index() as usize - 1] = (
                handle.generation(),
                u32::try_from(ordinal)
                    .map_err(|_| CodecError::CollectionTooLong("scalar predicate nodes"))?,
            );
        }
        writer.u32(coordinate(&emitted, condition.root())?);
    }
    Ok(())
}

pub(crate) fn decode(
    reader: &mut Reader<'_>,
    conditions: &mut ScalarConditions,
) -> Result<(), CodecError> {
    for _ in 0..super::super::super::super::wire::bounded_count(reader, 1)? {
        let subject = Subject::read(reader)?;
        let role = Role::read(reader)?;
        let description = reader.arc_str("scalar predicate description")?;
        let node_count = super::super::super::super::wire::bounded_count(reader, 1)?;
        let mut nodes = Arena::new();
        let mut references = Vec::with_capacity(node_count);
        for _ in 0..node_count {
            let node = match reader.u8()? {
                1 => PredicateNode::Value(ScalarValue::Integer(BigIntField::read(reader)?)),
                2 => PredicateNode::Value(ScalarValue::Boolean(reader.boolean()?)),
                3 => PredicateNode::Leaf(decode_observation(reader)?),
                4 => PredicateNode::Forward(reference(reader, &references)?),
                5 => PredicateNode::Not(reference(reader, &references)?),
                6 => PredicateNode::Binary {
                    operator: Operator::read(reader)?,
                    left: reference(reader, &references)?,
                    right: reference(reader, &references)?,
                },
                tag => return Err(CodecError::InvalidTag("ScalarPredicateNode", tag)),
            };
            references.push(nodes.insert(ScalarPredicateNode(node)));
        }
        let root = reference(reader, &references)?;
        conditions
            .retain_predicate(subject, role, description, nodes, root)
            .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use bignum::BigInt;
    use semantic_vocabulary::{ScalarApplicationId, ScalarConditionRole};
    use terminal_psi::{ScalarConditionSubject, ScalarRangeObservation};

    #[test]
    fn sparse_predicate_uses_live_ordinals_and_exact_generations() {
        fn bytes(sparse: bool) -> Vec<u8> {
            let mut nodes = Arena::new();
            let gap = sparse.then(|| nodes.insert(ScalarPredicateNode::default()));
            let child = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
                ScalarValue::Boolean(true),
            )));
            let root = nodes.insert(ScalarPredicateNode(PredicateNode::Not(child)));
            if let Some(gap) = gap {
                assert!(nodes.free(gap));
            }
            let mut conditions = ScalarConditions::default();
            conditions
                .retain_predicate(
                    ScalarConditionSubject::Module,
                    ScalarConditionRole::Result,
                    "negation".into(),
                    nodes,
                    root,
                )
                .unwrap();
            let mut writer = Writer::default();
            encode(&mut writer, &conditions).unwrap();
            writer.finish()
        }
        assert_eq!(bytes(true), bytes(false));
        let emitted = [(0, 0), (2, 0)];
        assert_eq!(coordinate(&emitted, Handle::from_parts(2, 2)).unwrap(), 0);
        assert!(coordinate(&emitted, Handle::from_parts(2, 1)).is_err());
        assert!(coordinate(&emitted, Handle::from_arena_index(1)).is_err());
        assert!(coordinate(&emitted, Handle::invalid()).is_err());
    }

    #[test]
    fn scalar_predicate_round_trip_retains_both_equality_operands_and_short_circuiting() {
        let first = ScalarApplicationId::new(13).unwrap();
        let second = ScalarApplicationId::new(19).unwrap();
        let mut nodes = Arena::new();
        let left = nodes.insert(ScalarPredicateNode(PredicateNode::Leaf(
            ScalarRangeObservation::Application(first),
        )));
        let right = nodes.insert(ScalarPredicateNode(PredicateNode::Leaf(
            ScalarRangeObservation::Application(second),
        )));
        let equality = nodes.insert(ScalarPredicateNode(PredicateNode::Binary {
            operator: PredicateOperator::Equal,
            left,
            right,
        }));
        let mut conditions = ScalarConditions::default();
        conditions
            .retain_predicate(
                ScalarConditionSubject::Module,
                ScalarConditionRole::Result,
                "both recipes agree".into(),
                nodes,
                equality,
            )
            .unwrap();
        let mut nodes = Arena::new();
        let known = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
            ScalarValue::Boolean(true),
        )));
        let unknown = nodes.insert(ScalarPredicateNode(PredicateNode::Leaf(
            ScalarRangeObservation::Application(second),
        )));
        let bound = nodes.insert(ScalarPredicateNode(PredicateNode::Value(
            ScalarValue::Integer(BigInt::from_u64(24)),
        )));
        let comparison = nodes.insert(ScalarPredicateNode(PredicateNode::Binary {
            operator: PredicateOperator::Equal,
            left: unknown,
            right: bound,
        }));
        let root = nodes.insert(ScalarPredicateNode(PredicateNode::Binary {
            operator: PredicateOperator::Or,
            left: known,
            right: comparison,
        }));
        conditions
            .retain_predicate(
                ScalarConditionSubject::Module,
                ScalarConditionRole::Prerequisite,
                "selected disjunction".into(),
                nodes,
                root,
            )
            .unwrap();
        let mut writer = Writer::default();
        encode(&mut writer, &conditions).unwrap();
        let bytes = writer.finish();
        drop(conditions);
        let mut decoded = ScalarConditions::default();
        let mut reader = Reader::new(&bytes);
        decode(&mut reader, &mut decoded).unwrap();
        assert_eq!(reader.remaining(), 0);
        assert_eq!(decoded.predicates()[0].role, ScalarConditionRole::Result);
        assert_eq!(
            decoded.predicates()[1].role,
            ScalarConditionRole::Prerequisite
        );
        assert_eq!(decoded.observations().count(), 3);
        for (second_value, expected) in [
            (Some(24), Some(true)),
            (Some(16), Some(false)),
            (None, None),
        ] {
            let mut observed = Vec::new();
            let result = decoded.predicates()[0].evaluate(&mut |observation| {
                let ScalarRangeObservation::Application(application) = observation else {
                    panic!("expected application");
                };
                observed.push(application);
                let value = if application == first {
                    Some(24)
                } else {
                    second_value
                }?;
                Some(ScalarValue::Integer(BigInt::from_u64(value)))
            });
            assert_eq!(observed, vec![first, second]);
            assert_eq!(result, expected.map(ScalarValue::Boolean));
        }
        assert_eq!(
            decoded.predicates()[1].evaluate(&mut |_| panic!("skipped observation")),
            Some(ScalarValue::Boolean(true))
        );
        let mut writer = Writer::default();
        encode(&mut writer, &decoded).unwrap();
        assert_eq!(writer.finish(), bytes);
    }

    #[test]
    fn scalar_predicate_codec_rejects_forward_edges_and_missing_roots() {
        for forward in [false, true] {
            let mut writer = Writer::default();
            writer.u32(1);
            encode_subject(&mut writer, ScalarConditionSubject::Module);
            encode_role(
                &mut writer,
                semantic_vocabulary::ScalarConditionRole::Prerequisite,
            );
            writer.string("description", "malformed graph").unwrap();
            writer.u32(1);
            if forward {
                writer.u8(4);
                writer.u32(0);
            } else {
                writer.u8(2);
                writer.boolean(true);
                writer.u32(1);
            }
            assert!(matches!(
                decode(
                    &mut Reader::new(&writer.finish()),
                    &mut ScalarConditions::default()
                ),
                Err(CodecError::MalformedStructuralFoundation(
                    "scalar predicate lost a preceding child"
                ))
            ));
        }
    }

    #[test]
    fn scalar_predicate_codec_rejects_ill_typed_skipped_operands() {
        let mut writer = Writer::default();
        writer.u32(1);
        encode_subject(&mut writer, ScalarConditionSubject::Module);
        encode_role(
            &mut writer,
            semantic_vocabulary::ScalarConditionRole::Prerequisite,
        );
        writer
            .string("description", "true or integer is not formed")
            .unwrap();
        writer.u32(3);
        writer.u8(2);
        writer.boolean(true);
        writer.u8(1);
        encode_integer(&mut writer, &BigInt::from_u64(7)).unwrap();
        writer.u8(6);
        writer.u8(2);
        writer.u32(0);
        writer.u32(1);
        writer.u32(2);
        assert!(matches!(
            decode(
                &mut Reader::new(&writer.finish()),
                &mut ScalarConditions::default()
            ),
            Err(CodecError::MalformedStructuralFoundation(
                "scalar predicate operator has incompatible operand kinds"
            ))
        ));
    }
}
