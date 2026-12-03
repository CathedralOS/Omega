use super::*;
use crate::bridge_values::value_pieces;
use calling_conventions::{CallSignature, CallingPolicy, ValueLocation, evaluate_call_plan};
#[test]
fn darwin_record_uses_its_inbound_stack_slot_and_internal_scalar_slot() {
    let policy = CallingPolicy::native_for_target(NativeTarget::macos_arm64());
    let mut parameters = vec![ValueShape::integer(8, 8); 8];
    parameters.extend([
        ValueShape::integer(1, 1),
        ValueShape::integer(4, 2),
        ValueShape::integer(1, 1),
    ]);
    let internal = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: parameters.clone(),
            result: None,
        },
    )
    .unwrap();
    parameters[9] = ValueShape::integer_aggregate(4, 2);
    let inbound = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        policy,
        &CallSignature {
            parameters,
            result: None,
        },
    )
    .unwrap();
    let transport = value_transport(
        &inbound.plan().call.parameters[9],
        &internal.parameters[9],
        0,
    )
    .unwrap();
    assert_eq!(transport.byte_size, 4);
    assert!(matches!(
        transport.source.pieces()[0].location,
        WordLocation::Stack(8)
    ));
    assert!(matches!(
        transport.destination.pieces()[0].location,
        WordLocation::Stack(2)
    ));
}

#[test]
fn stack_aggregate_is_partitioned_without_widening_its_tail() {
    let placement = ValuePlacement {
        shape: ValueShape::integer(13, 1),
        locations: vec![ValueLocation::Stack {
            stack_byte_offset: 32,
            value_byte_offset: 0,
            byte_size: 13,
            alignment: 1,
        }],
    };
    let pieces = value_pieces(&placement, 13).unwrap();
    assert_eq!(
        pieces
            .iter()
            .map(|piece| (piece.value_byte_offset, piece.byte_size))
            .collect::<Vec<_>>(),
        vec![(0, 8), (8, 4), (12, 1)]
    );
}
#[test]
fn missing_or_overlapping_member_does_not_cover_the_value_extent() {
    let mut placement = evaluate_call_plan(
        CallingPolicy::Aapcs64,
        &CallSignature {
            parameters: vec![ValueShape::homogeneous_float_aggregate(8, 2)],
            result: None,
        },
    )
    .unwrap()
    .parameters
    .remove(0);
    placement.locations.pop();
    assert!(matches!(
        value_pieces(&placement, 16).map_err(Error::from),
        Err(Error::UnsupportedValueTransport)
    ));
    placement.locations.push(placement.locations[0]);
    assert!(matches!(
        value_pieces(&placement, 16).map_err(Error::from),
        Err(Error::UnsupportedValueTransport)
    ));
}
