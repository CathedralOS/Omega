// Encodes and decodes `TerminalAccessViewPlan` catalogs and
// `ValidatedPlacement` layouts, re-validating every decoded placement through
// `PlacementSnapshot::validate`.
use crate::CodecError;
use crate::fields::{Field, Flag, Id, Index, List, Optional, Text, U16, U32, U64};
use crate::wire::{Reader, Writer};
use crate::{wire_enum, wire_record};
use access_admission::{PlacementSnapshot, ValidatedPlacement};
use access_vocabulary::{
    AccessExposure, AccessPermissions, AtomicPermissions, BoundaryReach, BoundaryServiceReachId,
    ExternalRead, FieldAccess, ObservationModel, StablePermissions,
};
use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};
use terminal_psi::{
    TerminalAccessFieldPlan, TerminalAccessViewPlan, TerminalAccessor, TerminalAccessorKind,
};

pub fn encode_access_view_catalog(plans: &[TerminalAccessViewPlan]) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    writer.counted("access view plans", plans, encode)?;
    Ok(writer.finish())
}

pub fn encode(writer: &mut Writer, plan: &TerminalAccessViewPlan) -> Result<(), CodecError> {
    ViewPlan::write(writer, plan)
}

pub fn decode(reader: &mut Reader<'_>) -> Result<TerminalAccessViewPlan, CodecError> {
    ViewPlan::read(reader)
}

pub fn encode_placement(
    writer: &mut Writer,
    placement: &ValidatedPlacement,
) -> Result<(), CodecError> {
    ValidatedLayout::write(writer, placement)
}

pub fn decode_placement(reader: &mut Reader<'_>) -> Result<ValidatedPlacement, CodecError> {
    ValidatedLayout::read(reader)
}

wire_record! {
    ViewPlan: TerminalAccessViewPlan {
        carrier: Id,
        schema: Id,
        view_identity: Index,
        policy_identity: Index,
        policy_plan_machine_identity: Index,
        schema_identity: Index,
        placement: ValidatedLayout,
        fields: List<FieldPlan>,
    }
    FieldPlan: TerminalAccessFieldPlan {
        access_slot: U32,
        view_field: Index,
        schema_field: Index,
        accessor: Id,
        operations: List<Accessor>,
    }
    Accessor: TerminalAccessor { boundary: Id, kind: AccessorKind }
    Layout: LayoutPlanReport {
        schema_report_fingerprint: U64,
        size: Optional<U64>,
        align: U64,
        offsets: Optional<List<U64>>,
        entries: List<LayoutEntry>,
    }
    LayoutEntry: LayoutFieldEntryReport {
        field: Text,
        member_identity: Optional<U64>,
        placement: LayoutSlot,
    }
    StableOperations: StablePermissions { read: Flag, take: Flag, write: Flag, swap: Flag }
    Atomics: AtomicPermissions {
        load: Flag,
        store: Flag,
        fetch_add: Flag,
        fetch_sub: Flag,
        fetch_xor: Flag,
        fetch_or: Flag,
        fetch_and: Flag,
        swap: Flag,
        compare_exchange: Flag,
        compare_exchange_once: Flag,
        try_exchange: Flag,
        try_exchange_once: Flag,
    }
}

wire_enum! {
    AccessorKind: TerminalAccessorKind, "accessor operation" { 0 => Read, 1 => Take, 2 => Write, 3 => Swap }
    // Tag 1 is retired and intentionally rejected on decode.
    LayoutSlot: LayoutPlacementReport, "placement layout" {
        0 => At { offset: U64 },
        2 => Bits {
            container: U64,
            container_width: U64,
            destination_lsb: U64,
            source_lsb: U64,
            width: U64,
        },
    }
    Exposure: AccessExposure, "placed access exposure" { 0 => Exported, 1 => BindingPrivate }
    ExternalReadKind: ExternalRead, "placed external read" { 0 => None, 1 => Read, 2 => Take }
    // A validated placement never gives a repeated region atomic observation.
    RegionObservation: ObservationModel, "placed repeated observation" {
        0 => Stable,
        1 => External;
        refuse ObservationModel::Atomic => CodecError::NonCanonicalEncoding,
    }
    // Tag 4 is unused; `Region` uses tag 5 and rejects atomic observation via
    // `RegionObservation` and `RegionPermissions`.
    FieldAccessKind: FieldAccess, "access field access" {
        0 => Inaccessible,
        5 => Region {
            byte_length: U64,
            byte_alignment: U64,
            transfer_width_bits: U16,
            observation: RegionObservation,
            permissions: RegionPermissions,
            exposure: Exposure,
        },
        1 => Stable { transfer_width_bits: U16, operations: StableOperations, exposure: Exposure },
        2 => External {
            transfer_width_bits: U16,
            read: ExternalReadKind,
            write: Flag,
            exposure: Exposure,
        },
        3 => Atomic { transfer_width_bits: U16, operations: Atomics, exposure: Exposure },
    }
}

/// A region carries only ordinary permissions; placement validation refuses
/// atomic ones on a region, so the atomic set is empty on both sides.
struct RegionPermissions;
impl Field<AccessPermissions> for RegionPermissions {
    fn write(writer: &mut Writer, value: &AccessPermissions) -> Result<(), CodecError> {
        if value.atomic.any() {
            return Err(CodecError::NonCanonicalEncoding);
        }
        StableOperations::write(writer, &value.ordinary())
    }
    fn read(reader: &mut Reader<'_>) -> Result<AccessPermissions, CodecError> {
        StableOperations::read(reader).map(Into::into)
    }
}

pub(crate) struct BoundaryReachField;
impl Field<BoundaryReach> for BoundaryReachField {
    fn write(writer: &mut Writer, reach: &BoundaryReach) -> Result<(), CodecError> {
        let services = reach.services();
        writer.len("boundary reach", services.len())?;
        writer.reserve(services.len().saturating_mul(8));
        for service in services {
            writer.u64(service.normalized_identity());
        }
        Ok(())
    }

    fn read(reader: &mut Reader<'_>) -> Result<BoundaryReach, CodecError> {
        let service_count = crate::wire::bounded_count(reader, 8)?;
        let mut services = Vec::new();
        if service_count > 0 {
            let raw_bytes = reader.take(service_count * 8)?;
            services
                .try_reserve_exact(service_count)
                .map_err(|_| CodecError::CollectionTooLong("boundary reach"))?;
            for chunk in raw_bytes.as_chunks::<8>().0 {
                let raw_identity = u64::from_le_bytes(*chunk);
                services.push(
                    BoundaryServiceReachId::from_normalized_identity(raw_identity)
                        .map_err(|error| CodecError::AccessPlan(error.to_string().into()))?,
                );
            }
        }
        Ok(BoundaryReach::from_services(services))
    }
}

/// A placement is decoded through its snapshot so the receiver re-validates it.
pub struct ValidatedLayout;
impl Field<ValidatedPlacement> for ValidatedLayout {
    fn write(writer: &mut Writer, placement: &ValidatedPlacement) -> Result<(), CodecError> {
        let snapshot = placement.snapshot();
        Layout::write(writer, &snapshot.layout)?;
        List::<FieldAccessKind>::write(writer, &snapshot.access)?;
        BoundaryReachField::write(writer, &snapshot.reach)
    }
    fn read(reader: &mut Reader<'_>) -> Result<ValidatedPlacement, CodecError> {
        PlacementSnapshot {
            layout: Layout::read(reader)?,
            access: List::<FieldAccessKind>::read(reader)?,
            reach: BoundaryReachField::read(reader)?,
        }
        .validate()
        .map_err(|error| CodecError::AccessPlan(error.to_string().into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whole_and_fragment_placements_keep_their_wire_tags() {
        use LayoutPlacementReport::{At, Bits};
        for (placement, tag) in [
            (At { offset: 3 }, 0),
            (
                Bits {
                    container: 1,
                    container_width: 8,
                    destination_lsb: 3,
                    source_lsb: 0,
                    width: 2,
                },
                2,
            ),
        ] {
            let mut writer = Writer::default();
            LayoutSlot::write(&mut writer, &placement).unwrap();
            let bytes = writer.finish();
            assert_eq!(bytes[0], tag);
            assert_eq!(
                LayoutSlot::read(&mut Reader::new(&bytes)).unwrap(),
                placement
            );
        }
        assert!(matches!(
            LayoutSlot::read(&mut Reader::new(&[1])),
            Err(CodecError::InvalidTag("placement layout", 1))
        ));
    }

    #[test]
    fn stable_and_region_fields_share_four_independent_permissions() {
        for mask in 0u8..16 {
            let flags = [1, 2, 4, 8].map(|bit| mask & bit != 0);
            let [read, take, write, swap] = flags;
            let operations = StablePermissions {
                read,
                take,
                write,
                swap,
            };
            let permissions = AccessPermissions::from(operations);
            let expected = flags.map(u8::from);
            let mut writer = Writer::default();
            RegionPermissions::write(&mut writer, &permissions).unwrap();
            assert_eq!(writer.finish(), expected);
            assert_eq!(
                RegionPermissions::read(&mut Reader::new(&expected)).unwrap(),
                permissions
            );
            let field = FieldAccess::Stable {
                transfer_width_bits: 32,
                operations,
                exposure: AccessExposure::Exported,
            };
            let mut writer = Writer::default();
            FieldAccessKind::write(&mut writer, &field).unwrap();
            let bytes = writer.finish();
            assert_eq!(
                bytes,
                [
                    1,
                    32,
                    0,
                    expected[0],
                    expected[1],
                    expected[2],
                    expected[3],
                    0
                ]
            );
            assert_eq!(
                FieldAccessKind::read(&mut Reader::new(&bytes)).unwrap(),
                field
            );
        }
        for position in 0..4 {
            let mut invalid = [0; 4];
            invalid[position] = 2;
            assert!(RegionPermissions::read(&mut Reader::new(&invalid)).is_err());
            assert!(StableOperations::read(&mut Reader::new(&invalid)).is_err());
            assert!(StableOperations::read(&mut Reader::new(&invalid[..position])).is_err());
        }
        let mut region = AccessPermissions::default();
        region.atomic.load = true;
        assert!(RegionPermissions::write(&mut Writer::default(), &region).is_err());
    }
}
