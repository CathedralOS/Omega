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

struct StableOperations;
impl Field<StablePermissions> for StableOperations {
    fn write(writer: &mut Writer, value: &StablePermissions) -> Result<(), CodecError> {
        let [reads, writes] = value.stored_flags();
        writer.u8(reads);
        writer.u8(writes);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<StablePermissions, CodecError> {
        StablePermissions::from_stored_flags(reader.u8()?, reader.u8()?)
            .ok_or(CodecError::NonCanonicalEncoding)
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
        writer.boolean(value.read);
        writer.boolean(value.take);
        writer.u8(value.ordinary().stored_flags()[1]);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<AccessPermissions, CodecError> {
        AccessPermissions::from_region_flags(reader.boolean()?, reader.boolean()?, reader.u8()?)
            .ok_or(CodecError::NonCanonicalEncoding)
    }
}

/// A placement is decoded through its snapshot so the receiver re-validates it.
pub struct ValidatedLayout;
impl Field<ValidatedPlacement> for ValidatedLayout {
    fn write(writer: &mut Writer, placement: &ValidatedPlacement) -> Result<(), CodecError> {
        let snapshot = placement.snapshot();
        Layout::write(writer, &snapshot.layout)?;
        List::<FieldAccessKind>::write(writer, &snapshot.access)?;
        let services = snapshot.reach.services();
        writer.len("placement reach", services.len())?;
        writer.reserve(services.len().saturating_mul(8));
        for service in services {
            writer.u64(service.normalized_identity());
        }
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<ValidatedPlacement, CodecError> {
        let layout = Layout::read(reader)?;
        let access = List::<FieldAccessKind>::read(reader)?;
        let service_count = crate::wire::bounded_count(reader, 8)?;
        let mut services = Vec::with_capacity(service_count);
        for _ in 0..service_count {
            services.push(
                BoundaryServiceReachId::from_normalized_identity(reader.u64()?)
                    .map_err(|error| CodecError::AccessPlan(error.to_string()))?,
            );
        }
        PlacementSnapshot {
            layout,
            access,
            reach: BoundaryReach::from_services(services),
        }
        .validate()
        .map_err(|error| CodecError::AccessPlan(error.to_string()))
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
    fn repeated_permissions_preserve_destructive_read_and_identify_stable_swap() {
        for (bits, operations) in [
            ([false, true, false, false], [0, 1, 0]),
            ([true, true, true, true], [1, 1, 3]),
            ([false, false, false, true], [0, 0, 2]),
        ] {
            let [read, take, write, swap] = bits;
            let permissions = AccessPermissions {
                read,
                take,
                write,
                swap,
                ..Default::default()
            };
            let mut writer = Writer::default();
            RegionPermissions::write(&mut writer, &permissions).unwrap();
            assert_eq!(writer.finish(), operations);
            assert_eq!(
                RegionPermissions::read(&mut Reader::new(&operations)).unwrap(),
                permissions
            );
        }
        assert!(RegionPermissions::read(&mut Reader::new(&[1, 1, 4])).is_err());
    }

    #[test]
    fn stable_scalar_permissions_preserve_legacy_bytes_and_roundtrip_all_operations() {
        let mut input = [1, 32, 0, 0, 0, 0];
        for reads in 0..=3 {
            for writes in 0..=3 {
                input[3] = reads;
                input[4] = writes;
                let field = FieldAccessKind::read(&mut Reader::new(&input)).unwrap();
                assert_eq!(
                    field,
                    FieldAccess::Stable {
                        transfer_width_bits: 32,
                        operations: StablePermissions {
                            read: reads & 1 != 0,
                            take: reads & 2 != 0,
                            write: writes & 1 != 0,
                            swap: writes & 2 != 0
                        },
                        exposure: AccessExposure::Exported,
                    }
                );
                let mut writer = Writer::default();
                FieldAccessKind::write(&mut writer, &field).unwrap();
                assert_eq!(writer.finish(), input);
            }
        }
        for position in [3, 4] {
            let mut invalid = input;
            invalid[position] = 4;
            assert!(FieldAccessKind::read(&mut Reader::new(&invalid)).is_err());
        }
    }
}
