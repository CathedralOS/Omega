// Encodes and decodes `StructuralDomainDeclaration`, `ServiceDeclaration`,
// `InstallationReachDependency`, and `StructuralDomainAccessPlan` records.
use crate::access::views::{Atomics, BoundaryReachField, Exposure, ExternalReadKind};
use access_vocabulary::ObservationDemand;

use crate::CodecError;
use crate::fields::{
    ContentProjection, Field, Flag, Id, Ids, Index, List, Nominal, Optional, Proposition,
    wire_enum, wire_record,
};
use crate::wire::{Reader, Writer};
use semantic_vocabulary::DomainSemanticId;
use terminal_psi::{
    ByteSequencePredicate, InstallationReachDependency, ServiceDeclaration,
    StructuralDomainDeclaration, StructuralDomainPredicate, StructuralEstablishmentRoute,
};

wire_record! {
    Domain: StructuralDomainDeclaration {
        id: Id,
        semantic_domain: Id,
        required_memberships: Optional<Ids>,
        complete_predicate_theory: Flag,
        identity: Index,
        carrier: Id,
        subject_identity: Index,
        predicate: Optional<DomainPredicate>,
        byte_predicate: OptionalBytePredicate,
        content_projection: Optional<ContentProjection>,
        establishment_routes: Optional<List<Route>>,
        access_policy: Optional<DomainAccess>,
    }
    DomainPredicate: StructuralDomainPredicate { subject: Id, proposition: Proposition }
    Service: ServiceDeclaration { id: Id, identity: Index, parents: Ids }
    ReachDependency: InstallationReachDependency { requirement_identity: Index, upper_bound: Ids }
}

// Tags 4..=6 preserve wire compatibility with retired route variants.
wire_enum! {
    Route: StructuralEstablishmentRoute, "StructuralEstablishmentRoute" {
        4 => CheckedRequirement { declaration: Nominal, requirement_identity: Index },
        5 => ExactMachine { declaration: Nominal, machine_identity: Index },
        6 => BoundaryRequirement { declaration: Nominal, requirement_identity: Index },
    }
}

type Policy = terminal_psi::StructuralDomainAccessPlan;
type Region = (
    schema_reflection::SchemaNodeHandle,
    Option<Vec<terminal_psi::StructuralPathSegment>>,
);
type Caller = (
    schema_reflection::CallableDescription,
    StructuralEstablishmentRoute,
);
type CallerRuleList = List<(DomainRegion, List<DomainCaller>)>;
type ObservationRuleList = List<(DomainRegion, DomainObservation)>;

wire_enum! {
    Demand: ObservationDemand, "domain observation family" {
        0 => Stable { read: Flag, take: Flag, write: Flag, swap: Flag },
        1 => External { read: ExternalReadKind, write: Flag },
        2 => Atomic(permissions: Atomics),
    }
}

struct DomainRegion;
impl Field<Region> for DomainRegion {
    fn write(writer: &mut Writer, value: &Region) -> Result<(), CodecError> {
        writer.u32(value.0.index() as u32);
        <Optional<crate::fields::Path> as Field<_>>::write(writer, &value.1)
    }
    fn read(reader: &mut Reader<'_>) -> Result<Region, CodecError> {
        Ok((
            schema_reflection::SchemaNodeHandle::from_index(reader.u32()?),
            <Optional<crate::fields::Path> as Field<_>>::read(reader)?,
        ))
    }
}
struct DomainCaller;
impl Field<Caller> for DomainCaller {
    fn write(writer: &mut Writer, value: &Caller) -> Result<(), CodecError> {
        writer.boolean(value.0.0);
        for bytes in &value.0.1 {
            <crate::fields::Bytes as Field<_>>::write(writer, bytes)?;
        }
        Route::write(writer, &value.1)
    }
    fn read(reader: &mut Reader<'_>) -> Result<Caller, CodecError> {
        let required = reader.boolean()?;
        let mut bytes = [Vec::new(), Vec::new(), Vec::new()];
        for value in &mut bytes {
            *value = <crate::fields::Bytes as Field<_>>::read(reader)?;
        }
        Ok(((required, bytes), Route::read(reader)?))
    }
}
type DomainObservation = Optional<(Demand, Exposure)>;

struct DomainAccess;
impl Field<Policy> for DomainAccess {
    fn write(writer: &mut Writer, value: &Policy) -> Result<(), CodecError> {
        <crate::fields::Bytes as Field<_>>::write(writer, &value.schema.runtime_image())?;
        <Optional<List<DomainCaller>> as Field<_>>::write(writer, &value.issuance)?;
        CallerRuleList::write(writer, &value.readers)?;
        CallerRuleList::write(writer, &value.writers)?;
        <List<List<DomainCaller>> as Field<_>>::write(writer, &value.consumers)?;
        <Optional<DomainCaller> as Field<_>>::write(writer, &value.auto_cleanup)?;
        ObservationRuleList::write(writer, &value.observations)?;
        BoundaryReachField::write(writer, &value.reach)
    }
    fn read(reader: &mut Reader<'_>) -> Result<Policy, CodecError> {
        let image_len = crate::wire::bounded_count(reader, 1)?;
        let image = reader.take(image_len)?;
        let schema = schema_reflection::SemanticSchemaGraph::from_runtime_image(image)
            .map_err(|error| CodecError::AccessPlan(error.into()))?;
        Ok(access_admission::AccessPlan {
            schema,
            issuance: <Optional<List<DomainCaller>> as Field<_>>::read(reader)?,
            readers: CallerRuleList::read(reader)?,
            writers: CallerRuleList::read(reader)?,
            consumers: <List<List<DomainCaller>> as Field<_>>::read(reader)?,
            auto_cleanup: <Optional<DomainCaller> as Field<_>>::read(reader)?,
            observations: ObservationRuleList::read(reader)?,
            reach: BoundaryReachField::read(reader)?,
        })
    }
}

// Encodes `None` as 0 and each single predicate as its distinct `mask_bit()`
// power-of-two tag (1/2/4/8), failing closed on any other byte.
struct OptionalBytePredicate;
impl Field<Option<ByteSequencePredicate>> for OptionalBytePredicate {
    fn write(writer: &mut Writer, value: &Option<ByteSequencePredicate>) -> Result<(), CodecError> {
        writer.u8(value.map_or(0, |predicate| predicate.mask_bit()));
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<Option<ByteSequencePredicate>, CodecError> {
        Ok(match reader.u8()? {
            0 => None,
            1 => Some(ByteSequencePredicate::ValidUtf8),
            2 => Some(ByteSequencePredicate::NoNul),
            4 => Some(ByteSequencePredicate::AsciiOnly),
            8 => Some(ByteSequencePredicate::NonEmpty),
            tag => return Err(CodecError::InvalidTag("ByteSequencePredicate", tag)),
        })
    }
}

pub fn encode_required_memberships(
    writer: &mut Writer,
    required: &Option<Vec<DomainSemanticId>>,
) -> Result<(), CodecError> {
    Optional::<Ids>::write(writer, required)
}

pub fn decode_required_memberships(
    reader: &mut Reader<'_>,
) -> Result<Option<Vec<DomainSemanticId>>, CodecError> {
    Optional::<Ids>::read(reader)
}

pub fn encode_establishment_routes(
    writer: &mut Writer,
    routes: &Option<Vec<StructuralEstablishmentRoute>>,
) -> Result<(), CodecError> {
    Optional::<List<Route>>::write(writer, routes)
}

pub fn decode_establishment_routes(
    reader: &mut Reader<'_>,
) -> Result<Option<Vec<StructuralEstablishmentRoute>>, CodecError> {
    Optional::<List<Route>>::read(reader)
}

pub fn encode_access_policy(
    writer: &mut Writer,
    policy: &Option<terminal_psi::StructuralDomainAccessPlan>,
) -> Result<(), CodecError> {
    Optional::<DomainAccess>::write(writer, policy)
}

pub fn decode_access_policy(
    reader: &mut Reader<'_>,
) -> Result<Option<terminal_psi::StructuralDomainAccessPlan>, CodecError> {
    Optional::<DomainAccess>::read(reader)
}

/// The complete domain declaration has one encoding for artifact transport
/// and downstream identity checks. Omitting a rule from an identity would let
/// a changed permission reuse an earlier checked optimization unit.
pub fn encode_structural_domain_declaration(
    declaration: &terminal_psi::StructuralDomainDeclaration,
) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    Domain::write(&mut writer, declaration)?;
    Ok(writer.finish())
}

#[cfg(test)]
mod observation_tests {
    use super::*;
    use access_vocabulary::AccessExposure;

    #[test]
    fn stable_operations_round_trip_independently_in_psi() {
        for mask in 0u8..16 {
            let observation = Some((
                ObservationDemand::Stable {
                    read: mask & 1 != 0,
                    take: mask & 2 != 0,
                    write: mask & 4 != 0,
                    swap: mask & 8 != 0,
                },
                AccessExposure::BindingPrivate,
            ));
            let mut writer = Writer::default();
            DomainObservation::write(&mut writer, &observation).unwrap();
            let bytes = writer.finish();
            assert_eq!(
                bytes,
                [
                    1,
                    0,
                    mask & 1,
                    mask >> 1 & 1,
                    mask >> 2 & 1,
                    mask >> 3 & 1,
                    1
                ]
            );
            assert_eq!(
                <DomainObservation as Field<Option<_>>>::read(&mut Reader::new(&bytes)).unwrap(),
                observation
            );
        }
    }

    #[test]
    fn observation_payloads_are_family_specific_and_canonical() {
        use access_vocabulary::{AtomicPermissions, ExternalRead};
        for (demand, expected) in [
            (
                ObservationDemand::External {
                    read: ExternalRead::Take,
                    write: true,
                },
                vec![1, 1, 2, 1, 0],
            ),
            (
                ObservationDemand::Atomic(AtomicPermissions {
                    swap: true,
                    ..Default::default()
                }),
                vec![1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
            ),
        ] {
            let row = Some((demand, AccessExposure::Exported));
            let mut writer = Writer::default();
            DomainObservation::write(&mut writer, &row).unwrap();
            assert_eq!(writer.finish(), expected);
            assert_eq!(
                <DomainObservation as Field<Option<_>>>::read(&mut Reader::new(&expected)).unwrap(),
                row
            );
            for len in 0..expected.len() {
                assert!(
                    <DomainObservation as Field<Option<_>>>::read(&mut Reader::new(
                        &expected[..len]
                    ))
                    .is_err()
                );
            }
        }
        for invalid in [
            &[1, 3, 0, 0, 0, 0, 0][..],
            &[1, 0, 1, 1, 1, 2, 0],
            &[1, 1, 3, 1, 0],
            &[1, 1, 1, 0, 2],
        ] {
            assert!(
                <DomainObservation as Field<Option<_>>>::read(&mut Reader::new(invalid)).is_err()
            );
        }
    }
}
