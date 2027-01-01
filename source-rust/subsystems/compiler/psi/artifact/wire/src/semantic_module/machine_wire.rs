// Wire encoder and decoder for `TerminalMachine`, `ValueDeclaration`, call formations, and natural-cycle `TerminalRankedScc` tuples.

pub(crate) use psi_callable_encoding::signatures::Claim;

#[cfg(test)]
mod tests {
    use super::super::entry_tests::{
        assert_module_round_trip, identity_table, plain_structural_parameter,
        plain_structural_type, plain_value, u32_type, unit_machine,
    };
    use super::super::module_wire::encode_raw;
    use crate::{decode_module, semantic_fingerprint};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, MachineId, PlaceId, StructuralPlaceKind, StructuralTypeId,
        ValueId,
    };
    use terminal_psi::{
        BoundaryParameterKind::{Scalar, Structural},
        StructuralAccess, StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeShape,
        TerminalIdentityIndex, TerminalModule,
    };

    #[test]
    fn shared_machine_declaration_is_exact_and_required_only_for_equal_rows() {
        use super::super::contract_wire::Contract;
        use crate::{CodecError, Reader, Writer};
        let machine = unit_machine(MachineId::new(1).unwrap());
        let declaration = machine.contract.declaration.as_ref().unwrap();
        let mut other = declaration.clone();
        other.contract[0] ^= 1;
        let encode = |shared| {
            let mut writer = Writer::default();
            Contract::write_with_declaration(&mut writer, &machine.contract, shared).unwrap();
            writer.finish()
        };
        let shared = encode(Some(declaration));
        let inline = encode(None);
        assert_eq!(inline, encode(Some(&other)));
        assert_eq!(
            inline.len() - shared.len(),
            59 + declaration.parameter_types.len() * 4
        );
        let read =
            |bytes: &[u8], row| Contract::read_with_declaration(&mut Reader::new(bytes), row);
        assert_eq!(read(&shared, Some(declaration)).unwrap(), machine.contract);
        assert_eq!(read(&inline, Some(&other)).unwrap(), machine.contract);
        assert!(matches!(
            read(&shared, None),
            Err(CodecError::NonCanonicalEncoding)
        ));
        assert!(matches!(
            read(&inline, Some(declaration)),
            Err(CodecError::NonCanonicalEncoding)
        ));
    }

    fn module() -> TerminalModule {
        let identity = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(identity);
        module.identities = identity_table(4);
        let mut machine = unit_machine(identity);
        machine.declaration.as_mut().unwrap().parameter_types = vec![TerminalIdentityIndex(3); 4];
        let scalar_type = u32_type();
        machine.parameters = vec![plain_value(1, scalar_type), plain_value(2, scalar_type)];
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        machine
            .structural_parameters
            .push(plain_structural_parameter(
                place,
                0,
                structural_type,
                StructuralAccess::SharedBorrow,
            ));
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        module.types.structural_types.push(plain_structural_type(
            1,
            3,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        ));
        module.layouts.native_layouts.insert(
            structural_type,
            TerminalIdentityIndex(3),
            TerminalIdentityIndex::ABSENT,
            TerminalIdentityIndex::ABSENT,
            [],
            [],
        );
        machine.parameter_order = vec![Scalar, Structural, Scalar];
        module.machines.push(machine);
        module
    }

    #[test]
    fn machine_parameter_order_round_trip_and_bind_identity() {
        let original = module();
        let bytes = assert_module_round_trip(&original);
        let decoded = decode_module(&bytes).unwrap();
        assert_eq!(
            decoded.machines[0].runtime_parameter_formals().unwrap(),
            [0, 2, 1]
        );
        let mut different = original.clone();
        different.machines[0].parameter_order = vec![Structural, Scalar, Scalar];
        assert_eq!(
            different.machines[0].runtime_parameter_formals().unwrap(),
            [1, 2, 0]
        );
        assert_ne!(
            semantic_fingerprint(&original).unwrap(),
            semantic_fingerprint(&different).unwrap()
        );
        assert_module_round_trip(&different);
    }

    #[test]
    fn machine_parameter_order_rejects_missing_extra_and_wrong_lane() {
        for order in [
            vec![],
            vec![Scalar, Structural],
            vec![Scalar; 3],
            vec![Scalar, Structural, Structural],
            vec![Scalar, Structural, Scalar, Scalar],
        ] {
            let mut invalid = module();
            invalid.machines[0].parameter_order = order;
            assert!(invalid.machines[0].validate_parameter_order().is_err());
            assert!(decode_module(&encode_raw(&invalid).unwrap()).is_err());
        }
    }

    #[test]
    fn machine_parameter_order_has_no_erased_formal_lane() {
        let original = module();
        assert_eq!(
            original.machines[0]
                .declaration
                .as_ref()
                .unwrap()
                .parameter_types
                .len(),
            4
        );
        assert_eq!(original.machines[0].parameter_order.len(), 3);
        assert_eq!(
            original.machines[0].runtime_parameter_formals().unwrap(),
            [0, 2, 1]
        );
    }

    fn rank_tuple_fixture() -> terminal_psi::TerminalRankedScc {
        use terminal_psi::{
            TerminalBlockNaturalRank, TerminalIntegerRankValue, TerminalNaturalCycle,
            TerminalNaturalRankComparison, TerminalNaturalRankEdge, TerminalRankedScc,
        };
        let narrow = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let wide = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let value = |integer_type, identity| TerminalIntegerRankValue {
            integer_type,
            value: ValueId::new(identity).unwrap(),
        };
        let mut observations = arena::Arena::new();
        observations.insert(value(wide, 999));
        let header = observations.insert_many([value(narrow, 1), value(wide, 2)]);
        let arrival = observations.insert_many([value(narrow, 3), value(wide, 4)]);
        let block = semantic_vocabulary::BlockId::new(1).unwrap();
        TerminalRankedScc::Natural(vec![TerminalNaturalCycle {
            observations,
            ranks: vec![TerminalBlockNaturalRank {
                block,
                values: header,
            }],
            edges: vec![TerminalNaturalRankEdge {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                source: block,
                target: block,
                successor_ranks: arrival,
                comparison: TerminalNaturalRankComparison::Strict,
            }],
        }])
    }

    #[test]
    fn rank_tuple_wire_retains_order_types_and_ssa_values_without_arena_coordinates() {
        let original = rank_tuple_fixture();
        let mut writer = super::Writer::default();
        super::encode_ranked_scc(&mut writer, Some(&original)).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 3);
        assert_eq!(
            super::decode_ranked_scc(&mut super::Reader::new(&bytes)).unwrap(),
            Some(original)
        );
        assert_eq!(
            super::decode_ranked_scc(&mut super::Reader::new(&[2])),
            Err(crate::CodecError::InvalidTag("TerminalRankedScc", 2))
        );
    }

    #[test]
    fn rank_tuple_wire_rejects_a_dropped_successor_suffix() {
        let mut original = rank_tuple_fixture();
        let terminal_psi::TerminalRankedScc::Natural(components) = &mut original else {
            panic!("expected natural ranking fixture");
        };
        let component = &mut components[0];
        let first = component
            .rank_values(component.edges[0].successor_ranks)
            .unwrap()[0];
        component.edges[0].successor_ranks = component.observations.insert_many([first]);
        assert_eq!(
            super::encode_ranked_scc(&mut super::Writer::default(), Some(&original)),
            Err(crate::CodecError::MalformedRanking(
                "incomplete or differently typed rank tuple"
            ))
        );

        let wide = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let block = semantic_vocabulary::BlockId::new(1).unwrap();
        let mut writer = super::Writer::default();
        writer.u8(3);
        writer.len("components", 1).unwrap();
        writer.len("blocks", 1).unwrap();
        writer.id(block);
        writer.len("rank", 2).unwrap();
        for identity in [1, 2] {
            super::encode_integer_type(&mut writer, wide).unwrap();
            writer.id(ValueId::new(identity).unwrap());
        }
        writer.len("edges", 1).unwrap();
        writer.id(semantic_vocabulary::EdgeId::new(1).unwrap());
        writer.id(block);
        writer.id(block);
        writer.len("successor", 1).unwrap();
        super::encode_integer_type(&mut writer, wide).unwrap();
        writer.id(ValueId::new(3).unwrap());
        writer.u8(2);
        let bytes = writer.finish();
        assert_eq!(
            super::decode_ranked_scc(&mut super::Reader::new(&bytes)),
            Err(crate::CodecError::MalformedRanking(
                "incomplete or differently typed rank tuple"
            ))
        );
    }

    #[test]
    fn rank_tuple_wire_rejects_reordered_differently_typed_components() {
        let mut original = rank_tuple_fixture();
        let terminal_psi::TerminalRankedScc::Natural(components) = &mut original else {
            panic!("expected natural ranking fixture");
        };
        let component = &mut components[0];
        let mut values = component
            .rank_values(component.edges[0].successor_ranks)
            .unwrap()
            .to_vec();
        values.swap(0, 1);
        component.edges[0].successor_ranks = component.observations.insert_many(values);
        assert_eq!(
            super::encode_ranked_scc(&mut super::Writer::default(), Some(&original)),
            Err(crate::CodecError::MalformedRanking(
                "incomplete or differently typed rank tuple"
            ))
        );
    }

    #[test]
    fn synchronization_retry_wire_round_trips_and_rejects_empty_rosters() {
        use terminal_psi::{
            TerminalRankedScc, TerminalSynchronizationRetryCycle, TerminalSynchronizationRetryEdge,
            TerminalSynchronizationRetryKind,
        };
        let block = semantic_vocabulary::BlockId::new(1).unwrap();
        let original =
            TerminalRankedScc::SynchronizationRetry(vec![TerminalSynchronizationRetryCycle {
                blocks: vec![block],
                edges: vec![
                    TerminalSynchronizationRetryEdge {
                        edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        source: block,
                        target: block,
                        kind: TerminalSynchronizationRetryKind::ParkedWait,
                    },
                    TerminalSynchronizationRetryEdge {
                        edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                        source: block,
                        target: block,
                        kind: TerminalSynchronizationRetryKind::CompareExchangeContention,
                    },
                ],
            }]);
        let mut writer = super::Writer::default();
        super::encode_ranked_scc(&mut writer, Some(&original)).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 4);
        assert_eq!(
            super::decode_ranked_scc(&mut super::Reader::new(&bytes)).unwrap(),
            Some(original)
        );
        let empty = TerminalRankedScc::SynchronizationRetry(Vec::new());
        assert_eq!(
            super::encode_ranked_scc(&mut super::Writer::default(), Some(&empty)),
            Err(crate::CodecError::MalformedRanking(
                "empty synchronization retry component roster"
            ))
        );
    }
}

use terminal_psi::{
    LoanCompletion, RegisterTargetApplicability, StructuralPlaceDeclaration,
    TerminalBlockNaturalRank, TerminalIntegerRankValue, TerminalMachine, TerminalNaturalCycle,
    TerminalNaturalRankComparison, TerminalNaturalRankEdge, TerminalRankedScc,
    TerminalSynchronizationRetryCycle, TerminalSynchronizationRetryEdge,
    TerminalSynchronizationRetryKind, ValueDeclaration,
};

use super::CodecError;
#[cfg(test)]
use super::scalar_wire::encode_integer_type;
use super::scalar_wire::{decode_scalar_type, encode_scalar_type};
use super::structural_place_wire::{decode_structural_place_kind, encode_structural_place_kind};
use super::wire::{Reader, Writer};
use super::wire_fields::{
    ClaimBinding, Field, Id, List, Multiplicity, OptionalId, Path, delegated_fields, wire_enum,
    wire_record,
};
use crate::semantic_module::wire::bounded_count;

use super::wire_fields::Flag;
use language_core::OperationalModality;
use terminal_psi::{CallAcknowledgement, CallFormation, CallOrigin, CallSite};
// @Volatile: wire tags for call sites, call origins, rank comparisons, and
// operational modalities must stay in sync with `encoding.md`.
wire_enum! {
    CallSiteRow: CallSite, "CallSite" {
        0 => Operation(operation: Id),
        1 => Edge(edge: Id),
    }
    CallOriginRow: CallOrigin, "CallOrigin" {
        0 => Authored,
        1 => CompilerGenerated,
    }
    RankComparison: TerminalNaturalRankComparison, "TerminalNaturalRankComparison" {
        1 => Preserving,
        2 => Strict,
    }
    OperationalModalityRow: OperationalModality, "OperationalModality" {
        0 => Never,
        1 => May,
        2 => Must,
    }
    SyncRetryKind: TerminalSynchronizationRetryKind, "TerminalSynchronizationRetryKind" {
        1 => ControlFlow,
        2 => ParkedWait,
        3 => CompareExchangeContention,
    }
}
// Digest encoding remains interleaved and independent of the artifact's scope.
wire_record! {
    Machine: TerminalMachine {
        id: Id,
        assembly_target_requirement: AssemblyTarget,
        assembly_verbatim: Flag,
        attachment: OptionalId,
        ranked_scc: RankedScc,
        structural_places: crate::columns::RangeField<Place>,
        block_entry_claims: crate::columns::RangeField<Claim>,
        call_formations: crate::columns::RangeField<CallFormationRow>,
        loan_completions: crate::columns::RangeField<LoanCompletionRow>,
        content_identity_reshuffles: crate::columns::RangeField<super::content_wire::Reshuffle>,
        content_partition_compositions: crate::columns::RangeField<super::content_wire::PartitionComposition>,
        entry: Id,
        blocks: crate::columns::RangeField<BlockRow>,
        contract: super::contract_wire::Contract,
    }
}

type SharedDeclaration<'scope> = Option<&'scope terminal_psi::CheckedMachineDeclaration>;

fn write_machine_parent_fields(
    writer: &mut Writer,
    machine: &TerminalMachine,
    blocks_len: usize,
    shared: SharedDeclaration<'_>,
) -> Result<(), CodecError> {
    Id::write(writer, &machine.id)?;
    AssemblyTarget::write(writer, &machine.assembly_target_requirement)?;
    Flag::write(writer, &machine.assembly_verbatim)?;
    OptionalId::write(writer, &machine.attachment)?;
    RankedScc::write(writer, &machine.ranked_scc)?;
    crate::columns::RangeField::<Place>::write(writer, &machine.structural_places)?;
    crate::columns::RangeField::<Claim>::write(writer, &machine.block_entry_claims)?;
    crate::columns::RangeField::<CallFormationRow>::write(writer, &machine.call_formations)?;
    crate::columns::RangeField::<LoanCompletionRow>::write(writer, &machine.loan_completions)?;
    crate::columns::RangeField::<super::content_wire::Reshuffle>::write(
        writer,
        &machine.content_identity_reshuffles,
    )?;
    crate::columns::RangeField::<super::content_wire::PartitionComposition>::write(
        writer,
        &machine.content_partition_compositions,
    )?;
    Id::write(writer, &machine.entry)?;
    writer.len("blocks", blocks_len)?;
    super::contract_wire::Contract::write_with_declaration(writer, &machine.contract, shared)
}

/// Encodes one machine row into `MACHINES` and its body directly from a packed
/// `WaveBodySlab` into `BLOCKS` and `OPERATIONS` without materializing `Vec<Block>`.
pub(crate) fn write_machine_row_from_slab(
    tables: &mut crate::columns::Tables<Writer>,
    machine: &TerminalMachine,
    shared: SharedDeclaration<'_>,
    body: (
        &terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    ),
) -> Result<(), CodecError> {
    write_machine_parent(tables, machine, body.1.blocks_len as usize, shared)?;
    crate::EncodedPsiTables::write_body_rows_to_tables(tables, body.0, body.1)
}

fn write_machine_parent(
    tables: &mut crate::columns::Tables<Writer>,
    machine: &TerminalMachine,
    blocks_len: usize,
    shared: SharedDeclaration<'_>,
) -> Result<(), CodecError> {
    let mut measure_parent = Writer::measuring();
    write_machine_parent_fields(&mut measure_parent, machine, blocks_len, shared)?;
    let parent_widths = measure_parent.finish_measured_widths();

    let writer = &mut tables[crate::columns::MACHINES];
    parent_widths.write_directory(writer);
    writer.set_id_widths(parent_widths);
    let parent_result = write_machine_parent_fields(writer, machine, blocks_len, shared);
    writer.clear_id_widths();
    parent_result
}

/// Decodes one machine row from `MACHINES` and appends its block/operation rows
/// directly into `builder` without allocating `Vec<Block>`.
pub(crate) fn read_machine_row_into_slab(
    tables: &mut crate::columns::Tables<Reader<'_>>,
    shared: SharedDeclaration<'_>,
    builder: &mut terminal_psi::machines::body_slab::WaveBodyBuilder,
) -> Result<
    (
        TerminalMachine,
        terminal_psi::machines::body_slab::MachineBodySpan,
    ),
    CodecError,
> {
    let (machine, count) = read_machine_parent(tables, shared)?;
    let span = crate::EncodedPsiTables::read_body_rows_from_tables(tables, count, builder)?;
    Ok((machine, span))
}

fn read_machine_parent(
    tables: &mut crate::columns::Tables<Reader<'_>>,
    shared: SharedDeclaration<'_>,
) -> Result<(TerminalMachine, usize), CodecError> {
    let reader = &mut tables[crate::columns::MACHINES];
    reader.open_id_widths()?;
    let id = Id::read(reader)?;
    let assembly_target_requirement = AssemblyTarget::read(reader)?;
    let assembly_verbatim = Flag::read(reader)?;
    let attachment = OptionalId::read(reader)?;
    let ranked_scc = RankedScc::read(reader)?;
    let structural_places = crate::columns::RangeField::<Place>::read(reader)?;
    let block_entry_claims = crate::columns::RangeField::<Claim>::read(reader)?;
    let call_formations = crate::columns::RangeField::<CallFormationRow>::read(reader)?;
    let loan_completions = crate::columns::RangeField::<LoanCompletionRow>::read(reader)?;
    let content_identity_reshuffles =
        crate::columns::RangeField::<super::content_wire::Reshuffle>::read(reader)?;
    let content_partition_compositions =
        crate::columns::RangeField::<super::content_wire::PartitionComposition>::read(reader)?;
    let entry = Id::read(reader)?;
    let count = reader.count()? as usize;
    let contract = super::contract_wire::Contract::read_with_declaration(reader, shared)?;
    reader.finish_id_widths()?;
    Ok((
        TerminalMachine {
            id,
            assembly_target_requirement,
            assembly_verbatim,
            attachment,
            ranked_scc,
            structural_places,
            block_entry_claims,
            call_formations,
            loan_completions,
            content_identity_reshuffles,
            content_partition_compositions,
            entry,
            blocks: terminal_psi::SlabRange::default(),
            contract,
        },
        count,
    ))
}

pub(crate) fn write_machine_row(
    tables: &mut crate::columns::Tables<Writer>,
    machine: &TerminalMachine,
    shared: SharedDeclaration<'_>,
) -> Result<(), CodecError> {
    use crate::block_wire::id_widths::BodyColumns;
    write_machine_parent(tables, machine, machine.blocks.len(), shared)?;
    let widths = BodyColumns::measure_blocks(&machine.blocks)?;
    let mut projections = BodyColumns::start_write(tables, widths);
    let result = machine
        .blocks
        .iter()
        .try_for_each(|block| crate::block_wire::write_block_row(tables, block, &mut projections));
    BodyColumns::end_write(tables);
    result
}

pub(crate) fn read_machine_row(
    tables: &mut crate::columns::Tables<Reader<'_>>,
    shared: SharedDeclaration<'_>,
) -> Result<TerminalMachine, CodecError> {
    let (mut machine, count) = read_machine_parent(tables, shared)?;
    let mut projections = crate::block_wire::id_widths::BodyColumns::open_tables(tables)?;
    machine.blocks = crate::columns::rows(tables, crate::columns::BLOCKS, count, |tables| {
        crate::block_wire::read_block_row(tables, &mut projections)
    })?
    .into();
    projections.finish_tables(tables)?;
    Ok(machine)
}

wire_record! {
    CallAcknowledgementRow: CallAcknowledgement {
        origin: CallOriginRow,
        suspend_modality: OperationalModalityRow,
        block_modality: OperationalModalityRow,
        suspension_position: Flag,
    }
    CallFormationRow: CallFormation {
        site: CallSiteRow,
        acknowledgement: CallAcknowledgementRow,
        tail_callee: OptionalId,
    }
    Place: StructuralPlaceDeclaration { id: Id, kind: PlaceKind }
    LoanCompletionRow: LoanCompletion {
        operation: Id,
        place: Id,
        path: Path,
        multiplicity: Multiplicity,
        claims: List<ClaimBinding>,
    }
    RankValue: TerminalIntegerRankValue {
        integer_type: super::wire_fields::IntegerTypeField,
        value: Id,
    }
}

delegated_fields! {
    BlockRow: terminal_psi::Block => super::block_wire::encode_block, super::block_wire::decode_block;
}

struct PlaceKind;
impl Field<semantic_vocabulary::StructuralPlaceKind> for PlaceKind {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::StructuralPlaceKind,
    ) -> Result<(), CodecError> {
        encode_structural_place_kind(writer, *value);
        Ok(())
    }
    fn read(
        reader: &mut Reader<'_>,
    ) -> Result<semantic_vocabulary::StructuralPlaceKind, CodecError> {
        decode_structural_place_kind(reader)
    }
}

struct AssemblyTarget;
impl Field<RegisterTargetApplicability> for AssemblyTarget {
    fn write(writer: &mut Writer, value: &RegisterTargetApplicability) -> Result<(), CodecError> {
        writer.u8(match value {
            RegisterTargetApplicability::Any => 0,
            RegisterTargetApplicability::X86_64 => 1,
            RegisterTargetApplicability::Aarch64 => 2,
        });
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<RegisterTargetApplicability, CodecError> {
        Ok(match reader.u8()? {
            0 => RegisterTargetApplicability::Any,
            1 => RegisterTargetApplicability::X86_64,
            2 => RegisterTargetApplicability::Aarch64,
            _ => {
                return crate::codec_error::malformed(
                    "unknown machine assembly target requirement",
                );
            }
        })
    }
}

struct RankedScc;
impl Field<Option<TerminalRankedScc>> for RankedScc {
    fn write(writer: &mut Writer, value: &Option<TerminalRankedScc>) -> Result<(), CodecError> {
        encode_ranked_scc(writer, value.as_ref())
    }
    fn read(reader: &mut Reader<'_>) -> Result<Option<TerminalRankedScc>, CodecError> {
        decode_ranked_scc(reader)
    }
}

pub(crate) fn encode_machine(
    writer: &mut Writer,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    Machine::write(writer, machine)
}

/// Writes what a caller may rely on without reading the body: the machine's identity, target
/// requirement, owner type and complete contract row.
pub(crate) fn encode_machine_header(
    writer: &mut Writer,
    machine: &TerminalMachine,
) -> Result<(), CodecError> {
    Id::write(writer, &machine.id)?;
    AssemblyTarget::write(writer, &machine.assembly_target_requirement)?;
    Flag::write(writer, &machine.assembly_verbatim)?;
    OptionalId::write(writer, &machine.attachment)?;
    super::contract_wire::Contract::write(writer, &machine.contract)
}

fn encode_for_digest(
    buffer: &mut Vec<u8>,
    encode: impl FnOnce(&mut Writer) -> Result<(), CodecError>,
) -> Result<(), CodecError> {
    let mut writer = Writer::proof_ledger_digest_with_bytes(std::mem::take(buffer));
    let result = encode(&mut writer);
    *buffer = writer.finish();
    result
}

/// Binary wire encoding of a `TerminalMachine` for proof-ledger content
/// digesting (reuses `buffer` across machines without cloning the machine).
pub fn encode_machine_for_digest(
    machine: &TerminalMachine,
    buffer: &mut Vec<u8>,
) -> Result<(), CodecError> {
    encode_for_digest(buffer, |writer| encode_machine(writer, machine))
}

/// Binary wire encoding of a `TerminalMachine`'s ABI header for proof-ledger
/// hashing without cloning the machine.
pub fn encode_machine_header_for_digest(
    machine: &TerminalMachine,
    buffer: &mut Vec<u8>,
) -> Result<(), CodecError> {
    encode_for_digest(buffer, |writer| encode_machine_header(writer, machine))
}

pub(crate) fn encode_declaration(
    writer: &mut Writer,
    declaration: ValueDeclaration,
) -> Result<(), CodecError> {
    writer.id(declaration.id);
    encode_scalar_type(writer, declaration.scalar_type)?;
    writer.qualification_set(declaration.qualifications);
    psi_declaration_encoding::declarations::results::encode_scalar_secrecy(
        writer,
        declaration.secrecy,
    );
    Ok(())
}

pub(crate) fn decode_declaration(reader: &mut Reader<'_>) -> Result<ValueDeclaration, CodecError> {
    Ok(ValueDeclaration {
        id: reader.id("ValueId")?,
        scalar_type: decode_scalar_type(reader)?,
        qualifications: reader.qualification_set()?,
        secrecy: psi_declaration_encoding::declarations::results::decode_scalar_secrecy(reader)?,
    })
}

fn read_counted_vec<T>(
    reader: &mut Reader<'_>,
    min_item_bytes: usize,
    empty_error: Option<&'static str>,
    mut read_item: impl FnMut(&mut Reader<'_>) -> Result<T, CodecError>,
) -> Result<Vec<T>, CodecError> {
    let count = bounded_count(reader, min_item_bytes)?;
    if count == 0 {
        if let Some(message) = empty_error {
            return Err(CodecError::MalformedRanking(message));
        }
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    items
        .try_reserve_exact(count)
        .map_err(|_| CodecError::CollectionTooLong("counted list"))?;
    for _ in 0..count {
        items.push(read_item(reader)?);
    }
    Ok(items)
}

// @Volatile: `TerminalRankedScc` tag 0 is `None`, tag 3 is natural rank tuples,
// tag 4 is synchronization-retry cycles; retired tag 2 must remain rejected.
fn encode_ranked_scc(
    writer: &mut Writer,
    ranked_scc: Option<&TerminalRankedScc>,
) -> Result<(), CodecError> {
    match ranked_scc {
        None => {
            writer.u8(0);
            Ok(())
        }
        Some(TerminalRankedScc::Natural(components)) => {
            if components.is_empty() {
                return Err(CodecError::MalformedRanking(
                    "empty ranked component roster",
                ));
            }
            // Validate all components before emitting tag 3 so malformed rankings fail
            // fast without writing partial bytes.
            for component in components {
                if component.ranks.is_empty() {
                    return Err(CodecError::MalformedRanking("empty cyclic rank roster"));
                }
                if component
                    .ranks
                    .iter()
                    .any(|rank| component.rank_values(rank.values).is_none())
                    || component
                        .edges
                        .iter()
                        .any(|edge| component.rank_values(edge.successor_ranks).is_none())
                {
                    return Err(CodecError::MalformedRanking(
                        "incomplete or differently typed rank tuple",
                    ));
                }
            }
            writer.u8(3);
            writer.len("integer cycle components", components.len())?;
            for component in components {
                writer.len("integer block ranks", component.ranks.len())?;
                for rank in &component.ranks {
                    writer.id(rank.block);
                    encode_rank_values(writer, component, rank.values)?;
                }
                writer.len("integer rank edges", component.edges.len())?;
                for edge in &component.edges {
                    writer.id(edge.edge);
                    writer.id(edge.source);
                    writer.id(edge.target);
                    encode_rank_values(writer, component, edge.successor_ranks)?;
                    RankComparison::write(writer, &edge.comparison)?;
                }
            }
            Ok(())
        }
        Some(TerminalRankedScc::SynchronizationRetry(components)) => {
            if components.is_empty() {
                return Err(CodecError::MalformedRanking(
                    "empty synchronization retry component roster",
                ));
            }
            if components
                .iter()
                .any(|component| component.blocks.is_empty() || component.edges.is_empty())
            {
                return Err(CodecError::MalformedRanking(
                    "empty synchronization retry cycle blocks or edges",
                ));
            }
            writer.u8(4);
            writer.len("synchronization retry components", components.len())?;
            for component in components {
                writer.ids("synchronization retry blocks", &component.blocks)?;
                writer.len("synchronization retry edges", component.edges.len())?;
                for edge in &component.edges {
                    writer.id(edge.edge);
                    writer.id(edge.source);
                    writer.id(edge.target);
                    SyncRetryKind::write(writer, &edge.kind)?;
                }
            }
            Ok(())
        }
    }
}

pub(crate) fn decode_ranked_scc(
    reader: &mut Reader<'_>,
) -> Result<Option<TerminalRankedScc>, CodecError> {
    match reader.u8()? {
        0 => Ok(None),
        3 => {
            let components =
                read_counted_vec(reader, 8, Some("empty ranked component roster"), |reader| {
                    let mut observations = arena::Arena::new();
                    let ranks = read_counted_vec(reader, 12, None, |reader| {
                        Ok(TerminalBlockNaturalRank {
                            block: Id::read(reader)?,
                            values: decode_rank_values(reader, &mut observations)?,
                        })
                    })?;
                    let edges = read_counted_vec(reader, 29, None, |reader| {
                        Ok(TerminalNaturalRankEdge {
                            edge: Id::read(reader)?,
                            source: Id::read(reader)?,
                            target: Id::read(reader)?,
                            successor_ranks: decode_rank_values(reader, &mut observations)?,
                            comparison: RankComparison::read(reader)?,
                        })
                    })?;
                    let component = TerminalNaturalCycle {
                        observations,
                        ranks,
                        edges,
                    };
                    if component.ranks.is_empty()
                        || component
                            .ranks
                            .iter()
                            .any(|rank_row| component.rank_values(rank_row.values).is_none())
                        || component
                            .edges
                            .iter()
                            .any(|edge| component.rank_values(edge.successor_ranks).is_none())
                    {
                        return Err(CodecError::MalformedRanking(
                            "incomplete or differently typed rank tuple",
                        ));
                    }
                    Ok(component)
                })?;
            Ok(Some(TerminalRankedScc::Natural(components)))
        }
        4 => {
            let components = read_counted_vec(
                reader,
                8,
                Some("empty synchronization retry component roster"),
                |reader| {
                    let blocks = read_counted_vec(
                        reader,
                        8,
                        Some("empty synchronization retry cycle blocks or edges"),
                        Id::read,
                    )?;
                    let edges = read_counted_vec(
                        reader,
                        25,
                        Some("empty synchronization retry cycle blocks or edges"),
                        |reader| {
                            Ok(TerminalSynchronizationRetryEdge {
                                edge: Id::read(reader)?,
                                source: Id::read(reader)?,
                                target: Id::read(reader)?,
                                kind: SyncRetryKind::read(reader)?,
                            })
                        },
                    )?;
                    Ok(TerminalSynchronizationRetryCycle { blocks, edges })
                },
            )?;
            Ok(Some(TerminalRankedScc::SynchronizationRetry(components)))
        }
        tag => Err(CodecError::InvalidTag("TerminalRankedScc", tag)),
    }
}

fn encode_rank_values(
    writer: &mut Writer,
    component: &TerminalNaturalCycle,
    span: arena::HandleSpan<TerminalIntegerRankValue>,
) -> Result<(), CodecError> {
    let values = component
        .rank_values(span)
        .ok_or(CodecError::MalformedRanking(
            "incomplete or differently typed rank tuple",
        ))?;
    writer.counted("integer rank tuple", values, RankValue::write)
}

fn decode_rank_values(
    reader: &mut Reader<'_>,
    observations: &mut arena::Arena<TerminalIntegerRankValue>,
) -> Result<arena::HandleSpan<TerminalIntegerRankValue>, CodecError> {
    let values = read_counted_vec(reader, 10, Some("empty rank tuple"), RankValue::read)?;
    Ok(observations.insert_many(values))
}
