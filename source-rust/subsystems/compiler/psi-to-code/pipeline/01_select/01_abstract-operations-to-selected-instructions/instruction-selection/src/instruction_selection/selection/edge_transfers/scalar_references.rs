// Snapshots and stores 16-byte `(address, codec)` scalar-reference descriptors
// across control-flow edges.

use super::emission::Emission;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::edge_transfers::invalid;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedInstructionKind,
    SelectedMemoryAccessRole, SelectedScalarReferenceSource, SelectedStructuralBinding,
    SelectedStructuralTransport, VirtualRegisterId,
};
use semantic_vocabulary::{IntegerValue, PlaceId};

pub(crate) struct Snapshot {
    destination: LocalStorageSlotId, // Target block parameter's 16-byte descriptor slot.
    place: PlaceId, // Destination parameter place recorded on `WriteLocal` accesses.
    address: VirtualRegisterId, // Snapshot register holding word 0 (referent address).
    codec: VirtualRegisterId, // Snapshot register holding word 1 (encoded `ScalarStorageCodec`).
}

pub(crate) fn snapshot(
    emission: &mut Emission<'_>,
    bindings: &[SelectedStructuralBinding],
) -> Result<Vec<Snapshot>, SelectedInstructionError> {
    let function = emission.function;
    let error = || invalid(function);
    let mut snapshots = Vec::new();
    for binding in bindings {
        let SelectedStructuralTransport::ScalarReference {
            base,
            byte_offset,
            source,
            destination,
        } = binding.transport
        else {
            continue;
        };
        let place = binding.semantic.argument.place;
        // A scalar-reference descriptor is two 64-bit words: referent address
        // at offset 0 and encoded `ScalarStorageCodec` at offset 8.
        let source_extent = match source {
            SelectedScalarReferenceSource::Descriptor => 16,
            SelectedScalarReferenceSource::Canonical { codec } => u32::from(
                runtime_abi::ScalarStorageCodec::decode(codec)
                    .ok_or_else(error)?
                    .byte_size(),
            ),
        };
        let pointer = match base {
            SelectedAddressBase::Local(slot) => emission.emit(
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                },
                emission.constraints.keys.frame_address.ok_or_else(error)?,
                &[],
                place,
                byte_offset,
                Some((
                    source_extent,
                    SelectedMemoryAccessRole::AddressLocal { slot },
                )),
            )?,
            SelectedAddressBase::Register(register) => {
                let (kind, key) = if byte_offset == 0 {
                    (
                        SelectedInstructionKind::CopyI64,
                        emission.constraints.keys.copy_i64,
                    )
                } else {
                    (
                        SelectedInstructionKind::AddressOffset { byte_offset },
                        emission.constraints.keys.address_offset.ok_or_else(error)?,
                    )
                };
                emission.emit(kind, key, &[register], place, byte_offset, None)?
            }
        };
        let (address, codec) = match source {
            SelectedScalarReferenceSource::Descriptor => {
                let load64 = emission.constraints.keys.load64.ok_or_else(error)?;
                let address = emission.emit(
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64,
                    &[pointer],
                    place,
                    byte_offset,
                    None,
                )?;
                emission.source_reads(binding, byte_offset)?;
                let codec_offset = byte_offset.checked_add(8).ok_or_else(error)?;
                let codec = emission.emit(
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64,
                    &[pointer],
                    place,
                    codec_offset,
                    None,
                )?;
                emission.source_reads(binding, codec_offset)?;
                (address, codec)
            }
            SelectedScalarReferenceSource::Canonical { codec } => {
                let codec = emission.emit(
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(codec)),
                    },
                    emission.constraints.keys.materialize_i64,
                    &[],
                    place,
                    byte_offset,
                    None,
                )?;
                (pointer, codec)
            }
        };
        snapshots.push(Snapshot {
            destination,
            place: binding.semantic.parameter,
            address,
            codec,
        });
    }
    Ok(snapshots)
}

pub(crate) fn store(
    emission: &mut Emission<'_>,
    snapshots: &[Snapshot],
) -> Result<(), SelectedInstructionError> {
    for snapshot in snapshots {
        for (byte_offset, register) in [(0, snapshot.address), (8, snapshot.codec)] {
            emission.store_local_word(
                snapshot.destination,
                byte_offset,
                register,
                snapshot.place,
            )?;
        }
    }
    Ok(())
}
