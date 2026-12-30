// Plans physical entry-adapter `AdapterInstructions` bridging an external
// arrival ABI (`request.inbound`) to a body's internal calling convention
// (`request.internal`) across x86-64 and AArch64.
//
// Three entry protocols are planned here:
// 1. Ordinary call/return and standalone interrupt entries
//    (`plan_native_entry_bridge`): selects scratch registers disjoint from
//    occupied argument/result registers, allocates parallel-move snapshot homes
//    (and 16-byte `(ptr, codec)` descriptors for borrowed scalar references),
//    saves only registers the body's checked footprint can overwrite or the
//    inbound protocol requires preserving, distributes arguments, calls the
//    body, transports any direct/indirect result, and returns.
// 2. Installed x86-64 IST interrupt entries (`plan_installed_interrupt_entry_bridge`):
//    pushes all 15 non-`rsp` GPRs, verifies `root::STATE == ACTIVE` and
//    `root::DEBT == 0`, increments invocation/debt, materializes the 21-word
//    architectural arrival frame without leaking or overwriting `[IST_TOP - 56]`,
//    calls the handler with its acknowledgement token, re-checks `root::DEBT == 0`,
//    and exits with `InterruptReturn`.
// 3. Installed x86-64 fatal-context entries (`plan_installed_fatal_entry_bridge`):
//    pushes GPRs, aligns the stack, walks `idtr`/`gdtr`/`tr` to recover the
//    active IST root and `root::CONTEXT`, calls the handler, and stops (`X86Stop`).
//
// Scope boundary: this module plans abstract `AdapterInstructions` and checks
// `checked_complete_effects` against the inbound state contract. Final machine-
// byte encoding happens downstream, and unsupported architectures (Alpha,
// RISC-V, Wasm) are refused during protocol selection.
//
// Provenance: unit tests for value-piece partitioning, installed-interrupt
// arrival-frame layout, and six-target ordinary bridges live in `value_tests.rs`,
// alongside `table_tests` at the bottom of this file.
#![deny(clippy::wildcard_enum_match_arm)]
use calling_conventions::{
    EntryControl, EntryStack, MachineRegister, MachineState, MachineStateSet, Preemption,
    RegisterSet, StateEffectsEvidence, ValueClass, ValuePlacement, ValueShape,
    entry_bridge_scratch_candidates, indirect_result_return_register, is_vector_register,
    link_register, machine_state_for_register, requires_distinct_address_scratch,
};
use post_allocation_machine::adapters::{
    AdapterInstructions, AdapterOperation as Op, X86AdapterTemplate as Template, X86Condition,
    X86DescriptorTable,
};
pub use runtime_abi::static_interrupts::InstalledInterruptEntryPlan;
use runtime_abi::static_interrupts::{
    InstalledInterruptFrame, InstalledInterruptProtocol, acknowledgement as ack, root,
};
use target::Architecture;
#[cfg(test)]
use target::NativeTarget;

use crate::bridge_values::{
    AlignedHome, Encoding, NativeBridgeEncodingError, ValueStorage, WordLocation, allocate_home,
    allocate_value, allocate_word, is_borrowed, value_storage,
};

use physical_recipes::native_entry_bridge as recipes;
use recipes::NativeEntryInstructions;
#[cfg(feature = "test-support")]
pub use recipes::NativeEntryParameter;
pub use recipes::{NativeEntryBridgeError, NativeEntryBridgeRequest};
pub type NativeEntryBridgePlan = recipes::NativeEntryBridgePlan<crate::PhysicalRecipeOrigin>;
type Error = NativeEntryBridgeError;
fn finish_native_entry(
    request: NativeEntryBridgeRequest,
    instructions: AdapterInstructions,
    frame_bytes: u32,
    installed_interrupt: Option<InstalledInterruptEntryPlan>,
) -> Result<NativeEntryBridgePlan, Error> {
    let effects = instructions.effects();
    let complete_effects = request.checked_complete_effects(&effects)?;
    Ok(NativeEntryBridgePlan::from_planner(
        crate::PhysicalRecipeOrigin(()),
        NativeEntryInstructions {
            request,
            instructions,
            effects,
            complete_effects,
            frame_bytes,
            installed_interrupt,
        },
    ))
}

impl From<NativeBridgeEncodingError> for NativeEntryBridgeError {
    fn from(error: NativeBridgeEncodingError) -> Self {
        match error {
            NativeBridgeEncodingError::UnsupportedValueTransport => Self::UnsupportedValueTransport,
            NativeBridgeEncodingError::FrameOverflow => Self::FrameOverflow,
            NativeBridgeEncodingError::Encoding => Self::Encoding,
        }
    }
}

struct ValueTransport {
    source: ValueStorage, // Inbound register, stack, or indirect storage for this value.
    destination: ValueStorage, // Internal ABI storage for this value.
    byte_size: u32,       // Logical byte width transferred (8 for borrowed references).
    alignment: u16,       // Required power-of-two alignment (8 for borrowed references).
    scalar_codec: u64, // Non-zero `ScalarStorageCodec` word for `BorrowedScalarReference`, else 0.
}

struct ValueSnapshot {
    value_offset: u32, // Adapter-frame offset of the captured value snapshot.
    source_pointer_offset: Option<u32>, // Saved inbound indirect pointer slot when `source` is indirect.
    descriptor_offset: Option<u32>, // 16-byte `(value_ptr, scalar_codec)` descriptor slot for borrowed scalars.
}

struct PreservedRegister {
    register: MachineRegister, // Register saved across the body call and restored before returning.
    offset: u32,               // Adapter-frame byte offset of this register's save slot.
    byte_size: u8,             // 8 for GPRs, 16 for vector registers.
}

struct EntryProtocol {
    incoming_argument_bias: u32, // Bytes between entry `sp` and the caller's stack-argument area.
    frame_alignment_padding: u32, // Extra frame bytes (e.g., 8 on x86-64) to maintain 16-byte stack alignment.
    body_clobbers: RegisterSet, // Registers the body may overwrite, narrowed by checked body footprint.
    preserved_registers: RegisterSet, // Registers unconditionally preserved by the entry protocol (e.g., interrupt GPRs).
    before_body: Option<Op>, // Optional architectural setup op emitted before calling the body (e.g., `cld`).
    return_operation: Op, // `Return` for ordinary calls or `InterruptReturn` for interrupt handlers.
}

// All 15 x86-64 GPR hardware encodings except `rsp` (4), pushed in order.
const SAVED_GPRS: [u8; 15] = [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
// Hardware x86-64 GPR encodings in the arrival-frame `[u64; 21]` order:
// `[rax, rbx, rcx, rdx, rsi, rdi, rbp, r8, r9, r10, r11, r12, r13, r14, r15]`.
const ARRIVAL_FRAME_GPRS: [u8; 15] = [0, 3, 1, 2, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15];

// Maps each arrival-frame GPR slot to its byte offset from the top of the
// 15-register push area (since `push` grows downward, the last pushed register
// sits at offset 0).
const fn arrival_frame_saved_byte_offsets() -> [u32; 15] {
    let mut offsets = [0u32; 15];
    let mut frame_index = 0;
    while frame_index < ARRIVAL_FRAME_GPRS.len() {
        let hw_register = ARRIVAL_FRAME_GPRS[frame_index];
        let mut push_index = 0;
        while push_index < SAVED_GPRS.len() {
            if SAVED_GPRS[push_index] == hw_register {
                offsets[frame_index] = ((SAVED_GPRS.len() - 1 - push_index) * 8) as u32;
                break;
            }
            push_index += 1;
        }
        frame_index += 1;
    }
    offsets
}

const ARRIVAL_FRAME_SAVED_BYTE_OFFSETS: [u32; 15] = arrival_frame_saved_byte_offsets();

fn select_entry_protocol(request: &NativeEntryBridgeRequest) -> Result<EntryProtocol, Error> {
    match (
        request.target.architecture,
        request.inbound.call.entry_control,
    ) {
        (Architecture::X86_64 | Architecture::Aarch64, EntryControl::CallReturn) => {
            let bias = request
                .target
                .call_entry_stack_residue_bytes()
                .ok_or(Error::IncompatiblePlan)?;
            Ok(EntryProtocol {
                incoming_argument_bias: bias,
                frame_alignment_padding: bias,
                body_clobbers: checked_body_clobbers(request),
                preserved_registers: RegisterSet::default(),
                before_body: None,
                return_operation: Op::Return,
            })
        }
        (Architecture::X86_64, EntryControl::InterruptReturn) => select_interrupt_protocol(request),
        (Architecture::Aarch64, EntryControl::InterruptReturn)
        | (Architecture::X86_64 | Architecture::Aarch64, EntryControl::SupervisorCall { .. })
        | (
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64,
            EntryControl::CallReturn
            | EntryControl::InterruptReturn
            | EntryControl::SupervisorCall { .. },
        ) => Err(Error::UnsupportedEntryControl),
    }
}

// The internal convention lists every register a body may overwrite, and the
// inbound promise may keep some of them. Saving all of those would make the
// bridge itself touch state the entry's ceiling excludes: a handler that never
// writes a vector register would still have each one spilled around it. The
// checked footprint of the body's whole synchronous closure says which register
// classes it overwrites, so a class it leaves alone needs no save. Without that
// evidence the convention's full list stands.
fn checked_body_clobbers(request: &NativeEntryBridgeRequest) -> RegisterSet {
    let convention = &request.internal.ordinary_clobbers;
    let Some(footprint) = request.body_footprint.as_ref() else {
        return convention.clone();
    };
    let overwritten = footprint.clobbered_state();
    RegisterSet::new(convention.as_slice().iter().copied().filter(|register| {
        let class = machine_state_for_register(*register);
        overwritten.contains_all(MachineStateSet::new([class]))
    }))
}

fn select_interrupt_protocol(request: &NativeEntryBridgeRequest) -> Result<EntryProtocol, Error> {
    let state = &request.inbound.state;
    let restored = MachineStateSet::new([
        MachineState::GeneralRegisters,
        MachineState::Flags,
        MachineState::InstructionPointer,
        MachineState::StackPointer,
    ]);
    if state.initial_regime.architecture() != Architecture::X86_64
        || state.saved_state != restored
        || state.restored_state != restored
        || !state.interrupted_state.contains_all(restored)
        || !state.permitted_transitive_use.contains_all(restored)
        || request.inbound.call.stack_alignment != 16
        || request.inbound.call.result.is_some()
    {
        return Err(Error::UnsupportedInterruptState);
    }
    let footprint = interrupt_body_footprint(request)?;
    if !restored.contains_all(
        footprint
            .clobbered_state()
            .intersection(state.interrupted_state),
    ) {
        return Err(Error::InterruptBodyStateExceedsPlan);
    }
    Ok(EntryProtocol {
        incoming_argument_bias: 40,
        frame_alignment_padding: 8,
        body_clobbers: footprint.registers().clone(),
        preserved_registers: RegisterSet::new([
            MachineRegister::X86Rax,
            MachineRegister::X86Rbx,
            MachineRegister::X86Rcx,
            MachineRegister::X86Rdx,
            MachineRegister::X86Rsi,
            MachineRegister::X86Rdi,
            MachineRegister::X86Rbp,
            MachineRegister::X86R8,
            MachineRegister::X86R9,
            MachineRegister::X86R10,
            MachineRegister::X86R11,
            MachineRegister::X86R12,
            MachineRegister::X86R13,
            MachineRegister::X86R14,
            MachineRegister::X86R15,
        ]),
        before_body: Some(Op::ClearDirection),
        return_operation: Op::InterruptReturn,
    })
}

fn validate_fatal_entry_protocol(request: &NativeEntryBridgeRequest) -> Result<(), Error> {
    let state = &request.inbound.state;
    if !state.interrupted_state.is_empty()
        || !state.saved_state.is_empty()
        || !state.restored_state.is_empty()
    {
        return Err(Error::UnsupportedFatalInterruptPreservation);
    }
    if state.initial_regime.architecture() != Architecture::X86_64
        || request.inbound.call.stack_alignment != 16
        || request.inbound.call.result.is_some()
    {
        return Err(Error::UnsupportedInterruptState);
    }
    interrupt_body_footprint(request).map_err(|error| {
        if error == Error::InterruptBodyStateExceedsPlan {
            Error::FatalInterruptBodyStateExceedsPlan
        } else {
            error
        }
    })?;
    Ok(())
}

fn interrupt_body_footprint(
    request: &NativeEntryBridgeRequest,
) -> Result<&StateEffectsEvidence, Error> {
    let footprint = request
        .body_footprint
        .as_ref()
        .ok_or(Error::MissingInterruptBodyFootprint)?;
    if !request
        .inbound
        .state
        .permitted_transitive_use
        .contains_all(footprint.machine_state())
    {
        return Err(Error::InterruptBodyStateExceedsPlan);
    }
    Ok(footprint)
}

fn result_value_transport(
    source: &ValuePlacement,
    destination: &ValuePlacement,
) -> Result<ValueTransport, Error> {
    if source.shape.class == ValueClass::BorrowedReference
        && destination.shape == ValueShape::integer(8, 8)
    {
        return Ok(ValueTransport {
            source: value_storage(source, 8)?,
            destination: value_storage(destination, 8)?,
            byte_size: 8,
            alignment: 8,
            scalar_codec: 0,
        });
    }
    value_transport(source, destination, 0)
}

fn value_transport(
    source: &ValuePlacement,
    destination: &ValuePlacement,
    scalar_codec: u64,
) -> Result<ValueTransport, Error> {
    let byte_size = match destination.shape.class {
        ValueClass::BorrowedReference => {
            if source.shape == ValueShape::integer(8, 8) && scalar_codec == 0 {
                8
            } else {
                return Err(Error::UnsupportedValueTransport);
            }
        }
        ValueClass::BorrowedScalarReference => {
            if source.shape == ValueShape::integer(8, 8)
                && runtime_abi::ScalarStorageCodec::decode(scalar_codec).is_some()
            {
                8
            } else {
                return Err(Error::MissingScalarCodec);
            }
        }
        ValueClass::Integer
        | ValueClass::IntegerAggregate
        | ValueClass::Float
        | ValueClass::Vector128
        | ValueClass::HomogeneousFloatAggregate { .. }
        | ValueClass::SystemVAggregate { .. } => {
            if !is_borrowed(source.shape.class)
                && source.shape.byte_size == destination.shape.byte_size
                && source.shape.alignment == destination.shape.alignment
                && scalar_codec == 0
            {
                source.shape.byte_size
            } else {
                return Err(Error::UnsupportedValueTransport);
            }
        }
    };
    Ok(ValueTransport {
        source: value_storage(source, byte_size)?,
        destination: value_storage(destination, byte_size)?,
        byte_size,
        alignment: if is_borrowed(destination.shape.class) {
            8
        } else {
            destination.shape.alignment
        },
        scalar_codec,
    })
}

pub fn plan_native_entry_bridge(
    request: NativeEntryBridgeRequest,
) -> Result<NativeEntryBridgePlan, Error> {
    let protocol = select_entry_protocol(&request)?;
    let internal = &request.internal;
    let inbound = &request.inbound.call;
    if internal.policy.architecture() != request.target.architecture
        || inbound.policy.architecture() != request.target.architecture
        || internal.entry_control != EntryControl::CallReturn
        || internal.stack_alignment != 16
        || inbound.stack_alignment < 16
        || !inbound.stack_alignment.is_power_of_two()
        || !internal.callback_materializations.is_empty()
        || !inbound.callback_materializations.is_empty()
        || internal.parameters.len() != inbound.parameters.len()
        || request.parameters.len() != internal.parameters.len()
    {
        return Err(Error::IncompatiblePlan);
    }
    let mut transports = Vec::with_capacity(internal.parameters.len());
    let mut used_inbound_inline = 0u64;
    let mut used_inbound_extra = if inbound.parameters.len() > 64 {
        vec![0u64; inbound.parameters.len().div_ceil(64)]
    } else {
        Vec::new()
    };
    let mut cursor = u32::from(internal.shadow_bytes);
    let mut aligned_homes = Vec::new();
    for (destination, (_, parameter)) in internal.parameters.iter().zip(request.parameters.iter()) {
        let ordinal =
            usize::try_from(parameter.inbound_ordinal).map_err(|_| Error::InvalidParameterJoin)?;
        let source = inbound
            .parameters
            .get(ordinal)
            .ok_or(Error::InvalidParameterJoin)?;
        if used_inbound_extra.is_empty() {
            let bit = 1u64 << ordinal;
            if (used_inbound_inline & bit) != 0 {
                return Err(Error::InvalidParameterJoin);
            }
            used_inbound_inline |= bit;
        } else {
            let word = &mut used_inbound_extra[ordinal / 64];
            let bit = 1u64 << (ordinal % 64);
            if (*word & bit) != 0 {
                return Err(Error::InvalidParameterJoin);
            }
            *word |= bit;
        }
        let transport = value_transport(source, destination, parameter.scalar_codec)?;
        if let ValueStorage::Indirect {
            copy_offset: Some(offset),
            ..
        } = &transport.destination
        {
            if transport.alignment > 16 {
                if !offset.is_multiple_of(16) {
                    return Err(Error::UnsupportedValueTransport);
                }
                aligned_homes.push(AlignedHome {
                    offset: *offset,
                    byte_size: transport.byte_size,
                    alignment: transport.alignment,
                });
            }
            cursor = cursor.max(
                offset
                    .checked_add(transport.byte_size)
                    .and_then(|end| {
                        end.checked_add(u32::from(transport.alignment.saturating_sub(16)))
                    })
                    .ok_or(Error::FrameOverflow)?,
            );
        }
        for piece in transport.destination.pieces() {
            if let WordLocation::Stack(offset) = piece.location {
                cursor = cursor.max(
                    offset
                        .checked_add(u32::from(piece.byte_size))
                        .ok_or(Error::FrameOverflow)?,
                );
            }
        }
        transports.push(transport);
    }
    let result = match (&internal.result, &inbound.result) {
        (None, None) => None,
        (Some(source), Some(destination)) => {
            let transport = result_value_transport(source, destination)?;
            if transport
                .source
                .pieces()
                .iter()
                .chain(transport.destination.pieces())
                .any(|piece| matches!(piece.location, WordLocation::Stack(_)))
            {
                return Err(Error::UnsupportedValueTransport);
            }
            Some(transport)
        }
        (Some(_), None) | (None, Some(_)) => return Err(Error::UnsupportedValueTransport),
    };
    let occupied_registers = if transports.is_empty() && result.is_none() {
        RegisterSet::default()
    } else {
        RegisterSet::new(
            transports
                .iter()
                .chain(result.iter())
                .flat_map(|transport| {
                    transport
                        .source
                        .pieces()
                        .iter()
                        .chain(transport.destination.pieces())
                })
                .filter_map(|piece| match piece.location {
                    WordLocation::Register(register) => Some(register),
                    WordLocation::Stack(_) => None,
                }),
        )
    };
    let candidates = entry_bridge_scratch_candidates(request.target.architecture)
        .ok_or(Error::UnsupportedValueTransport)?;
    let indirect = transports
        .iter()
        .chain(result.iter())
        .any(|transport| transport.source.is_indirect() || transport.destination.is_indirect());
    let need_distinct_address =
        requires_distinct_address_scratch(request.target.architecture) || indirect;
    let mut volatile_scratch = [None; 2];
    let mut non_volatile_scratch = [None; 2];
    for &register in candidates {
        if occupied_registers.contains(register) {
            continue;
        }
        let target = if inbound.ordinary_clobbers.contains(register) {
            &mut volatile_scratch
        } else {
            &mut non_volatile_scratch
        };
        if target[0].is_none() {
            target[0] = Some(register);
        } else if target[1].is_none() {
            target[1] = Some(register);
        }
        if volatile_scratch[0].is_some()
            && (!need_distinct_address || volatile_scratch[1].is_some())
        {
            break;
        }
    }
    let mut scratch = [
        volatile_scratch[0],
        volatile_scratch[1],
        non_volatile_scratch[0],
        non_volatile_scratch[1],
    ]
    .into_iter()
    .flatten();
    let scratch_register = scratch.next().ok_or(Error::NoUnoccupiedScratch)?;
    let address_scratch = if need_distinct_address {
        scratch.next().ok_or(Error::NoUnoccupiedScratch)?
    } else {
        scratch_register
    };
    let model = match request.target.architecture {
        Architecture::Aarch64 => target_aarch64::validated_aarch64_physical_register_model(),
        Architecture::X86_64 => target_x86_64::validated_x86_64_physical_register_model(),
        Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::UnsupportedValueTransport);
        }
    };
    let mut encoding = Encoding {
        architecture: request.target.architecture,
        model,
        scratch: scratch_register,
        address_scratch,
        aligned_homes,
    };
    let mut snapshots = Vec::with_capacity(transports.len());
    for transport in &transports {
        let alignment = if transport.source.is_indirect() || transport.destination.is_indirect() {
            transport.alignment.max(16)
        } else {
            8
        };
        let snapshot = allocate_home(
            &mut cursor,
            transport.byte_size,
            alignment,
            &mut encoding.aligned_homes,
        )?;
        let source_pointer = transport
            .source
            .is_indirect()
            .then(|| allocate_word(&mut cursor))
            .transpose()?;
        let descriptor = if transport.scalar_codec != 0 {
            let address = allocate_word(&mut cursor)?;
            allocate_word(&mut cursor)?;
            Some(address)
        } else {
            None
        };
        snapshots.push(ValueSnapshot {
            value_offset: snapshot,
            source_pointer_offset: source_pointer,
            descriptor_offset: descriptor,
        });
    }
    let result_snapshot = result
        .as_ref()
        .map(|transport| {
            let alignment = if transport.source.is_indirect() {
                transport.alignment.max(16)
            } else {
                8
            };
            allocate_home(
                &mut cursor,
                transport.byte_size,
                alignment,
                &mut encoding.aligned_homes,
            )
        })
        .transpose()?;
    let caller_result_pointer = result
        .as_ref()
        .is_some_and(|transport| transport.destination.is_indirect())
        .then(|| allocate_word(&mut cursor))
        .transpose()?;
    let continuation = link_register(request.target.architecture)
        .map(|register| Ok::<_, Error>((register, allocate_word(&mut cursor)?)))
        .transpose()?;
    let internal_writes = RegisterSet::new(
        protocol
            .body_clobbers
            .as_slice()
            .iter()
            .copied()
            .chain(protocol.preserved_registers.as_slice().iter().copied())
            .chain([scratch_register, address_scratch])
            .chain(
                transports
                    .iter()
                    .flat_map(|transport| transport.destination.pieces())
                    .chain(
                        result
                            .iter()
                            .flat_map(|transport| transport.source.pieces()),
                    )
                    .filter_map(|piece| match piece.location {
                        WordLocation::Register(register) => Some(register),
                        WordLocation::Stack(_) => None,
                    }),
            ),
    );
    if inbound.entry_control == EntryControl::InterruptReturn
        && internal_writes
            .as_slice()
            .iter()
            .copied()
            .chain(
                transports
                    .iter()
                    .flat_map(|transport| transport.source.pieces())
                    .filter_map(|piece| match piece.location {
                        WordLocation::Register(register) => Some(register),
                        WordLocation::Stack(_) => None,
                    }),
            )
            .any(is_vector_register)
    {
        return Err(Error::UnsupportedInterruptState);
    }
    let sret_return_register = indirect_result_return_register(request.target.architecture);
    let result_output = |register| match result.as_ref().map(|transport| &transport.destination) {
        Some(ValueStorage::Direct(pieces)) => pieces.iter().any(
            |piece| matches!(piece.location, WordLocation::Register(output) if output == register),
        ),
        Some(ValueStorage::Indirect { .. }) => sret_return_register == Some(register),
        None => false,
    };
    let mut preserved = Vec::new();
    for register in internal_writes
        .as_slice()
        .iter()
        .copied()
        .filter(|register| {
            *register != MachineRegister::X86Rsp
                && (protocol.preserved_registers.contains(*register)
                    || (!inbound.ordinary_clobbers.contains(*register)
                        && !result_output(*register)))
        })
    {
        let byte_size = if is_vector_register(register) {
            cursor = cursor
                .checked_add(15)
                .map(|value| value & !15)
                .ok_or(Error::FrameOverflow)?;
            16
        } else {
            8
        };
        preserved.push(PreservedRegister {
            register,
            offset: allocate_value(&mut cursor, u32::from(byte_size))?,
            byte_size,
        });
    }
    let fp_control_slot = (inbound.entry_control == EntryControl::CallReturn)
        .then(|| allocate_word(&mut cursor))
        .transpose()?;
    let frame_bytes = cursor
        .checked_add(15)
        .map(|value| value & !15)
        .and_then(|value| value.checked_add(protocol.frame_alignment_padding))
        .filter(|value| *value <= i32::MAX as u32)
        .ok_or(Error::FrameOverflow)?;
    let interval = request
        .target
        .stack_commit_granule_bytes()
        .ok_or(Error::IncompatiblePlan)?;
    let touches = if u64::from(frame_bytes) > interval {
        u32::try_from(u64::from(frame_bytes).div_ceil(interval))
            .map_err(|_| Error::FrameOverflow)?
    } else {
        0
    };
    let mut bytes = AdapterInstructions::new(request.target.architecture);
    bytes.frame(frame_bytes, interval, touches, true);
    if let Some((link_reg, offset)) = continuation {
        encoding.memory(&mut bytes, link_reg, offset, 8, false)?;
    }
    for saved in &preserved {
        encoding.memory(
            &mut bytes,
            saved.register,
            saved.offset,
            saved.byte_size,
            false,
        )?;
    }
    if let Some(operation) = protocol.before_body {
        bytes.push(operation);
    }
    if let Some(offset) = fp_control_slot {
        bytes.push(Op::SaveFloatingControl {
            offset,
            scratch: encoding.scratch,
            address_scratch: encoding.address_scratch,
        });
        bytes.push(Op::InstallCanonicalFloatingControl {
            offset,
            scratch: encoding.scratch,
        });
    }
    for (transport, snapshot) in transports.iter().zip(&snapshots) {
        encoding.capture_registers(
            &mut bytes,
            transport.source.pieces(),
            snapshot
                .source_pointer_offset
                .unwrap_or(snapshot.value_offset),
        )?;
    }
    if let (Some(transport), Some(pointer)) = (&result, caller_result_pointer) {
        encoding.capture_registers(&mut bytes, transport.destination.pieces(), pointer)?;
    }
    let incoming_bias = frame_bytes
        .checked_add(protocol.incoming_argument_bias)
        .ok_or(Error::FrameOverflow)?;
    for (transport, snapshot) in transports.iter().zip(&snapshots) {
        encoding.capture_stack(
            &mut bytes,
            transport.source.pieces(),
            snapshot
                .source_pointer_offset
                .unwrap_or(snapshot.value_offset),
            incoming_bias,
        )?;
        if let Some(pointer) = snapshot.source_pointer_offset {
            encoding.copy_indirect(
                &mut bytes,
                snapshot.value_offset,
                pointer,
                transport.byte_size,
                true,
            )?;
        }
    }
    for (transport, snapshot) in transports.iter().zip(&snapshots) {
        if let Some(descriptor) = snapshot.descriptor_offset {
            encoding.copy_word(&mut bytes, snapshot.value_offset, descriptor, 8)?;
            encoding.constant(&mut bytes, transport.scalar_codec)?;
            encoding.memory(
                &mut bytes,
                encoding.scratch,
                descriptor.checked_add(8).ok_or(Error::FrameOverflow)?,
                8,
                false,
            )?;
            encoding.address(&mut bytes, descriptor)?;
            encoding.memory(
                &mut bytes,
                encoding.scratch,
                snapshot.value_offset,
                8,
                false,
            )?;
        }
        encoding.distribute_argument(
            &mut bytes,
            &transport.destination,
            snapshot.value_offset,
            transport.byte_size,
        )?;
    }
    if let (Some(transport), Some(snapshot)) = (&result, result_snapshot)
        && let ValueStorage::Indirect { pointer, .. } = &transport.source
    {
        encoding.place_address(&mut bytes, pointer.location, snapshot)?;
    }
    bytes.push(Op::Call);
    if let (Some(transport), Some(snapshot)) = (&result, result_snapshot) {
        if let ValueStorage::Direct(pieces) = &transport.source {
            encoding.capture_registers(&mut bytes, pieces, snapshot)?;
        }
        match &transport.destination {
            ValueStorage::Direct(pieces) => encoding.distribute(&mut bytes, pieces, snapshot)?,
            ValueStorage::Indirect { .. } => {
                let pointer = caller_result_pointer.ok_or(Error::UnsupportedValueTransport)?;
                encoding.copy_indirect(
                    &mut bytes,
                    snapshot,
                    pointer,
                    transport.byte_size,
                    false,
                )?;
                if let Some(return_register) = sret_return_register {
                    encoding.memory(&mut bytes, return_register, pointer, 8, true)?;
                }
            }
        }
    }
    if let Some(offset) = fp_control_slot {
        bytes.push(Op::RestoreFloatingControl {
            offset,
            scratch: encoding.scratch,
            address_scratch: encoding.address_scratch,
        });
    }
    for saved in preserved.iter().rev() {
        encoding.memory(
            &mut bytes,
            saved.register,
            saved.offset,
            saved.byte_size,
            true,
        )?;
    }
    if let Some((link_reg, offset)) = continuation {
        encoding.memory(&mut bytes, link_reg, offset, 8, true)?;
    }
    bytes.frame(frame_bytes, interval, touches, false);
    bytes.push(protocol.return_operation);
    finish_native_entry(request, bytes, frame_bytes, None)
}

pub fn plan_installed_interrupt_entry_bridge(
    request: NativeEntryBridgeRequest,
    plan: InstalledInterruptEntryPlan,
) -> Result<NativeEntryBridgePlan, NativeEntryBridgeError> {
    if !plan.has_canonical_geometry() {
        return Err(Error::InvalidInstalledInterruptGeometry);
    }
    if matches!(
        plan.protocol,
        InstalledInterruptProtocol::FatalContext { .. }
    ) {
        return plan_installed_fatal_entry_bridge(request, plan);
    }
    let protocol = select_entry_protocol(&request)?;
    let internal = &request.internal;
    let inbound = &request.inbound.call;
    if request.target.architecture != Architecture::X86_64
        || inbound.entry_control != EntryControl::InterruptReturn
        || internal.entry_control != EntryControl::CallReturn
        || internal.policy.architecture() != Architecture::X86_64
        || inbound.policy.architecture() != Architecture::X86_64
        || internal.stack_alignment != 16
        || !matches!(request.inbound.state.stack, EntryStack::Dedicated { .. })
        || request.inbound.state.preemption != Preemption::Masked
    {
        return Err(Error::UnsupportedInterruptState);
    }
    if internal.parameters.len() != 1
        || inbound.parameters.len() != 1
        || request.parameters.len() != 1
        || internal.result.is_some()
        || inbound.result.is_some()
        || !internal.callback_materializations.is_empty()
        || !inbound.callback_materializations.is_empty()
    {
        return Err(Error::UnsupportedInstalledInterruptSignature);
    }
    let (_, parameter) = request
        .parameters
        .iter()
        .next()
        .ok_or(Error::InvalidParameterJoin)?;
    if parameter.inbound_ordinal != 0 || parameter.scalar_codec != 0 {
        return Err(Error::UnsupportedInstalledInterruptSignature);
    }
    let source = &inbound.parameters[0];
    let destination = &internal.parameters[0];
    if source.shape.byte_size != ack::BYTES
        || u32::from(source.shape.alignment) != runtime_abi::static_interrupts::ALIGNMENT
        || is_borrowed(source.shape.class)
        || is_borrowed(destination.shape.class)
    {
        return Err(Error::UnsupportedInstalledInterruptSignature);
    }
    let transport = value_transport(source, destination, 0)?;
    if transport.destination.pieces().iter().any(|piece| {
        matches!(piece.location, WordLocation::Register(register) if register.codec_index() >= 16)
    }) {
        return Err(Error::UnsupportedInstalledInterruptSignature);
    }
    let mut cursor = u32::from(internal.shadow_bytes);
    if let ValueStorage::Indirect {
        copy_offset: Some(offset),
        ..
    } = &transport.destination
    {
        cursor = cursor.max(offset.checked_add(ack::BYTES).ok_or(Error::FrameOverflow)?);
    }
    for piece in transport.destination.pieces() {
        if let WordLocation::Stack(offset) = piece.location {
            cursor = cursor.max(
                offset
                    .checked_add(u32::from(piece.byte_size))
                    .ok_or(Error::FrameOverflow)?,
            );
        }
    }
    let occupied = |register| {
        transport.destination.pieces().iter().any(|piece| {
            matches!(piece.location, WordLocation::Register(candidate) if candidate == register)
        })
    };
    let mut candidates = entry_bridge_scratch_candidates(Architecture::X86_64)
        .ok_or(Error::NoUnoccupiedScratch)?
        .iter()
        .copied()
        .filter(|register| !occupied(*register));
    let scratch = candidates.next().ok_or(Error::NoUnoccupiedScratch)?;
    let address_scratch = candidates.next().ok_or(Error::NoUnoccupiedScratch)?;
    let mut encoding = Encoding {
        architecture: Architecture::X86_64,
        model: target_x86_64::validated_x86_64_physical_register_model(),
        scratch,
        address_scratch,
        aligned_homes: Vec::new(),
    };
    let snapshot = allocate_home(&mut cursor, ack::BYTES, 8, &mut encoding.aligned_homes)?;
    let saved_root = allocate_word(&mut cursor)?;
    let arrival_frame = allocate_home(&mut cursor, 21 * 8, 8, &mut encoding.aligned_homes)?;
    let local_bytes = cursor
        .checked_add(15)
        .map(|value| value & !15)
        .filter(|value| *value <= i32::MAX as u32)
        .ok_or(Error::FrameOverflow)?;
    let frame_bytes = plan
        .root_slot_from_top
        .checked_add(plan.saved_register_bytes)
        .and_then(|value| value.checked_add(local_bytes))
        .ok_or(Error::FrameOverflow)?;
    let root_offset = local_bytes
        .checked_add(plan.saved_register_bytes)
        .ok_or(Error::FrameOverflow)?;
    let interval = request
        .target
        .stack_commit_granule_bytes()
        .ok_or(Error::IncompatiblePlan)?;
    let touches = if u64::from(local_bytes) > interval {
        u32::try_from(u64::from(local_bytes).div_ceil(interval))
            .map_err(|_| Error::FrameOverflow)?
    } else {
        0
    };
    let mut bytes = AdapterInstructions::new(Architecture::X86_64);
    let gap = u8::try_from(plan.root_slot_from_top - plan.hardware_frame_bytes())
        .map_err(|_| Error::InvalidInstalledInterruptGeometry)?;
    bytes.push(Op::X86AdjustStack {
        amount: gap,
        subtract: true,
    });
    for register in SAVED_GPRS {
        push_or_pop(&mut bytes, register, false);
    }
    if let Some(operation) = protocol.before_body {
        bytes.push(operation);
    }
    bytes.frame(local_bytes, interval, touches, true);
    encoding.memory(&mut bytes, address_scratch, root_offset, 8, true)?;
    encoding.memory(&mut bytes, address_scratch, saved_root, 8, false)?;
    encoding.memory(&mut bytes, address_scratch, snapshot + ack::ROOT, 8, false)?;
    encoding.pointer_memory(&mut bytes, root::STATE, 8, true)?;
    require_scratch_equal(&mut bytes, scratch, root::ACTIVE as u8);
    encoding.pointer_memory(&mut bytes, root::DEBT, 8, true)?;
    require_scratch_equal(&mut bytes, scratch, 0);
    encoding.pointer_memory(&mut bytes, root::INVOCATION, 8, true)?;
    add_one_without_overflow(&mut bytes, scratch);
    encoding.pointer_memory(&mut bytes, root::INVOCATION, 8, false)?;
    encoding.pointer_memory(&mut bytes, root::DEBT, 8, false)?;
    encoding.memory(&mut bytes, scratch, snapshot + ack::INVOCATION, 8, false)?;
    encoding.memory(&mut bytes, scratch, snapshot + ack::DEBT, 8, false)?;
    for (root_field, token_field) in [
        (root::PROVIDER, ack::PROVIDER),
        (root::COMPLETION, ack::COMPLETION),
    ] {
        encoding.pointer_memory(&mut bytes, root_field, 8, true)?;
        encoding.memory(&mut bytes, scratch, snapshot + token_field, 8, false)?;
    }
    // Capture the 21-word architectural arrival frame in the handler's local
    // frame: `[rax, rbx, rcx, rdx, rsi, rdi, rbp, r8..r15, error_code, rip,
    // cs, rflags, rsp, ss]`. Never copy `[IST_TOP - 56]` (`root_ptr`) into
    // `arrival_frame` and never overwrite `[IST_TOP - 56]`.
    for (frame_index, saved_byte_offset) in ARRIVAL_FRAME_SAVED_BYTE_OFFSETS.into_iter().enumerate()
    {
        let saved_offset = local_bytes
            .checked_add(saved_byte_offset)
            .ok_or(Error::FrameOverflow)?;
        let dest_offset = arrival_frame
            .checked_add(u32::try_from(frame_index * 8).map_err(|_| Error::FrameOverflow)?)
            .ok_or(Error::FrameOverflow)?;
        encoding.copy_word(&mut bytes, saved_offset, dest_offset, 8)?;
    }
    let error_code_dest = arrival_frame
        .checked_add(15 * 8)
        .ok_or(Error::FrameOverflow)?;
    match plan.frame {
        InstalledInterruptFrame::NoErrorCode => {
            encoding.constant(&mut bytes, 0)?;
            encoding.memory(&mut bytes, scratch, error_code_dest, 8, false)?;
        }
        InstalledInterruptFrame::ErrorCode => {
            let error_code_source = root_offset.checked_add(8).ok_or(Error::FrameOverflow)?;
            encoding.copy_word(&mut bytes, error_code_source, error_code_dest, 8)?;
        }
        InstalledInterruptFrame::OpaqueFatal => {
            return Err(Error::InvalidInstalledInterruptGeometry);
        }
    }
    for word_index in 0..5_u32 {
        let hw_offset = root_offset
            .checked_add(16 + word_index * 8)
            .ok_or(Error::FrameOverflow)?;
        let dest_offset = arrival_frame
            .checked_add((16 + word_index) * 8)
            .ok_or(Error::FrameOverflow)?;
        encoding.copy_word(&mut bytes, hw_offset, dest_offset, 8)?;
    }
    encoding.address(&mut bytes, arrival_frame)?;
    encoding.pointer_memory(&mut bytes, root::ARRIVAL_FRAME, 8, false)?;
    encoding.distribute_argument(&mut bytes, &transport.destination, snapshot, ack::BYTES)?;
    bytes.push(Op::Call);
    encoding.memory(&mut bytes, address_scratch, saved_root, 8, true)?;
    encoding.pointer_memory(&mut bytes, root::DEBT, 8, true)?;
    require_scratch_equal(&mut bytes, scratch, 0);
    bytes.frame(local_bytes, interval, touches, false);
    for register in SAVED_GPRS.into_iter().rev() {
        push_or_pop(&mut bytes, register, true);
    }
    bytes.push(Op::X86AdjustStack {
        amount: 16,
        subtract: false,
    });
    bytes.push(protocol.return_operation);
    finish_native_entry(request, bytes, frame_bytes, Some(plan))
}

fn plan_installed_fatal_entry_bridge(
    request: NativeEntryBridgeRequest,
    plan: InstalledInterruptEntryPlan,
) -> Result<NativeEntryBridgePlan, Error> {
    let InstalledInterruptProtocol::FatalContext {
        anchor_gate_byte_offset,
        table_bytes,
        ..
    } = plan.protocol
    else {
        return Err(Error::InvalidInstalledInterruptGeometry);
    };
    if !plan.has_canonical_geometry() {
        return Err(Error::InvalidInstalledInterruptGeometry);
    }
    validate_fatal_entry_protocol(&request)?;
    let inbound = &request.inbound.call;
    let internal = &request.internal;
    if request.target.architecture != Architecture::X86_64
        || inbound.entry_control != EntryControl::InterruptReturn
        || internal.entry_control != EntryControl::CallReturn
        || internal.policy.architecture() != Architecture::X86_64
        || inbound.policy.architecture() != Architecture::X86_64
        || internal.stack_alignment != 16
        || !matches!(
            request.inbound.state.stack,
            EntryStack::Interrupted | EntryStack::Dedicated { .. }
        )
        || request.inbound.state.preemption != Preemption::Masked
    {
        return Err(Error::UnsupportedInterruptState);
    }
    if internal.parameters.len() != 1
        || inbound.parameters.len() != 1
        || request.parameters.len() != 1
        || internal.result.is_some()
        || inbound.result.is_some()
        || !internal.callback_materializations.is_empty()
        || !inbound.callback_materializations.is_empty()
    {
        return Err(Error::UnsupportedFatalInterruptSignature);
    }
    let (_, parameter) = request
        .parameters
        .iter()
        .next()
        .ok_or(Error::InvalidParameterJoin)?;
    if parameter.inbound_ordinal != 0
        || parameter.scalar_codec != 0
        || inbound.parameters[0].shape != ValueShape::integer(8, 8)
        || internal.parameters[0].shape.class != ValueClass::BorrowedReference
    {
        return Err(Error::UnsupportedFatalInterruptSignature);
    }
    let transport = value_transport(&inbound.parameters[0], &internal.parameters[0], 0)?;
    if transport.destination.pieces().iter().any(|piece| {
        matches!(piece.location, WordLocation::Register(register) if register.codec_index() >= 16)
    }) {
        return Err(Error::UnsupportedFatalInterruptSignature);
    }
    let mut cursor = u32::from(internal.shadow_bytes);
    for piece in transport.destination.pieces() {
        if let WordLocation::Stack(offset) = piece.location {
            cursor = cursor.max(
                offset
                    .checked_add(u32::from(piece.byte_size))
                    .ok_or(Error::FrameOverflow)?,
            );
        }
    }
    let encoding = Encoding {
        architecture: Architecture::X86_64,
        model: target_x86_64::validated_x86_64_physical_register_model(),
        scratch: MachineRegister::X86Rax,
        address_scratch: MachineRegister::X86Rdx,
        aligned_homes: Vec::new(),
    };
    let idtr = allocate_value(&mut cursor, 16)?;
    let gdtr = allocate_value(&mut cursor, 16)?;
    let provider = allocate_word(&mut cursor)?;
    let ist = allocate_word(&mut cursor)?;
    let context = allocate_word(&mut cursor)?;
    let local_bytes = cursor
        .checked_add(15)
        .map(|value| value & !15)
        .filter(|value| *value <= i32::MAX as u32)
        .ok_or(Error::FrameOverflow)?;
    let interval = request
        .target
        .stack_commit_granule_bytes()
        .ok_or(Error::IncompatiblePlan)?;
    let touches = if u64::from(local_bytes) > interval {
        u32::try_from(u64::from(local_bytes).div_ceil(interval))
            .map_err(|_| Error::FrameOverflow)?
    } else {
        0
    };
    let cpu_alignment_bytes = match request.inbound.state.stack {
        EntryStack::Interrupted => 15,
        EntryStack::Dedicated { .. } => 0,
        EntryStack::ProviderSelected => return Err(Error::UnsupportedInterruptState),
    };
    let frame_bytes = plan
        .hardware_frame_bytes()
        .checked_add(cpu_alignment_bytes)
        .and_then(|bytes| bytes.checked_add(plan.saved_register_bytes))
        .and_then(|bytes| bytes.checked_add(15))
        .and_then(|bytes| bytes.checked_add(local_bytes))
        .ok_or(Error::FrameOverflow)?;
    let mut bytes = AdapterInstructions::new(Architecture::X86_64);
    for register in SAVED_GPRS {
        push_or_pop(&mut bytes, register, false);
    }
    bytes.push(Op::ClearDirection);
    bytes.push(Op::X86Fixed(Template::AlignStack));
    bytes.frame(local_bytes, interval, touches, true);
    bytes.push(Op::X86DescriptorStore {
        offset: idtr,
        table: X86DescriptorTable::Interrupt,
    });
    bytes.push(Op::X86DescriptorStore {
        offset: gdtr,
        table: X86DescriptorTable::Global,
    });
    encoding.memory(&mut bytes, MachineRegister::X86Rax, idtr, 2, true)?;
    compare_eax(&mut bytes, table_bytes - 1);
    bytes.push(Op::X86Require(X86Condition::Equal));
    encoding.memory(&mut bytes, MachineRegister::X86Rdx, idtr + 2, 8, true)?;
    encoding.pointer_memory(&mut bytes, anchor_gate_byte_offset + 4, 1, true)?;
    bytes.push(Op::X86Fixed(Template::MaskAndTestIst));
    bytes.push(Op::X86Require(X86Condition::NotEqual));
    encoding.memory(&mut bytes, MachineRegister::X86Rax, ist, 8, false)?;
    encoding.pointer_memory(&mut bytes, anchor_gate_byte_offset + 8, 4, true)?;
    bytes.push(Op::X86Fixed(Template::ShiftHighGateAddress));
    encoding.pointer_memory(&mut bytes, anchor_gate_byte_offset + 6, 2, true)?;
    bytes.push(Op::X86Fixed(Template::MergeMiddleGateAddress));
    encoding.pointer_memory(&mut bytes, anchor_gate_byte_offset, 2, true)?;
    bytes.push(Op::X86Fixed(Template::MergeLowGateAddress));
    encoding.memory(&mut bytes, MachineRegister::X86Rax, provider, 8, false)?;
    bytes.push(Op::X86Fixed(Template::ReadTaskSelector));
    bytes.push(Op::X86Fixed(Template::TestSelectorAlignment));
    bytes.push(Op::X86Require(X86Condition::Equal));
    bytes.push(Op::X86Fixed(Template::TestSelectorNonzero));
    bytes.push(Op::X86Require(X86Condition::NotEqual));
    bytes.push(Op::X86Fixed(Template::SelectorLimit));
    encoding.memory(&mut bytes, MachineRegister::X86Rdx, gdtr, 2, true)?;
    bytes.push(Op::X86Fixed(Template::CompareDescriptorLimit));
    bytes.push(Op::X86Require(X86Condition::UnsignedLessOrEqual));
    encoding.memory(&mut bytes, MachineRegister::X86Rdx, gdtr + 2, 8, true)?;
    bytes.push(Op::X86Fixed(Template::AddDescriptorBase));
    encoding.pointer_memory(&mut bytes, 4, 4, true)?;
    bytes.push(Op::X86Fixed(Template::HighDescriptorBase));
    encoding.pointer_memory(&mut bytes, 2, 2, true)?;
    bytes.push(Op::X86Fixed(Template::MergeDescriptorBase));
    encoding.pointer_memory(&mut bytes, 4, 1, true)?;
    bytes.push(Op::X86Fixed(Template::MergeMiddleGateAddress));
    encoding.pointer_memory(&mut bytes, 8, 4, true)?;
    bytes.push(Op::X86Fixed(Template::FinishDescriptorBase));
    encoding.memory(&mut bytes, MachineRegister::X86Rcx, ist, 8, true)?;
    bytes.push(Op::X86Fixed(Template::LoadIstTop));
    bytes.push(Op::X86Fixed(Template::LoadIstRoot));
    encoding.pointer_memory(&mut bytes, root::STATE, 8, true)?;
    bytes.push(Op::X86Fixed(Template::CompareActiveRoot));
    bytes.push(Op::X86Require(X86Condition::Equal));
    encoding.pointer_memory(&mut bytes, root::PROVIDER, 8, true)?;
    encoding.memory(&mut bytes, MachineRegister::X86Rcx, provider, 8, true)?;
    bytes.push(Op::X86Fixed(Template::CompareProvider));
    bytes.push(Op::X86Require(X86Condition::Equal));
    encoding.pointer_memory(&mut bytes, root::CONTEXT, 8, true)?;
    encoding.memory(&mut bytes, MachineRegister::X86Rax, context, 8, false)?;
    encoding.distribute_argument(&mut bytes, &transport.destination, context, 8)?;
    bytes.push(Op::Call);
    halt(&mut bytes);
    finish_native_entry(request, bytes, frame_bytes, Some(plan))
}

fn push_or_pop(bytes: &mut AdapterInstructions, register: u8, pop: bool) {
    bytes.push(Op::X86PushPop { register, pop });
}

fn require_scratch_equal(bytes: &mut AdapterInstructions, register: MachineRegister, value: u8) {
    bytes.push(Op::X86RequireEqual { register, value });
}

fn add_one_without_overflow(bytes: &mut AdapterInstructions, register: MachineRegister) {
    bytes.push(Op::X86IncrementChecked { register });
}

fn compare_eax(bytes: &mut AdapterInstructions, value: u32) {
    bytes.push(Op::X86CompareEax { value });
}

fn halt(bytes: &mut AdapterInstructions) {
    bytes.push(Op::X86Stop);
}

#[cfg(test)]
mod value_tests;

#[cfg(test)]
mod table_tests {
    use super::*;

    #[test]
    fn arrival_frame_saved_offsets_match_saved_gpr_positions() {
        for (frame_index, hw_register) in ARRIVAL_FRAME_GPRS.into_iter().enumerate() {
            let push_index = SAVED_GPRS
                .iter()
                .position(|&candidate| candidate == hw_register)
                .expect("every arrival GPR is pushed");
            assert_eq!(
                ARRIVAL_FRAME_SAVED_BYTE_OFFSETS[frame_index],
                ((SAVED_GPRS.len() - 1 - push_index) * 8) as u32
            );
        }
    }
}
