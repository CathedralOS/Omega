// Plan the shared register and stack transfers used by entry and foreign-call
// adapters. Snapshot homes preserve parallel-move semantics; the result contains
// physical operations and operands for the common adapter encoder.

use calling_conventions::{
    IndirectPointerLocation, MachineRegister, ValueClass, ValueLocation, ValuePlacement,
};
use post_allocation_machine::adapters::{AdapterInstructions, AdapterOperation};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use target::Architecture;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum NativeBridgeEncodingError {
    UnsupportedValueTransport,
    FrameOverflow,
    Encoding,
}
type Error = NativeBridgeEncodingError;

fn frame_offset(base: u32, addend: u32) -> Result<u32, Error> {
    base.checked_add(addend).ok_or(Error::FrameOverflow)
}

fn widest_word(remaining: u32) -> Result<u32, Error> {
    [8, 4, 2, 1]
        .into_iter()
        .find(|width| *width <= remaining)
        .ok_or(Error::UnsupportedValueTransport)
}

#[derive(Clone, Copy)]
pub(crate) enum WordLocation {
    Register(MachineRegister),
    Stack(u32),
}

#[derive(Clone, Copy)]
pub(crate) struct ValuePiece {
    pub(crate) location: WordLocation, // Physical register or stack byte offset holding this piece.
    pub(crate) value_byte_offset: u32, // Byte offset of this piece within the complete value.
    pub(crate) byte_size: u8,          // Width in bytes (1, 2, 4, or 8) of this transfer piece.
}

pub(crate) enum ValueStorage {
    Direct(Vec<ValuePiece>),
    Indirect {
        pointer: ValuePiece, // Register or stack location carrying the indirect value address.
        copy_offset: Option<u32>, // Optional caller-owned stack copy offset for indirect arguments.
    },
}

impl ValueStorage {
    pub(crate) fn pieces(&self) -> &[ValuePiece] {
        match self {
            Self::Direct(pieces) => pieces,
            Self::Indirect { pointer, .. } => std::slice::from_ref(pointer),
        }
    }

    pub(crate) fn is_indirect(&self) -> bool {
        matches!(self, Self::Indirect { .. })
    }
}

pub(crate) fn pointer_piece(pointer: IndirectPointerLocation) -> ValuePiece {
    ValuePiece {
        location: match pointer {
            IndirectPointerLocation::Register(register) => WordLocation::Register(register),
            IndirectPointerLocation::Stack {
                stack_byte_offset, ..
            } => WordLocation::Stack(stack_byte_offset),
        },
        value_byte_offset: 0,
        byte_size: 8,
    }
}

pub(crate) fn value_storage(
    placement: &ValuePlacement,
    byte_size: u32,
) -> Result<ValueStorage, Error> {
    if !is_borrowed(placement.shape.class)
        && let [
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset,
                byte_size: extent,
                alignment,
            },
        ] = placement.locations.as_slice()
    {
        if *extent != byte_size || !alignment.is_power_of_two() {
            return Err(Error::UnsupportedValueTransport);
        }
        return Ok(ValueStorage::Indirect {
            pointer: pointer_piece(*pointer),
            copy_offset: *copy_stack_byte_offset,
        });
    }
    Ok(ValueStorage::Direct(value_pieces(placement, byte_size)?))
}

pub(crate) fn is_borrowed(class: ValueClass) -> bool {
    matches!(
        class,
        ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
    )
}

pub(crate) fn value_pieces(
    placement: &ValuePlacement,
    byte_size: u32,
) -> Result<Vec<ValuePiece>, Error> {
    let mut pieces = Vec::new();
    for location in &placement.locations {
        match *location {
            ValueLocation::Register {
                register,
                value_byte_offset,
                byte_size,
            } if matches!(byte_size, 1 | 2 | 4 | 8) => {
                pieces.push(ValuePiece {
                    location: WordLocation::Register(register),
                    value_byte_offset,
                    byte_size: byte_size as u8,
                });
            }
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset,
                byte_size,
                ..
            } => {
                let mut remaining = byte_size;
                let mut copied = 0_u32;
                while remaining != 0 {
                    let width = widest_word(remaining)?;
                    pieces.push(ValuePiece {
                        location: WordLocation::Stack(frame_offset(stack_byte_offset, copied)?),
                        value_byte_offset: frame_offset(value_byte_offset, copied)?,
                        byte_size: width as u8,
                    });
                    copied = frame_offset(copied, width)?;
                    remaining -= width;
                }
            }
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset: None,
                ..
            } if is_borrowed(placement.shape.class) => {
                pieces.push(ValuePiece {
                    location: match pointer {
                        IndirectPointerLocation::Register(register) => {
                            WordLocation::Register(register)
                        }
                        IndirectPointerLocation::Stack {
                            stack_byte_offset, ..
                        } => WordLocation::Stack(stack_byte_offset),
                    },
                    value_byte_offset: 0,
                    byte_size: 8,
                });
            }
            _ => return Err(Error::UnsupportedValueTransport),
        }
    }
    pieces.sort_by_key(|piece| piece.value_byte_offset);
    let mut end = 0_u32;
    for piece in &pieces {
        if piece.value_byte_offset != end {
            return Err(Error::UnsupportedValueTransport);
        }
        end = frame_offset(end, u32::from(piece.byte_size))?;
    }
    if end != byte_size {
        return Err(Error::UnsupportedValueTransport);
    }
    Ok(pieces)
}

pub(crate) fn allocate_value(cursor: &mut u32, byte_size: u32) -> Result<u32, Error> {
    *cursor = cursor
        .checked_add(7)
        .map(|value| value & !7)
        .ok_or(Error::FrameOverflow)?;
    let offset = *cursor;
    *cursor = frame_offset(*cursor, byte_size)?;
    Ok(offset)
}

pub(crate) fn allocate_word(cursor: &mut u32) -> Result<u32, Error> {
    allocate_value(cursor, 8)
}

pub(crate) struct Encoding {
    pub(crate) architecture: Architecture, // Target architecture for byte emission.
    pub(crate) model: &'static ValidatedPhysicalRegisterModel, // Validated physical register model for the target.
    pub(crate) scratch: MachineRegister, // Primary volatile scratch register for value moves.
    pub(crate) address_scratch: MachineRegister, // Secondary volatile scratch register for address calculation.
    pub(crate) aligned_homes: Vec<AlignedHome>, // Over-aligned (>16-byte) frame intervals requiring dynamic masking.
}

pub(crate) struct AlignedHome {
    pub(crate) offset: u32, // Unmasked base byte offset of the over-aligned interval in the frame.
    pub(crate) byte_size: u32, // Logical payload byte size of the value stored in this interval.
    pub(crate) alignment: u16, // Required power-of-two byte alignment (>16).
}

pub(crate) fn allocate_home(
    cursor: &mut u32,
    byte_size: u32,
    alignment: u16,
    homes: &mut Vec<AlignedHome>,
) -> Result<u32, Error> {
    if !alignment.is_power_of_two() {
        return Err(Error::UnsupportedValueTransport);
    }
    let base_alignment = u32::from(alignment.clamp(8, 16));
    *cursor = cursor
        .checked_add(base_alignment - 1)
        .map(|offset| offset & !(base_alignment - 1))
        .ok_or(Error::FrameOverflow)?;
    let offset = *cursor;
    *cursor = cursor
        .checked_add(byte_size)
        .and_then(|end| end.checked_add(u32::from(alignment.saturating_sub(16))))
        .ok_or(Error::FrameOverflow)?;
    if alignment > 16 {
        homes.push(AlignedHome {
            offset,
            byte_size,
            alignment,
        });
    }
    Ok(offset)
}

impl Encoding {
    pub(crate) fn view(&self, register: MachineRegister) -> Result<RegisterViewId, Error> {
        if register.architecture() != self.architecture {
            return Err(Error::Encoding);
        }
        let name = match register {
            MachineRegister::Aarch64X(number) if number < 31 => format!("x{number}"),
            MachineRegister::Aarch64V(number) if number < 32 => format!("d{number}"),
            MachineRegister::X86Xmm(number) if number < 16 => format!("xmm{number}"),
            register if register.architecture() == Architecture::X86_64 => {
                let names = [
                    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10",
                    "r11", "r12", "r13", "r14", "r15",
                ];
                let name = names
                    .get(usize::from(register.codec_index()))
                    .ok_or(Error::Encoding)?;
                if *name == "rsp" {
                    return Err(Error::Encoding);
                }
                (*name).to_owned()
            }
            _ => return Err(Error::Encoding),
        };
        self.model
            .model()
            .view_named(&name)
            .map(|view| view.id)
            .ok_or(Error::Encoding)
    }

    pub(crate) fn memory(
        &self,
        bytes: &mut AdapterInstructions,
        register: MachineRegister,
        offset: u32,
        size: u8,
        load: bool,
    ) -> Result<(), Error> {
        self.view(register)?;
        self.validate_memory(register, offset, size)?;
        if self.architecture == Architecture::Aarch64 && !load && register == self.address_scratch {
            return Err(Error::Encoding);
        }
        if let Some(home) = self
            .aligned_homes
            .iter()
            .find(|home| offset >= home.offset && offset - home.offset < home.byte_size)
        {
            if offset - home.offset + u32::from(size) > home.byte_size
                || (!load && register == self.address_scratch)
            {
                return Err(Error::Encoding);
            }
            self.address_register(bytes, self.address_scratch, offset)?;
            bytes.push(AdapterOperation::PointerMemory {
                register,
                base: self.address_scratch,
                offset: 0,
                size,
                load,
            });
        } else {
            bytes.push(AdapterOperation::FrameMemory {
                register,
                offset,
                size,
                load,
                scratch: self.address_scratch,
            });
        }
        Ok(())
    }

    fn validate_memory(
        &self,
        register: MachineRegister,
        offset: u32,
        size: u8,
    ) -> Result<(), Error> {
        let valid_width = match register {
            MachineRegister::Aarch64V(_) | MachineRegister::X86Xmm(_) => matches!(size, 4 | 8 | 16),
            _ => matches!(size, 1 | 2 | 4 | 8),
        };
        if !valid_width
            || match self.architecture {
                Architecture::X86_64 => offset > i32::MAX as u32,
                // Scalar transfers can form the exact byte address in the reserved scratch.
                // The full-width vector transfer still requires a naturally aligned slot.
                Architecture::Aarch64 => size == 16 && !offset.is_multiple_of(u32::from(size)),
                Architecture::Wasm32 | Architecture::Wasm64 => true,
            }
        {
            return Err(Error::Encoding);
        }
        Ok(())
    }

    pub(crate) fn address(
        &self,
        bytes: &mut AdapterInstructions,
        offset: u32,
    ) -> Result<(), Error> {
        self.address_register(bytes, self.scratch, offset)
    }

    pub(crate) fn address_register(
        &self,
        bytes: &mut AdapterInstructions,
        register: MachineRegister,
        offset: u32,
    ) -> Result<(), Error> {
        self.view(register)?;
        let operation = if let Some(home) = self
            .aligned_homes
            .iter()
            .find(|home| offset >= home.offset && offset - home.offset < home.byte_size)
        {
            AdapterOperation::AlignedFrameAddress {
                register,
                offset: home.offset,
                alignment: home.alignment,
                member: offset - home.offset,
            }
        } else {
            AdapterOperation::FrameAddress { register, offset }
        };
        bytes.push(operation);
        Ok(())
    }

    pub(crate) fn constant(
        &self,
        bytes: &mut AdapterInstructions,
        value: u64,
    ) -> Result<(), Error> {
        self.view(self.scratch)?;
        bytes.push(AdapterOperation::Constant {
            register: self.scratch,
            value,
        });
        Ok(())
    }

    pub(crate) fn place_address(
        &self,
        bytes: &mut AdapterInstructions,
        location: WordLocation,
        offset: u32,
    ) -> Result<(), Error> {
        match location {
            WordLocation::Register(register) => self.address_register(bytes, register, offset),
            WordLocation::Stack(destination) => {
                self.address(bytes, offset)?;
                self.memory(bytes, self.scratch, destination, 8, false)
            }
        }
    }

    pub(crate) fn pointer_memory(
        &self,
        bytes: &mut AdapterInstructions,
        offset: u32,
        size: u8,
        load: bool,
    ) -> Result<(), Error> {
        self.view(self.scratch)?;
        self.validate_memory(self.scratch, offset, size)?;
        if self.architecture == Architecture::Aarch64 && self.scratch == self.address_scratch {
            return Err(Error::Encoding);
        }
        self.view(self.address_scratch)?;
        bytes.push(AdapterOperation::PointerMemory {
            register: self.scratch,
            base: self.address_scratch,
            offset,
            size,
            load,
        });
        Ok(())
    }

    pub(crate) fn copy_indirect(
        &self,
        bytes: &mut AdapterInstructions,
        snapshot: u32,
        pointer: u32,
        extent: u32,
        load: bool,
    ) -> Result<(), Error> {
        self.copy_indirect_at(bytes, snapshot, pointer, 0, extent, load)
    }

    pub(crate) fn copy_indirect_at(
        &self,
        bytes: &mut AdapterInstructions,
        snapshot: u32,
        pointer: u32,
        member: u32,
        extent: u32,
        load: bool,
    ) -> Result<(), Error> {
        let mut offset = 0_u32;
        while offset < extent {
            let size = widest_word(extent - offset)?;
            let slot = frame_offset(snapshot, offset)?;
            if !load {
                self.memory(bytes, self.scratch, slot, size as u8, true)?;
            }
            self.memory(bytes, self.address_scratch, pointer, 8, true)?;
            self.pointer_memory(bytes, frame_offset(member, offset)?, size as u8, load)?;
            if load {
                self.memory(bytes, self.scratch, slot, size as u8, false)?;
            }
            offset = frame_offset(offset, size)?;
        }
        Ok(())
    }

    pub(crate) fn distribute_argument_memory(
        &self,
        bytes: &mut AdapterInstructions,
        storage: &ValueStorage,
        snapshot: u32,
        extent: u32,
    ) -> Result<(), Error> {
        match storage {
            ValueStorage::Direct(pieces) => {
                for piece in pieces {
                    if let WordLocation::Stack(offset) = piece.location {
                        self.copy_word(
                            bytes,
                            frame_offset(snapshot, piece.value_byte_offset)?,
                            offset,
                            piece.byte_size,
                        )?;
                    }
                }
                Ok(())
            }
            ValueStorage::Indirect {
                pointer,
                copy_offset,
            } => {
                let destination = if let Some(destination) = copy_offset {
                    let mut offset = 0;
                    while offset < extent {
                        let size = widest_word(extent - offset)?;
                        self.copy_word(
                            bytes,
                            frame_offset(snapshot, offset)?,
                            frame_offset(*destination, offset)?,
                            size as u8,
                        )?;
                        offset = frame_offset(offset, size)?;
                    }
                    *destination
                } else {
                    snapshot
                };
                if matches!(pointer.location, WordLocation::Stack(_)) {
                    self.place_address(bytes, pointer.location, destination)?;
                }
                Ok(())
            }
        }
    }

    pub(crate) fn distribute_argument_registers(
        &self,
        bytes: &mut AdapterInstructions,
        storage: &ValueStorage,
        snapshot: u32,
        address_scratch_only: bool,
    ) -> Result<(), Error> {
        match storage {
            ValueStorage::Direct(pieces) => {
                for piece in pieces {
                    if let WordLocation::Register(register) = piece.location
                        && (register == self.address_scratch) == address_scratch_only
                    {
                        self.memory(
                            bytes,
                            register,
                            frame_offset(snapshot, piece.value_byte_offset)?,
                            piece.byte_size,
                            true,
                        )?;
                    }
                }
                Ok(())
            }
            ValueStorage::Indirect {
                pointer,
                copy_offset,
            } => {
                if let WordLocation::Register(register) = pointer.location
                    && (register == self.address_scratch) == address_scratch_only
                {
                    let destination = copy_offset.unwrap_or(snapshot);
                    self.address_register(bytes, register, destination)?;
                }
                Ok(())
            }
        }
    }

    #[allow(dead_code)]
    pub(crate) fn distribute_argument(
        &self,
        bytes: &mut AdapterInstructions,
        storage: &ValueStorage,
        snapshot: u32,
        extent: u32,
    ) -> Result<(), Error> {
        match storage {
            ValueStorage::Direct(pieces) => self.distribute(bytes, pieces, snapshot),
            ValueStorage::Indirect {
                pointer,
                copy_offset,
            } => {
                let destination = if let Some(destination) = copy_offset {
                    let mut offset = 0;
                    while offset < extent {
                        let size = widest_word(extent - offset)?;
                        self.copy_word(
                            bytes,
                            frame_offset(snapshot, offset)?,
                            frame_offset(*destination, offset)?,
                            size as u8,
                        )?;
                        offset = frame_offset(offset, size)?;
                    }
                    *destination
                } else {
                    snapshot
                };
                self.place_address(bytes, pointer.location, destination)
            }
        }
    }

    pub(crate) fn capture_registers(
        &self,
        bytes: &mut AdapterInstructions,
        pieces: &[ValuePiece],
        snapshot: u32,
    ) -> Result<(), Error> {
        for piece in pieces {
            if let WordLocation::Register(register) = piece.location {
                self.memory(
                    bytes,
                    register,
                    frame_offset(snapshot, piece.value_byte_offset)?,
                    piece.byte_size,
                    false,
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn capture_stack(
        &self,
        bytes: &mut AdapterInstructions,
        pieces: &[ValuePiece],
        snapshot: u32,
        bias: u32,
    ) -> Result<(), Error> {
        for piece in pieces {
            if let WordLocation::Stack(offset) = piece.location {
                self.copy_word(
                    bytes,
                    frame_offset(bias, offset)?,
                    frame_offset(snapshot, piece.value_byte_offset)?,
                    piece.byte_size,
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn distribute(
        &self,
        bytes: &mut AdapterInstructions,
        pieces: &[ValuePiece],
        snapshot: u32,
    ) -> Result<(), Error> {
        for piece in pieces {
            if let WordLocation::Stack(offset) = piece.location {
                self.copy_word(
                    bytes,
                    frame_offset(snapshot, piece.value_byte_offset)?,
                    offset,
                    piece.byte_size,
                )?;
            }
        }
        for piece in pieces {
            if let WordLocation::Register(register) = piece.location {
                self.memory(
                    bytes,
                    register,
                    frame_offset(snapshot, piece.value_byte_offset)?,
                    piece.byte_size,
                    true,
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn copy_word(
        &self,
        bytes: &mut AdapterInstructions,
        source: u32,
        destination: u32,
        size: u8,
    ) -> Result<(), Error> {
        self.memory(bytes, self.scratch, source, size, true)?;
        self.memory(bytes, self.scratch, destination, size, false)
    }
}
