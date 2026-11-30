use super::super::super::super::CodecError;
use super::super::super::super::wire::{Reader, Writer};
use super::super::super::super::wire_fields::{Field, Id, wire_enum};
use terminal_psi::TargetMachineCallable;

wire_enum! {
    Callable: TargetMachineCallable, "TargetMachineCallable" {
        1 => Machine(machine: Id),
        2 => Boundary(boundary: Id),
    }
}

pub(crate) fn encode_callable(writer: &mut Writer, callable: TargetMachineCallable) {
    let _ = Callable::write(writer, &callable);
}

pub(crate) fn decode_callable(
    reader: &mut Reader<'_>,
) -> Result<TargetMachineCallable, CodecError> {
    Callable::read(reader)
}
