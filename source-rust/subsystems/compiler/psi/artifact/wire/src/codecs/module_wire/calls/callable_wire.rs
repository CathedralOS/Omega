// Wire tag codec for `TargetMachineCallable` (local machine vs. boundary machine reference).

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

// Writing a fixed 1-byte tag and 8-byte `Id` into `Writer` is infallible, so callers that cannot
// fail can skip error propagation.
pub(crate) fn encode_callable(writer: &mut Writer, callable: TargetMachineCallable) {
    let _ = Callable::write(writer, &callable);
}

pub(crate) fn decode_callable(
    reader: &mut Reader<'_>,
) -> Result<TargetMachineCallable, CodecError> {
    Callable::read(reader)
}
