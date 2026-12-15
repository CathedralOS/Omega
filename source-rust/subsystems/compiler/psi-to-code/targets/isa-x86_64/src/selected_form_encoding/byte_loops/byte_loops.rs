use super::emit::{
    append_inc, append_indexed_byte_load, append_indexed_displacement, append_jcc_rel32,
    append_jmp_rel32, append_self_clear, append_self_test, assemble_labeled_stream, modrm, rex,
    rex64, rr64,
};
use super::request_validation::{byte_loop_registers, guard_canonical, resolve_registers};
use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
    canonical_effects_encoding,
};
use encoded_scalar_plan::{Step, plan as encoded_scalar_plan};
use selected_instructions::ByteSequencePredicate;

const CC_B: u8 = 0x82;
const CC_AE: u8 = 0x83;
const CC_E: u8 = 0x84;
const CC_NE: u8 = 0x85;
const CC_A: u8 = 0x87;

fn check_canonical(expected: &[u8], actual: &[u8]) -> Result<(), Error> {
    if actual != expected {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

pub(super) mod copy_bytes;

pub(super) mod zero_bytes;

pub(super) mod compare_byte_sequences;

pub(super) mod scan_byte_sequence;

pub(super) mod encoded_scalar;
