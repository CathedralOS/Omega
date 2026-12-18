// Shared bit-flip, scratch-aliasing, and input-sharing conformance sweep for ISA encoded-scalar codecs.

use register_model::RegisterViewId;
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedInstructionKind,
};

const fn kind(load: bool) -> SelectedInstructionKind {
    if load {
        SelectedInstructionKind::LoadEncodedScalar
    } else {
        SelectedInstructionKind::StoreEncodedScalar
    }
}

const fn alternative(load: bool) -> MachineAlternativeKey {
    MachineAlternativeKey {
        family: if load {
            MachineAlternativeFamily::LoadEncodedScalar
        } else {
            MachineAlternativeFamily::StoreEncodedScalar
        },
        variant: 0,
    }
}

fn emit<E: std::fmt::Debug>(
    encode: &impl Fn(
        SelectedInstructionKind,
        MachineAlternativeKey,
        &[RegisterViewId; 6],
    ) -> Result<Vec<u8>, E>,
    load: bool,
    operands: &[RegisterViewId; 6],
) -> Vec<u8> {
    encode(kind(load), alternative(load), operands).expect("admitted operands must encode")
}

pub fn rejects_every_single_bit_mutation<E: std::fmt::Debug>(
    operands: [RegisterViewId; 6],
    encode: impl Fn(
        SelectedInstructionKind,
        MachineAlternativeKey,
        &[RegisterViewId; 6],
    ) -> Result<Vec<u8>, E>,
    refused: impl Fn(
        SelectedInstructionKind,
        MachineAlternativeKey,
        &[RegisterViewId; 6],
        &[u8],
    ) -> bool,
) {
    for load in [true, false] {
        let kind = kind(load);
        let alternative = alternative(load);
        let encoded = emit(&encode, load, &operands);
        // Every single-bit flip in the emitted instruction stream must be rejected by the validator.
        for bit in 0..encoded.len() * 8 {
            let mut changed = encoded.clone();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert!(
                refused(kind, alternative, &operands, &changed),
                "{kind:?} bit {bit}"
            );
        }
        // Loads take 2 inputs (`address`, `codec`) + 4 scratch registers; stores take 3 inputs
        // (`address`, `codec`, `value`) + 3 scratch registers. A scratch register aliasing any
        // earlier operand would clobber live state mid-loop and must fail both encode and validate.
        let input_count = if load { 2 } else { 3 };
        for scratch in input_count..6 {
            for prior in 0..scratch {
                let mut aliased = operands;
                aliased[scratch] = operands[prior];
                assert!(
                    encode(kind, alternative, &aliased).is_err(),
                    "{kind:?} scratch {scratch} aliases operand {prior}"
                );
                assert!(
                    refused(kind, alternative, &aliased, &encoded),
                    "{kind:?} scratch {scratch} aliasing operand {prior} was accepted"
                );
            }
        }
        // Read-only inputs may safely alias one another because the loop never overwrites them.
        for input in 1..input_count {
            let mut shared = operands;
            shared[input] = operands[0];
            let encoded = emit(&encode, load, &shared);
            assert!(
                !refused(kind, alternative, &shared, &encoded),
                "{kind:?} shared input {input} was refused"
            );
        }
    }
}
