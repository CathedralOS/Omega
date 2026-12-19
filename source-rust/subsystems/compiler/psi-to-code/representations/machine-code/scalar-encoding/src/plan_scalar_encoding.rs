#![deny(clippy::wildcard_enum_match_arm)]
// Target-neutral step program for variable-width encoded scalar loads and stores.
//
// We define the `Step` vocabulary and fixed-length `load_plan` / `store_plan`
// sequences that both x86-64 and AArch64 lower when realizing `LoadEncodedScalar`
// and `StoreEncodedScalar`. A load walks the admitted byte count from high byte
// down to low byte, sign-extending the leading byte when the codec word marks
// the scalar signed and shifting each subsequent byte in from the low end; a
// store walks low-to-high under the same byte count, shifting the payload right
// by 8 bits per iteration. Each ISA supplies only its concrete instruction
// encodings and terminal load step, resolving step-index branch targets in its
// own stream unit (bytes on x86-64, 32-bit words on AArch64).

// We keep the byte-loop program in one shared crate so architectures with
// different instruction widths and condition-flag rules cannot drift in the byte
// addresses they touch, the endianness order in which they walk multi-byte
// scalars, or how signed and unsigned widths extend into a 64-bit destination
// register. That reduces each ISA backend to a direct one-to-one step encoder
// and validator.

// `isa-aarch64` and `isa-x86_64` consume `Step`, `load_plan`, `store_plan`, and
// `plan` in their `selected_form_encoding` modules. Under the `test-support`
// feature, `harness` provides the shared single-bit-flip and scratch-aliasing
// conformance sweep.
#![forbid(unsafe_code)]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Zero(u8),
    Copy(u8, u8),
    ByteCount(u8, u8),
    SubOne(u8),
    AddOne(u8),
    LoadByte(u8, u8, u8),
    StoreByte(u8, u8, u8),
    SignByte(u8),
    ShiftLeft8(u8),
    ShiftRight8(u8),
    Or(u8, u8),
    Compare(u8, u8),
    TestSigned(u8, usize), // Target is a step index in the enclosing plan, not a byte offset.
    ZeroBranch(u8, usize), // Target is a step index in the enclosing plan.
    LessBranch(usize),     // Target is a step index in the enclosing plan.
    Branch(usize),         // Target is a step index in the enclosing plan.
}

pub const LOAD_STEPS: usize = 16;
pub const STORE_STEPS: usize = 8;

pub const fn load_plan(registers: [u8; 6], finish: Step) -> [Step; LOAD_STEPS] {
    let [address, codec, cursor, count, byte, result] = registers;
    [
        Step::ByteCount(count, codec),           // 0
        Step::Copy(cursor, count),               // 1
        Step::Zero(byte),                        // 2
        Step::Zero(result),                      // 3
        Step::SubOne(cursor), // 4: start at the most-significant byte (`count - 1`).
        Step::LoadByte(result, address, cursor), // 5
        Step::TestSigned(codec, 8), // 6: unsigned scalars skip `SignByte` at step 7.
        Step::SignByte(result), // 7
        Step::ZeroBranch(cursor, 15), // 8: 1-byte scalar already done; jump to `finish`.
        Step::SubOne(cursor), // 9: loop header for remaining lower bytes.
        Step::ShiftLeft8(result), // 10
        Step::LoadByte(byte, address, cursor), // 11
        Step::Or(result, byte), // 12
        Step::ZeroBranch(cursor, 15), // 13: exit once byte 0 has been folded in.
        Step::Branch(9),      // 14
        finish,               // 15
    ]
}

pub const fn store_plan(registers: [u8; 6]) -> [Step; STORE_STEPS] {
    let [address, codec, value, cursor, count, payload] = registers;
    [
        Step::Zero(cursor),            // 0: start at the least-significant byte (`0`).
        Step::ByteCount(count, codec), // 1
        Step::Copy(payload, value),    // 2
        Step::StoreByte(payload, address, cursor), // 3: loop header.
        Step::ShiftRight8(payload),    // 4
        Step::AddOne(cursor),          // 5
        Step::Compare(cursor, count),  // 6
        Step::LessBranch(3),           // 7
    ]
}

pub fn plan(load: bool, registers: [u8; 6], finish: Step) -> Vec<Step> {
    if load {
        load_plan(registers, finish).to_vec()
    } else {
        store_plan(registers).to_vec()
    }
}

#[cfg(feature = "test-support")]
pub mod harness;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_array_const_plans_match_vec_plan() {
        const REGS: [u8; 6] = [0, 1, 2, 3, 4, 5];
        const FINISH: Step = Step::Copy(0, 5);
        const LOAD: [Step; LOAD_STEPS] = load_plan(REGS, FINISH);
        const STORE: [Step; STORE_STEPS] = store_plan(REGS);
        assert_eq!(plan(true, REGS, FINISH), LOAD.to_vec());
        assert_eq!(plan(false, REGS, FINISH), STORE.to_vec());
    }
}
