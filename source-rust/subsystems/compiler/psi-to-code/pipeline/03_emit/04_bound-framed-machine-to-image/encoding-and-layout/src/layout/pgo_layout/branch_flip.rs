//! Conditional branch sense inversion and local control-alternative overrides
//! for PGO hot/cold basic-block layout.
//!
//! When PGO layout turns a hot taken conditional branch into a 0-cycle
//! fallthrough, we flip the conditional predicate (`je <-> jne`, `b.lt <-> b.ge`,
//! `cbz <-> cbnz`, etc.) and derive the exact inverted `EncodedControlAlternatives`
//! so `frame_application::patch_branches` and `relative_branches` validate and
//! patch the inverted branch with zero changes to `EncodedControlIndex`.

use machine_code::{
    BranchDisplacementField, EncodedBranchAlternative, EncodedControlAlternatives,
    EncodedControlIndex, FunctionFragmentConditionalBranchPredicate as Predicate,
};
use selected_instructions::{MachineAlternativeFamily as Family, SelectedInstructionId};
use target::Architecture;

/// Control-alternative lookup that layers inverted guards and rotated backedges
/// over the immutable `EncodedControlIndex` issued by stage 11.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedControls {
    base: EncodedControlIndex,
    fallthrough_guards: Vec<SelectedInstructionId>,
    overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
}

impl ResolvedControls {
    pub(crate) fn unchanged(base: EncodedControlIndex) -> Self {
        Self {
            base,
            overrides: Vec::new(),
            fallthrough_guards: Vec::new(),
        }
    }

    pub(crate) fn with_overrides(
        base: EncodedControlIndex,
        mut overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
    ) -> Self {
        overrides.sort_unstable_by_key(|(id, _)| *id);
        Self {
            base,
            overrides,
            fallthrough_guards: Vec::new(),
        }
    }

    /// Layout only flips conditionals. A rotated backedge replaces a distinct
    /// unconditional jump, so its instruction cannot already have an override.
    pub(crate) fn extend_backedges(
        &mut self,
        backedges: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
    ) {
        if !backedges.is_empty() {
            self.overrides.extend(backedges);
            self.overrides
                .sort_unstable_by_key(|(instruction, _)| *instruction);
            debug_assert!(self.overrides.windows(2).all(|pair| pair[0].0 != pair[1].0));
        }
    }

    /// A zero-width conditional needs the proof produced by the bounds
    /// pass, independently re-established during frame validation.
    pub(crate) fn record_fallthrough_guard(&mut self, instruction: SelectedInstructionId) {
        self.fallthrough_guards.push(instruction);
    }

    pub(crate) fn is_fallthrough_guard(&self, instruction: SelectedInstructionId) -> bool {
        self.fallthrough_guards.contains(&instruction)
    }

    pub(crate) fn get(
        &self,
        instruction: SelectedInstructionId,
    ) -> Option<&EncodedControlAlternatives> {
        if let Ok(idx) = self
            .overrides
            .binary_search_by_key(&instruction, |(id, _)| *id)
        {
            return Some(&self.overrides[idx].1);
        }
        self.base.get(instruction)
    }
}

pub(crate) const fn invert_predicate(predicate: Predicate) -> Predicate {
    match predicate {
        Predicate::NonZeroV1 => Predicate::ZeroV1,
        Predicate::ZeroV1 => Predicate::NonZeroV1,
        Predicate::BranchIfNonZeroI64V1 => Predicate::BranchIfZeroI64V1,
        Predicate::BranchIfZeroI64V1 => Predicate::BranchIfNonZeroI64V1,
        Predicate::U64LessThanV1 => Predicate::U64GreaterOrEqualV1,
        Predicate::U64GreaterOrEqualV1 => Predicate::U64LessThanV1,
        Predicate::I64LessThanV1 => Predicate::I64GreaterOrEqualV1,
        Predicate::I64GreaterOrEqualV1 => Predicate::I64LessThanV1,
        Predicate::U64LessOrEqualV1 => Predicate::U64GreaterThanV1,
        Predicate::U64GreaterThanV1 => Predicate::U64LessOrEqualV1,
    }
}

pub(crate) const fn family_for_predicate(predicate: Predicate) -> Family {
    match predicate {
        Predicate::NonZeroV1 => Family::ConditionalBranchNonZero,
        Predicate::ZeroV1 => Family::ConditionalBranchZero,
        Predicate::BranchIfNonZeroI64V1 => Family::BranchIfNonZeroI64,
        Predicate::BranchIfZeroI64V1 => Family::BranchIfZeroI64,
        Predicate::U64LessThanV1 => Family::ConditionalBranchU64LessThan,
        Predicate::I64LessThanV1 => Family::ConditionalBranchI64LessThan,
        Predicate::U64GreaterOrEqualV1 => Family::ConditionalBranchU64GreaterOrEqual,
        Predicate::I64GreaterOrEqualV1 => Family::ConditionalBranchI64GreaterOrEqual,
        Predicate::U64LessOrEqualV1 => Family::ConditionalBranchU64LessOrEqual,
        Predicate::U64GreaterThanV1 => Family::ConditionalBranchU64GreaterThan,
    }
}

pub(crate) fn invert_control_alternatives(
    architecture: Architecture,
    original: &EncodedControlAlternatives,
    flipped_predicate: Predicate,
) -> Option<EncodedControlAlternatives> {
    let flipped_family = family_for_predicate(flipped_predicate);
    let baseline = invert_branch_alternative(architecture, &original.baseline, flipped_family)?;
    let widened = match &original.widened {
        Some(w) => Some(invert_branch_alternative(architecture, w, flipped_family)?),
        None => None,
    };
    let shortened = match &original.shortened {
        Some(s) => Some(invert_branch_alternative(architecture, s, flipped_family)?),
        None => None,
    };
    Some(EncodedControlAlternatives {
        baseline,
        widened,
        shortened,
    })
}

fn invert_branch_alternative(
    architecture: Architecture,
    alt: &EncodedBranchAlternative,
    flipped_family: Family,
) -> Option<EncodedBranchAlternative> {
    let mut bytes = alt.bytes.clone();
    match (architecture, alt.field) {
        (Architecture::X86_64, BranchDisplacementField::Relative8) => {
            // Short `jcc rel8`: [0x70..=0x7f, 0x00]. Flipping bit 0 inverts the condition.
            if bytes.len() != 2 || !(0x70..=0x7f).contains(&bytes[0]) {
                return None;
            }
            bytes[0] ^= 1;
        }
        (Architecture::X86_64, BranchDisplacementField::Relative32) => {
            // Near `jcc rel32`: [0x0f, 0x80..=0x8f, 0, 0, 0, 0]. Flipping bit 0 of byte 1 inverts.
            if bytes.len() != 6 || bytes[0] != 0x0f || !(0x80..=0x8f).contains(&bytes[1]) {
                return None;
            }
            bytes[1] ^= 1;
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Conditional19) => {
            if bytes.len() != 4 {
                return None;
            }
            let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            let flipped = invert_aarch64_cond_word(word)?;
            bytes.copy_from_slice(&flipped.to_le_bytes());
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Branch26) => {
            // Widened conditional pair: word 0 is inverted short conditional over word 1 (`b imm26`).
            if bytes.len() != 8 {
                return None;
            }
            let word0 = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            let flipped0 = invert_aarch64_cond_word(word0)?;
            bytes[0..4].copy_from_slice(&flipped0.to_le_bytes());
        }
        _ => return None,
    }
    let mut inverted = alt.clone();
    inverted.alternative.family = flipped_family;
    inverted.bytes = bytes;
    Some(inverted)
}

fn invert_aarch64_cond_word(word: u32) -> Option<u32> {
    // `b.<cond> imm19`: top 8 bits = 0x54, bit 4 = 0. Condition is bits 3..0; XOR 1 inverts.
    if (word & 0xff00_0010) == 0x5400_0000 {
        return Some(word ^ 1);
    }
    // `cbz` / `cbnz` (32-bit `0x34`/`0x35` or 64-bit `0xb4`/`0xb5`): bit 24 distinguishes cbz vs cbnz.
    if (word & 0x7e00_0000) == 0x3400_0000 {
        return Some(word ^ (1 << 24));
    }
    None
}
