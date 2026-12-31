// Conditional branch predicate/opcode inversion and local `ResolvedControls` override lookup for `pgo_layout`.

use machine_code::{
    BranchDisplacementField, EncodedBranchAlternative, EncodedControlAlternatives,
    EncodedControlIndex, ResolvedConditionalBranchPredicate as Predicate,
};
use selected_instructions::{MachineAlternativeFamily as Family, SelectedInstructionId};
use target::Architecture;

/// Control-alternative lookup that layers inverted guards and rotated backedges
/// over the immutable `EncodedControlIndex` issued by stage 11.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ResolvedControls<'a> {
    base: std::borrow::Cow<'a, EncodedControlIndex>, // Borrowed from stage 11 on the hot path; owned only for retained branch-origin records.
    fallthrough_guards: Vec<SelectedInstructionId>, // Sorted, deduplicated zero-width guards proved by bounds pass.
    overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)>, // Sorted by instruction ID; inverted conditionals + rotated backedges.
}

impl<'a> ResolvedControls<'a> {
    pub(crate) fn unchanged(base: &'a EncodedControlIndex) -> Self {
        Self {
            base: std::borrow::Cow::Borrowed(base),
            overrides: Vec::new(),
            fallthrough_guards: Vec::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn unchanged_owned(base: EncodedControlIndex) -> ResolvedControls<'static> {
        ResolvedControls {
            base: std::borrow::Cow::Owned(base),
            overrides: Vec::new(),
            fallthrough_guards: Vec::new(),
        }
    }

    pub(crate) fn with_overrides(
        base: &'a EncodedControlIndex,
        mut overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
    ) -> Self {
        if !overrides.is_sorted_by_key(|(id, _)| *id) {
            overrides.sort_unstable_by_key(|(id, _)| *id);
        }
        Self {
            base: std::borrow::Cow::Borrowed(base),
            overrides,
            fallthrough_guards: Vec::new(),
        }
    }

    #[cfg(test)]
    pub(crate) fn with_overrides_owned(
        base: EncodedControlIndex,
        mut overrides: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
    ) -> ResolvedControls<'static> {
        if !overrides.is_sorted_by_key(|(id, _)| *id) {
            overrides.sort_unstable_by_key(|(id, _)| *id);
        }
        ResolvedControls {
            base: std::borrow::Cow::Owned(base),
            overrides,
            fallthrough_guards: Vec::new(),
        }
    }

    pub(crate) fn to_owned_clone(&self) -> ResolvedControls<'static> {
        ResolvedControls {
            base: std::borrow::Cow::Owned(self.base.as_ref().clone()),
            fallthrough_guards: self.fallthrough_guards.clone(),
            overrides: self.overrides.clone(),
        }
    }

    /// Layout only flips conditionals. A rotated backedge replaces a distinct
    /// unconditional jump, so its instruction cannot already have an override.
    pub(crate) fn extend_backedges(
        &mut self,
        mut backedges: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
    ) {
        if backedges.is_empty() {
            return;
        }
        if self.overrides.is_empty() {
            if !backedges.is_sorted_by_key(|(instruction, _)| *instruction) {
                backedges.sort_unstable_by_key(|(instruction, _)| *instruction);
            }
            self.overrides = backedges;
        } else {
            self.overrides.extend(backedges);
            if !self
                .overrides
                .is_sorted_by_key(|(instruction, _)| *instruction)
            {
                self.overrides
                    .sort_unstable_by_key(|(instruction, _)| *instruction);
            }
        }
        debug_assert!(self.overrides.windows(2).all(|pair| pair[0].0 != pair[1].0));
    }

    /// A zero-width conditional needs the proof produced by the bounds
    /// pass, independently re-established during frame validation.
    pub(crate) fn record_fallthrough_guard(&mut self, instruction: SelectedInstructionId) {
        if self
            .fallthrough_guards
            .last()
            .is_none_or(|&last| last < instruction)
        {
            self.fallthrough_guards.push(instruction);
        } else if let Err(position) = self.fallthrough_guards.binary_search(&instruction) {
            self.fallthrough_guards.insert(position, instruction);
        }
    }

    pub(crate) fn is_fallthrough_guard(&self, instruction: SelectedInstructionId) -> bool {
        !self.fallthrough_guards.is_empty()
            && self.fallthrough_guards.binary_search(&instruction).is_ok()
    }

    pub(crate) fn get(
        &self,
        instruction: SelectedInstructionId,
    ) -> Option<&EncodedControlAlternatives> {
        if !self.overrides.is_empty()
            && let Ok(index) = self
                .overrides
                .binary_search_by_key(&instruction, |(id, _)| *id)
        {
            return Some(&self.overrides[index].1);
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

#[inline]
fn can_invert_branch_alternative(
    architecture: Architecture,
    alt: &EncodedBranchAlternative,
) -> bool {
    let bytes = alt.bytes.as_slice();
    match (architecture, alt.field) {
        (Architecture::X86_64, BranchDisplacementField::Relative8) => {
            bytes.len() == 2 && (0x70..=0x7f).contains(&bytes[0])
        }
        (Architecture::X86_64, BranchDisplacementField::Relative32) => {
            bytes.len() == 6 && bytes[0] == 0x0f && (0x80..=0x8f).contains(&bytes[1])
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Conditional19) => {
            bytes.len() == 4
                && invert_aarch64_cond_word(u32::from_le_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3],
                ]))
                .is_some()
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Branch26) => {
            bytes.len() == 8
                && invert_aarch64_cond_word(u32::from_le_bytes([
                    bytes[0], bytes[1], bytes[2], bytes[3],
                ]))
                .is_some()
        }
        (
            Architecture::X86_64
            | Architecture::Aarch64
            | Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64,
            _,
        ) => false,
    }
}

/// Zero-allocation check matching `invert_control_alternatives(...).and_then(|inv| inv.matching(...)).is_some()`.
pub(crate) fn can_invert_matching_control_alternative(
    architecture: Architecture,
    original: &EncodedControlAlternatives,
    flipped_predicate: Predicate,
    mut current_alt: selected_instructions::MachineAlternativeKey,
    byte_len: usize,
) -> bool {
    if !can_invert_branch_alternative(architecture, &original.baseline) {
        return false;
    }
    if let Some(widened) = &original.widened
        && !can_invert_branch_alternative(architecture, widened)
    {
        return false;
    }
    if let Some(shortened) = &original.shortened
        && !can_invert_branch_alternative(architecture, shortened)
    {
        return false;
    }
    current_alt.family = family_for_predicate(flipped_predicate);
    let matches_flipped = |alt: &EncodedBranchAlternative| {
        let mut alt_key = alt.alternative;
        alt_key.family = current_alt.family;
        alt_key == current_alt && alt.bytes.len() == byte_len
    };
    matches_flipped(&original.baseline)
        || original.widened.as_ref().is_some_and(matches_flipped)
        || original.shortened.as_ref().is_some_and(matches_flipped)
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
    enum Patch {
        XorByte { index: usize },
        Aarch64Word0(u32),
    }

    let bytes = alt.bytes.as_slice();
    let patch = match (architecture, alt.field) {
        (Architecture::X86_64, BranchDisplacementField::Relative8) => {
            // Short `jcc rel8`: [0x70..=0x7f, 0x00]. Flipping bit 0 inverts the condition.
            if bytes.len() != 2 || !(0x70..=0x7f).contains(&bytes[0]) {
                return None;
            }
            Patch::XorByte { index: 0 }
        }
        (Architecture::X86_64, BranchDisplacementField::Relative32) => {
            // Near `jcc rel32`: [0x0f, 0x80..=0x8f, 0, 0, 0, 0]. Flipping bit 0 of byte 1 inverts.
            if bytes.len() != 6 || bytes[0] != 0x0f || !(0x80..=0x8f).contains(&bytes[1]) {
                return None;
            }
            Patch::XorByte { index: 1 }
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Conditional19) => {
            if bytes.len() != 4 {
                return None;
            }
            let word = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            Patch::Aarch64Word0(invert_aarch64_cond_word(word)?)
        }
        (Architecture::Aarch64, BranchDisplacementField::Aarch64Branch26) => {
            // Widened conditional pair: word 0 is inverted short conditional over word 1 (`b imm26`).
            if bytes.len() != 8 {
                return None;
            }
            let word0 = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
            Patch::Aarch64Word0(invert_aarch64_cond_word(word0)?)
        }
        _ => return None,
    };
    let mut inverted = alt.clone();
    inverted.alternative.family = flipped_family;
    match patch {
        Patch::XorByte { index } => inverted.bytes[index] ^= 1,
        Patch::Aarch64Word0(word) => inverted.bytes[0..4].copy_from_slice(&word.to_le_bytes()),
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use machine_code::SelectedFormDecodedFootprint;
    use selected_instructions::{MachineAlternativeKey, MachineEncodedEffects};

    fn empty_footprint() -> SelectedFormDecodedFootprint {
        SelectedFormDecodedFootprint {
            register_reads: Vec::new(),
            register_writes: Vec::new(),
            implicit_defs: Vec::new(),
            implicit_clobbers: Vec::new(),
            encoded: MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new()),
        }
    }

    fn alt(
        family: Family,
        field: BranchDisplacementField,
        bytes: Vec<u8>,
    ) -> EncodedBranchAlternative {
        EncodedBranchAlternative {
            alternative: MachineAlternativeKey { family, variant: 0 },
            bytes,
            field,
            field_offset: 0,
            reference_offset: 0,
            footprint: empty_footprint(),
        }
    }

    #[test]
    fn inverts_x86_and_aarch64_branches_and_rejects_malformed() {
        let x86 = EncodedControlAlternatives {
            baseline: alt(
                Family::ConditionalBranchU64LessThan,
                BranchDisplacementField::Relative32,
                vec![0x0f, 0x82, 0, 0, 0, 0],
            ),
            widened: None,
            shortened: Some(alt(
                Family::ConditionalBranchU64LessThan,
                BranchDisplacementField::Relative8,
                vec![0x72, 0],
            )),
        };
        let flipped =
            invert_control_alternatives(Architecture::X86_64, &x86, Predicate::U64GreaterOrEqualV1)
                .expect("valid x86 branch");
        assert_eq!(
            flipped.baseline.alternative.family,
            Family::ConditionalBranchU64GreaterOrEqual
        );
        assert_eq!(flipped.baseline.bytes, vec![0x0f, 0x83, 0, 0, 0, 0]);
        assert_eq!(flipped.shortened.as_ref().unwrap().bytes, vec![0x73, 0]);

        let mut wide_bytes = 0x5400_004a_u32.to_le_bytes().to_vec();
        wide_bytes.extend_from_slice(&0x1400_0000_u32.to_le_bytes());
        let aarch64_alternatives = EncodedControlAlternatives {
            baseline: alt(
                Family::BranchIfZeroI64,
                BranchDisplacementField::Aarch64Conditional19,
                0xb400_0005_u32.to_le_bytes().to_vec(),
            ),
            widened: Some(alt(
                Family::BranchIfZeroI64,
                BranchDisplacementField::Aarch64Branch26,
                wide_bytes,
            )),
            shortened: None,
        };
        let a64_flipped = invert_control_alternatives(
            Architecture::Aarch64,
            &aarch64_alternatives,
            Predicate::BranchIfNonZeroI64V1,
        )
        .expect("valid aarch64 branch");
        assert_eq!(
            a64_flipped.baseline.bytes,
            0xb500_0005_u32.to_le_bytes().to_vec()
        );
        assert_eq!(
            &a64_flipped.widened.as_ref().unwrap().bytes[0..4],
            &0x5400_004b_u32.to_le_bytes()
        );
        assert_eq!(
            &a64_flipped.widened.as_ref().unwrap().bytes[4..8],
            &0x1400_0000_u32.to_le_bytes()
        );

        let bad_x86 = alt(
            Family::ConditionalBranchNonZero,
            BranchDisplacementField::Relative8,
            vec![0xeb, 0],
        );
        assert!(
            invert_branch_alternative(
                Architecture::X86_64,
                &bad_x86,
                Family::ConditionalBranchZero
            )
            .is_none()
        );
        let bad_a64 = alt(
            Family::ConditionalBranchNonZero,
            BranchDisplacementField::Aarch64Conditional19,
            0x5400_0010_u32.to_le_bytes().to_vec(),
        );
        assert!(
            invert_branch_alternative(
                Architecture::Aarch64,
                &bad_a64,
                Family::ConditionalBranchZero
            )
            .is_none()
        );
    }

    #[test]
    fn resolved_controls_merges_overrides_backedges_and_sorted_guards() {
        let base = EncodedControlIndex::new(&[]).unwrap();
        let entry_a = EncodedControlAlternatives {
            baseline: alt(
                Family::ConditionalBranchNonZero,
                BranchDisplacementField::Relative8,
                vec![0x75, 0],
            ),
            widened: None,
            shortened: None,
        };
        let entry_b = EncodedControlAlternatives {
            baseline: alt(
                Family::ConditionalBranchZero,
                BranchDisplacementField::Relative8,
                vec![0x74, 0],
            ),
            widened: None,
            shortened: None,
        };

        let mut controls = ResolvedControls::with_overrides_owned(
            base,
            vec![
                (SelectedInstructionId(30), entry_a.clone()),
                (SelectedInstructionId(10), entry_b.clone()),
            ],
        );
        controls.extend_backedges(vec![
            (SelectedInstructionId(25), entry_b.clone()),
            (SelectedInstructionId(5), entry_a.clone()),
        ]);
        assert_eq!(
            controls
                .get(SelectedInstructionId(5))
                .unwrap()
                .baseline
                .bytes,
            vec![0x75, 0]
        );
        assert_eq!(
            controls
                .get(SelectedInstructionId(25))
                .unwrap()
                .baseline
                .bytes,
            vec![0x74, 0]
        );
        assert!(controls.get(SelectedInstructionId(99)).is_none());

        assert!(!controls.is_fallthrough_guard(SelectedInstructionId(12)));
        for id in [20, 40, 10, 20, 30, 10] {
            controls.record_fallthrough_guard(SelectedInstructionId(id));
        }
        assert_eq!(
            controls.fallthrough_guards,
            vec![
                SelectedInstructionId(10),
                SelectedInstructionId(20),
                SelectedInstructionId(30),
                SelectedInstructionId(40),
            ]
        );
        assert!(controls.is_fallthrough_guard(SelectedInstructionId(10)));
        assert!(controls.is_fallthrough_guard(SelectedInstructionId(30)));
        assert!(!controls.is_fallthrough_guard(SelectedInstructionId(25)));
    }
}
