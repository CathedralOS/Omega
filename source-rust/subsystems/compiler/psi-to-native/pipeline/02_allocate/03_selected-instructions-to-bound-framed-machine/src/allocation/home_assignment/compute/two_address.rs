use register_model::RegisterViewId;
use selected_instructions::{SelectedFunction, SelectedInstructionKind, VirtualRegisterId};

use super::prepared_affinities::PreparedAffinities;
use super::prepared_conflicts::PreparedConflicts;

#[derive(Clone, Copy)]
struct TwoAddressHint {
    partner: VirtualRegisterId,
    partner_domain: Option<usize>,
    /// Positive for two-address coalescing preference (`dst == lhs`, or either
    /// operand for commutative ops); negative for avoiding destructive aliasing
    /// (`dst == rhs` on non-commutative x86-64 ops).
    weight: i16,
}

pub(crate) struct PreparedTwoAddressPreferences {
    offsets: Vec<u32>,
    entries: Vec<TwoAddressHint>,
}

impl PreparedTwoAddressPreferences {
    pub(crate) fn empty() -> Self {
        Self {
            offsets: Vec::new(),
            entries: Vec::new(),
        }
    }

    pub(crate) fn new(
        architecture: target::Architecture,
        domain_count: usize,
        domain_of: &[u32],
        selected: Option<&SelectedFunction>,
        conflicts: &PreparedConflicts,
    ) -> Self {
        let Some(function) = selected else {
            return Self::empty();
        };
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        let mut raw_edges: Vec<(
            VirtualRegisterId,
            Option<usize>,
            VirtualRegisterId,
            Option<usize>,
            i16,
        )> = Vec::new();
        let mut push_edge = |a: VirtualRegisterId, b: VirtualRegisterId, weight: i16| {
            if a == b {
                return;
            }
            let da = lookup(a);
            let db = lookup(b);
            if da.is_none() && db.is_none() {
                return;
            }
            if let (Some(da), Some(db)) = (da, db)
                && (da == db || conflicts.constrained(da, db))
            {
                return;
            }
            raw_edges.push((a, da, b, db, weight));
        };

        for block in &function.blocks {
            for instruction in &block.instructions {
                match architecture {
                    target::Architecture::X86_64 => match instruction.kind {
                        SelectedInstructionKind::BitwiseNotI64
                        | SelectedInstructionKind::SwapBytesU64
                        | SelectedInstructionKind::SwapBytesU32
                        | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                        | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                        | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                        | SelectedInstructionKind::RotateRightI64Immediate { .. }
                        | SelectedInstructionKind::RotateRightI32Immediate { .. }
                        | SelectedInstructionKind::BitwiseAndI64Mask { .. }
                        | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                        | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
                        | SelectedInstructionKind::BitwiseXorI64Immediate { .. } => {
                            if let [src, dst] = instruction.operands.as_slice() {
                                push_edge(src.virtual_register, dst.virtual_register, 1);
                            }
                        }
                        SelectedInstructionKind::BitwiseAndI64
                        | SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                        | SelectedInstructionKind::WrappingMultiplyI64 => {
                            if let [lhs, rhs, dst] = instruction.operands.as_slice() {
                                push_edge(lhs.virtual_register, dst.virtual_register, 1);
                                if rhs.virtual_register != lhs.virtual_register {
                                    push_edge(rhs.virtual_register, dst.virtual_register, 1);
                                }
                            }
                        }
                        SelectedInstructionKind::ExactSubtractI64 { .. }
                        | SelectedInstructionKind::WrappingSubtractI64 => {
                            if let [lhs, rhs, dst] = instruction.operands.as_slice() {
                                push_edge(lhs.virtual_register, dst.virtual_register, 1);
                                if rhs.virtual_register != lhs.virtual_register {
                                    push_edge(rhs.virtual_register, dst.virtual_register, -1);
                                }
                            }
                        }
                        SelectedInstructionKind::ScalarFloatBinaryReg { .. } => {
                            if let [lhs, rhs, dst] = instruction.operands.as_slice() {
                                push_edge(lhs.virtual_register, dst.virtual_register, 1);
                                if rhs.virtual_register != lhs.virtual_register {
                                    // `dst == rhs` emits a 2-`movapd` scratch swap and
                                    // blocks `lhs` from matching `dst`.
                                    push_edge(rhs.virtual_register, dst.virtual_register, -2);
                                }
                            }
                        }
                        _ => {}
                    },
                    target::Architecture::Aarch64 => match instruction.kind {
                        // AArch64 NEON destructive-accumulator forms (`mla.8h`, `mls.8h`,
                        // `umlal.8h`, `mla.4s`, `fmla.4s`, `fmla.2d`): matching `dst == acc`
                        // emits a single 4-byte instruction; aliasing `dst` with `a` or `b`
                        // when `dst != acc` forces two `mov.16b` copies via `v31`.
                        SelectedInstructionKind::PackedMulAddI16x8Reg
                        | SelectedInstructionKind::PackedMulSubI16x8Reg
                        | SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg
                        | SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg
                        | SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg
                        | SelectedInstructionKind::PackedMulAddI32x4Reg
                        | SelectedInstructionKind::PackedFmaF32x4Reg
                        | SelectedInstructionKind::PackedFmaF64x2Reg => {
                            if let [a, b, acc, dst] = instruction.operands.as_slice() {
                                push_edge(acc.virtual_register, dst.virtual_register, 1);
                                if a.virtual_register != acc.virtual_register {
                                    push_edge(a.virtual_register, dst.virtual_register, -2);
                                }
                                if b.virtual_register != acc.virtual_register
                                    && b.virtual_register != a.virtual_register
                                {
                                    push_edge(b.virtual_register, dst.virtual_register, -2);
                                }
                            }
                        }
                        // AArch64 NEON `bsl.16b` overwrites its mask operand in place.
                        SelectedInstructionKind::PackedBitSelectF32x4Reg
                        | SelectedInstructionKind::PackedBitSelectI16x8Reg => {
                            if let [mask, a, b, dst] = instruction.operands.as_slice() {
                                push_edge(mask.virtual_register, dst.virtual_register, 1);
                                if a.virtual_register != mask.virtual_register {
                                    push_edge(a.virtual_register, dst.virtual_register, -2);
                                }
                                if b.virtual_register != mask.virtual_register
                                    && b.virtual_register != a.virtual_register
                                {
                                    push_edge(b.virtual_register, dst.virtual_register, -2);
                                }
                            }
                        }
                        _ => {}
                    },
                    target::Architecture::Wasm32 | target::Architecture::Wasm64 => {}
                }
            }
        }

        if raw_edges.is_empty() {
            return Self::empty();
        }

        let mut counts = vec![0u32; domain_count];
        for &(_, da, _, db, _) in &raw_edges {
            if let Some(da) = da {
                counts[da] += 1;
            }
            if let Some(db) = db {
                counts[db] += 1;
            }
        }
        let mut offsets = vec![0u32; domain_count + 1];
        for i in 0..domain_count {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets.clone();
        let mut entries = vec![
            TwoAddressHint {
                partner: VirtualRegisterId(0),
                partner_domain: None,
                weight: 0,
            };
            offsets[domain_count] as usize
        ];
        for &(a, da, b, db, weight) in &raw_edges {
            if let Some(da) = da {
                let c = &mut cursors[da];
                entries[*c as usize] = TwoAddressHint {
                    partner: b,
                    partner_domain: db,
                    weight,
                };
                *c += 1;
            }
            if let Some(db) = db {
                let c = &mut cursors[db];
                entries[*c as usize] = TwoAddressHint {
                    partner: a,
                    partner_domain: da,
                    weight,
                };
                *c += 1;
            }
        }
        Self { offsets, entries }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn hints(&self, domain: usize) -> &[TwoAddressHint] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    fn partner_targets_view_slice(
        partner: VirtualRegisterId,
        partner_domain: Option<usize>,
        view: RegisterViewId,
        viable: &[Vec<RegisterViewId>],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> bool {
        if let Some(partner_view) = homes.get(partner.0 as usize).copied().flatten() {
            return partner_view == view;
        }
        let Some(pd) = partner_domain else {
            return false;
        };
        active[pd]
            && viable[pd].binary_search(&view).is_ok()
            && affinities
                .get_domain_affinities(pd)
                .iter()
                .any(|aff| homes.get(aff.partner.0 as usize).copied().flatten() == Some(view))
    }

    fn partner_targets_view_mask(
        partner: VirtualRegisterId,
        partner_domain: Option<usize>,
        view: RegisterViewId,
        bit: u128,
        viable_masks: &[u128],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[u128],
    ) -> bool {
        if let Some(partner_view) = homes.get(partner.0 as usize).copied().flatten() {
            return partner_view == view;
        }
        let Some(pd) = partner_domain else {
            return false;
        };
        active[pd]
            && !assigned_partner_mask.is_empty()
            && ((assigned_partner_mask[pd] & viable_masks[pd] & bit) != 0)
    }

    fn domain_avoids_view_slice(
        &self,
        domain: usize,
        view: RegisterViewId,
        viable: &[Vec<RegisterViewId>],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> bool {
        self.hints(domain).iter().any(|hint| {
            hint.weight < 0
                && Self::partner_targets_view_slice(
                    hint.partner,
                    hint.partner_domain,
                    view,
                    viable,
                    active,
                    homes,
                    affinities,
                )
        })
    }

    fn domain_avoids_view_mask(
        &self,
        domain: usize,
        view: RegisterViewId,
        bit: u128,
        viable_masks: &[u128],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[u128],
    ) -> bool {
        self.hints(domain).iter().any(|hint| {
            hint.weight < 0
                && Self::partner_targets_view_mask(
                    hint.partner,
                    hint.partner_domain,
                    view,
                    bit,
                    viable_masks,
                    active,
                    homes,
                    assigned_partner_mask,
                )
        })
    }

    pub(crate) fn score_view_slice(
        &self,
        domain_index: usize,
        view: RegisterViewId,
        viable: &[Vec<RegisterViewId>],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        affinities: &PreparedAffinities,
    ) -> (i32, u32) {
        let hints = self.hints(domain_index);
        if hints.is_empty() {
            return (0, 0);
        }
        let mut direct_score = 0i32;
        let mut active_compat = 0u32;
        for hint in hints {
            if Self::partner_targets_view_slice(
                hint.partner,
                hint.partner_domain,
                view,
                viable,
                active,
                homes,
                affinities,
            ) {
                direct_score += i32::from(hint.weight);
            } else if hint.weight > 0
                && homes
                    .get(hint.partner.0 as usize)
                    .copied()
                    .flatten()
                    .is_none()
                && let Some(partner_domain) = hint.partner_domain
                && active[partner_domain]
                && viable[partner_domain].binary_search(&view).is_ok()
                && !self.domain_avoids_view_slice(
                    partner_domain,
                    view,
                    viable,
                    active,
                    homes,
                    affinities,
                )
            {
                active_compat += 1;
            }
        }
        (direct_score, active_compat)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn narrow_mask(
        &self,
        domain_index: usize,
        search_mask: u128,
        viable_masks: &[u128],
        active: &[bool],
        homes: &[Option<RegisterViewId>],
        assigned_partner_mask: &[u128],
    ) -> u128 {
        if search_mask.is_power_of_two() {
            return search_mask;
        }
        let hints = self.hints(domain_index);
        if hints.is_empty() {
            return search_mask;
        }
        let mut best_score = (i32::MIN, 0u32);
        let mut best_mask = 0u128;
        let mut sm = search_mask;
        while sm != 0 {
            let bit_idx = sm.trailing_zeros() as u16;
            let bit = 1u128 << bit_idx;
            sm &= sm - 1;
            let view = RegisterViewId(bit_idx);
            let mut direct_score = 0i32;
            let mut active_compat = 0u32;
            for hint in hints {
                if Self::partner_targets_view_mask(
                    hint.partner,
                    hint.partner_domain,
                    view,
                    bit,
                    viable_masks,
                    active,
                    homes,
                    assigned_partner_mask,
                ) {
                    direct_score += i32::from(hint.weight);
                } else if hint.weight > 0
                    && homes
                        .get(hint.partner.0 as usize)
                        .copied()
                        .flatten()
                        .is_none()
                    && let Some(partner_domain) = hint.partner_domain
                    && active[partner_domain]
                    && (viable_masks[partner_domain] & bit) != 0
                    && !self.domain_avoids_view_mask(
                        partner_domain,
                        view,
                        bit,
                        viable_masks,
                        active,
                        homes,
                        assigned_partner_mask,
                    )
                {
                    active_compat += 1;
                }
            }
            let score = (direct_score, active_compat);
            if score > best_score {
                best_score = score;
                best_mask = bit;
            } else if score == best_score {
                best_mask |= bit;
            }
        }
        if best_mask == 0 {
            search_mask
        } else {
            best_mask
        }
    }
}
