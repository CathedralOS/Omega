/// SP-relative intervals proved private for the entire function. Empty is
/// conservative, including when no frame proof was supplied. Adjacent slots
/// deliberately stay separate: a single access must fit one physical home.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FrameSlotEscapeFacts {
    ranges: Box<[(i64, i64)]>,
}

impl FrameSlotEscapeFacts {
    /// Bind dense local-slot facts to the finalized frame, including red-zone
    /// displacement. Every logical owner of an overlaid home must be private.
    pub fn from_slots(
        layout: &machine_code::FunctionTargetFrameLayout,
        private: impl ExactSizeIterator<Item = bool>,
    ) -> Self {
        if private.len() != layout.local_storage_slots.len()
            || layout
                .stable_address_loans
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
        {
            return Self::default();
        }
        let placements = layout
            .local_storage_slots
            .iter()
            .zip(private)
            .map(|(slot, proven)| Placement {
                offset: slot.frame_offset_bytes,
                size: slot.size_bytes,
                alignment: slot.alignment_bytes,
                private: proven && layout.stable_address_loans.binary_search(&slot.id).is_err(),
            });
        Self::from_placements(
            placements,
            layout.frame_size_bytes,
            layout.outgoing_abi_area.byte_size,
            layout.red_zone_resident_bytes,
            layout.abi_stack_alignment_bytes,
        )
    }

    fn from_placements(
        placements: impl ExactSizeIterator<Item = Placement>,
        frame_size: u64,
        outgoing_bytes: u64,
        red_zone: u64,
        abi_alignment: u16,
    ) -> Self {
        if !abi_alignment.is_power_of_two() || red_zone > frame_size || frame_size > i64::MAX as u64
        {
            return Self::default();
        }
        let mut slots = Vec::with_capacity(placements.len());
        for slot in placements {
            // Unknown runtime rounding can touch the full reserved region.
            // Include it in the alias check but never issue a fixed-offset fact.
            let padding = slot.alignment.saturating_sub(abi_alignment);
            let reserved = u64::from(slot.size) + u64::from(padding);
            let Some(end) = slot.offset.checked_add(reserved) else {
                return Self::default();
            };
            if slot.size == 0
                || !slot.alignment.is_power_of_two()
                || slot.offset < outgoing_bytes
                || end > frame_size
            {
                return Self::default();
            }
            slots.push((
                slot.offset as i64 - red_zone as i64,
                end as i64 - red_zone as i64,
                slot.private && padding == 0,
            ));
        }
        slots.sort_unstable_by_key(|&(start, _, _)| start);
        let mut ranges = Vec::with_capacity(slots.len());
        let mut remaining = slots.as_slice();
        while let Some((&(start, mut end, mut eligible), rest)) = remaining.split_first() {
            remaining = rest;
            while let Some((&(next, limit, private), rest)) = remaining.split_first()
                && next < end
            {
                // Frame overlays share a base. Unexpected partial overlaps
                // cannot provide a proof for either home.
                eligible &= private && next == start;
                end = end.max(limit);
                remaining = rest;
            }
            if eligible {
                ranges.push((start, end));
            }
        }
        Self {
            ranges: ranges.into_boxed_slice(),
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    #[inline]
    pub fn is_range_non_escaping(&self, offset: i64, size: u8) -> bool {
        let Some(end) = offset.checked_add(i64::from(size)) else {
            return false;
        };
        let position = self.ranges.partition_point(|&(start, _)| start <= offset);
        size != 0 && position != 0 && end <= self.ranges[position - 1].1
    }
}

struct Placement {
    offset: u64,
    size: u32,
    alignment: u16,
    private: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn slot(offset: u64, size: u32, private: bool) -> Placement {
        Placement {
            offset,
            size,
            alignment: 8,
            private,
        }
    }

    #[test]
    fn frame_offsets_are_bounded_by_a_single_home_even_in_the_red_zone() {
        let facts = FrameSlotEscapeFacts::from_placements(
            [slot(24, 8, true), slot(8, 16, true), slot(8, 8, true)].into_iter(),
            32,
            0,
            16,
            16,
        );
        assert!(facts.is_range_non_escaping(-8, 16));
        assert!(facts.is_range_non_escaping(8, 8));
        assert!(!facts.is_range_non_escaping(4, 8));
        assert!(!facts.is_range_non_escaping(-9, 1));
        assert!(!facts.is_range_non_escaping(16, 1));
        assert!(!facts.is_range_non_escaping(-8, 0));
        assert!(!facts.is_range_non_escaping(i64::MAX, 1));
    }

    #[test]
    fn one_published_address_disqualifies_its_backing_home_only() {
        let facts = FrameSlotEscapeFacts::from_placements(
            [slot(0, 8, false), slot(0, 16, true), slot(16, 8, true)].into_iter(),
            24,
            0,
            0,
            16,
        );
        assert!(!facts.is_range_non_escaping(0, 8));
        assert!(!facts.is_range_non_escaping(8, 8));
        assert!(facts.is_range_non_escaping(16, 8));
    }

    #[test]
    fn dynamic_alignment_reserves_padding_and_invalid_geometry_fails_closed() {
        let mut dynamic = slot(0, 16, true);
        dynamic.alignment = 32;
        let facts = FrameSlotEscapeFacts::from_placements(
            [dynamic, slot(16, 8, true), slot(32, 8, true)].into_iter(),
            48,
            0,
            0,
            16,
        );
        assert!(!facts.is_range_non_escaping(0, 8));
        assert!(!facts.is_range_non_escaping(16, 8));
        assert!(facts.is_range_non_escaping(32, 8));

        for invalid in [
            slot(0, 8, true),
            slot(16, 0, true),
            slot(24, 16, true),
            slot(u64::MAX, 1, true),
        ] {
            let invalid_facts = FrameSlotEscapeFacts::from_placements(
                [slot(8, 8, true), invalid].into_iter(),
                32,
                8,
                0,
                16,
            );
            assert!(invalid_facts.is_empty());
        }
        assert!(!FrameSlotEscapeFacts::default().is_range_non_escaping(0, 1));
    }
}
