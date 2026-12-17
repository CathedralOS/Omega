//! Writes the judged mathematical signature into the Psi tables the encoding
//! specifies for it (`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`, "A mathematical
//! carrier row").
//!
//! Only the carrier table is written. Each data declaration gets one row that
//! names its kernel type under the data's source type identity. The laws'
//! proof evidence records are not published, by the owner's decision of 2026-11-23: a
//! receiver trusts the producer and does not replay carried proof evidence records
//! (`wiki/spec/terminal-psi/product.md`, "Publication and separate
//! consumption"). Neither existing table fits one either: an indexed theorem
//! root row names an evidence formal and an Id formation row names captured
//! source subjects, and a law over plain data has neither.

use terminal_psi::{TerminalIdentityIndex, TerminalMathematicalCarrier, TerminalModule};

use crate::laws::SignatureJudgment;

const EMPTY_SLOT: u32 = u32::MAX;

struct CarrierIdentityLookup {
    slots: Vec<u32>,
}

impl CarrierIdentityLookup {
    fn new(existing_rows: &[TerminalMathematicalCarrier], incoming_count: usize) -> Self {
        let total = existing_rows.len().saturating_add(incoming_count);
        if total <= 8 {
            return Self { slots: Vec::new() };
        }
        let capacity = total.saturating_mul(2).next_power_of_two().max(16);
        let mut lookup = Self {
            slots: vec![EMPTY_SLOT; capacity],
        };
        for (row_index, row) in existing_rows.iter().enumerate() {
            lookup.insert_if_absent(existing_rows, row.type_identity, row_index);
        }
        lookup
    }

    #[inline]
    fn slot_for(identity: TerminalIdentityIndex, mask: usize) -> usize {
        ((u64::from(identity.0)).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize & mask
    }

    fn find(
        &self,
        rows: &[TerminalMathematicalCarrier],
        identity: TerminalIdentityIndex,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return rows.iter().position(|row| row.type_identity == identity);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::slot_for(identity, mask);
        loop {
            let row_slot = self.slots[slot_index];
            if row_slot == EMPTY_SLOT {
                return None;
            }
            let row_index = row_slot as usize;
            if rows[row_index].type_identity == identity {
                return Some(row_index);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert_if_absent(
        &mut self,
        rows: &[TerminalMathematicalCarrier],
        identity: TerminalIdentityIndex,
        row_index: usize,
    ) {
        if self.slots.is_empty() {
            return;
        }
        let row_slot =
            u32::try_from(row_index).expect("carrier identity lookup exceeded u32 limit");
        assert!(
            row_slot != EMPTY_SLOT,
            "carrier identity lookup exceeded u32 limit"
        );
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::slot_for(identity, mask);
        loop {
            let existing_slot = self.slots[slot_index];
            if existing_slot == EMPTY_SLOT {
                self.slots[slot_index] = row_slot;
                return;
            }
            if rows[existing_slot as usize].type_identity == identity {
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

/// Adds the carrier of each judged data declaration to `module`. A carrier
/// row already present under the same identity must carry the same key.
pub(super) fn publish(
    module: &mut TerminalModule,
    judgment: &SignatureJudgment,
) -> Result<(), &'static str> {
    if judgment.carriers.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let mut published = Ok(());
    let mut added = false;
    if module.types.mathematical_carriers.is_empty() {
        module
            .types
            .mathematical_carriers
            .reserve(judgment.carriers.len());
    }
    let mut lookup =
        CarrierIdentityLookup::new(&module.types.mathematical_carriers, judgment.carriers.len());
    for carrier in &judgment.carriers {
        let type_identity = identities.intern(&carrier.type_identity);
        let rows = &mut module.types.mathematical_carriers;
        match lookup.find(rows, type_identity) {
            Some(row_index) if rows[row_index].carrier_key == carrier.carrier_key => {}
            Some(_) => {
                published = Err("data declaration already has a different mathematical type");
                break;
            }
            None => {
                let row_index = rows.len();
                rows.push(TerminalMathematicalCarrier {
                    type_identity,
                    carrier_key: carrier.carrier_key.clone(),
                });
                lookup.insert_if_absent(rows, type_identity, row_index);
                added = true;
            }
        }
    }
    module.identities = identities.build();
    // The same order stage 05 gives the carriers of theorem parameters.
    if published.is_ok()
        && added
        && module.types.mathematical_carriers.len() > 1
        && !module
            .types
            .mathematical_carriers
            .is_sorted_by_key(|row| row.type_identity)
    {
        module
            .types
            .mathematical_carriers
            .sort_unstable_by_key(|row| row.type_identity);
    }
    published
}

#[cfg(test)]
mod tests {
    use super::CarrierIdentityLookup;
    use terminal_psi::{TerminalIdentityIndex, TerminalMathematicalCarrier};

    #[test]
    fn carrier_identity_lookup_matches_linear_scan_with_duplicates() {
        let mut rows: Vec<TerminalMathematicalCarrier> = (1..=12u32)
            .map(|id| TerminalMathematicalCarrier {
                type_identity: TerminalIdentityIndex(id * 3),
                carrier_key: format!("key-{id}").into_bytes(),
            })
            .collect();
        // Pre-existing duplicate should preserve first-match index.
        rows.push(TerminalMathematicalCarrier {
            type_identity: TerminalIdentityIndex(6),
            carrier_key: b"duplicate-later".to_vec(),
        });
        let mut lookup = CarrierIdentityLookup::new(&rows, 4);
        assert_eq!(lookup.find(&rows, TerminalIdentityIndex(6)), Some(1));
        assert_eq!(lookup.find(&rows, TerminalIdentityIndex(36)), Some(11));
        assert_eq!(lookup.find(&rows, TerminalIdentityIndex(99)), None);
        let new_index = rows.len();
        rows.push(TerminalMathematicalCarrier {
            type_identity: TerminalIdentityIndex(99),
            carrier_key: b"key-99".to_vec(),
        });
        lookup.insert_if_absent(&rows, TerminalIdentityIndex(99), new_index);
        assert_eq!(
            lookup.find(&rows, TerminalIdentityIndex(99)),
            Some(new_index)
        );
    }
}
