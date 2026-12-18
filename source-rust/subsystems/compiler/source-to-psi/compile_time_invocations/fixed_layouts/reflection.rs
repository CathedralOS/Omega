// Canonical layout schema types and stable-identity ordering/retirement checks for fixed-layout reflection.

use crate::source_state::PlanLaidSchemaField;

#[derive(Default)]
pub struct LayoutSchema {
    pub fields: Vec<PlanLaidSchemaField>, // Sorted by stable identity when numbered; otherwise declaration order.
    pub cases: Vec<LayoutCase>,           // Same ordering invariant as `fields`.
    pub retired: Vec<u64>, // Strictly ascending, duplicate-free, and disjoint from active member identities.
}

pub struct LayoutCase {
    pub symbol: symbols::SymbolHandle,
    pub key: u64,
    pub identity: Option<u64>,
    pub ordinal: u32,
    pub fields: Vec<PlanLaidSchemaField>, // Payload fields after `canonical_order`.
    pub retired: Vec<u64>, // Strictly ascending retired payload identities for this variant.
}

pub(super) fn retirements(identities: &[u64]) -> Result<Vec<u64>, String> {
    let mut retired = identities.to_vec();
    if retired.len() <= 1 || retired.windows(2).all(|pair| pair[0] < pair[1]) {
        return Ok(retired);
    }
    retired.sort_unstable();
    if retired.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("layout schema repeats a retired identity".into());
    }
    Ok(retired)
}

pub(super) fn canonical_order<T>(
    members: &mut [T],
    identity: impl Fn(&T) -> Option<u64>,
    retired: &[u64],
) -> Result<(), String> {
    let mut any_numbered = false;
    let mut any_unnumbered = false;
    let mut already_sorted = true;
    let mut prev: Option<u64> = None;
    for member in members.iter() {
        match identity(member) {
            Some(number) => {
                any_numbered = true;
                if let Some(last) = prev
                    && last > number
                {
                    already_sorted = false;
                }
                prev = Some(number);
            }
            None => any_unnumbered = true,
        }
    }
    if !any_numbered && retired.is_empty() {
        return Ok(());
    }
    if any_unnumbered {
        return Err("layout schema mixes numbered and unnumbered physical members".into());
    }
    if !already_sorted {
        members.sort_unstable_by_key(&identity);
    }
    // Both `members` and `retired` are sorted ascending here, so a single
    // advancing cursor checks for duplicate active IDs and retired collisions
    // in O(members + retired).
    let mut retired_cursor = 0usize;
    let mut last_id: Option<u64> = None;
    for member in members.iter() {
        let Some(number) = identity(member) else {
            continue;
        };
        if last_id == Some(number) {
            return Err("layout schema repeats a stable member identity".into());
        }
        last_id = Some(number);
        while retired_cursor < retired.len() && retired[retired_cursor] < number {
            retired_cursor += 1;
        }
        if retired_cursor < retired.len() && retired[retired_cursor] == number {
            return Err("layout schema reuses a retired member identity".into());
        }
    }
    Ok(())
}
