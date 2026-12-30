// Batched provenance merging for `vector_promotion` rewrites, keeping transfer
// order and newest-source duplicates intact while coalescing older duplicate
// operations and saturating work settlements.

use crate::selected_rewrites::vector_promotion::cleanup::SelectedInstructionProvenance;

pub(in crate::selected_rewrites::vector_promotion) fn merge_provenance_into(
    target: &mut SelectedInstructionProvenance,
    source: SelectedInstructionProvenance,
) {
    merge_transfers(target, std::iter::once(source));
}

/// Each transfer prepends its evidence. Visit the sources newest first so we
/// can group equal keys once instead of repeatedly merging a growing target.
/// Values stay with the host, just as they do for a single transfer.
pub(in crate::selected_rewrites::vector_promotion) fn merge_transfers(
    target: &mut SelectedInstructionProvenance,
    sources: impl IntoIterator<Item = SelectedInstructionProvenance, IntoIter: DoubleEndedIterator>,
) {
    let mut sources = sources.into_iter().rev();
    let Some(newest) = sources.next() else { return };
    let mut inlined_obligations: Vec<_> = newest.inlined_obligations().to_vec();
    let mut merged = selected_instructions::SelectedInstructionProvenanceData {
        operations: newest.operations_slice().to_vec(),
        work: newest.work_slice().to_vec(),
        edges: newest.edges_slice().to_vec(),
        obligations: newest.obligations_slice().to_vec(),
        ..Default::default()
    };
    let mut operation_prefix = merged.operations.len();
    let mut work_prefix = merged.work.len();
    for source in sources {
        inlined_obligations.extend_from_slice(source.inlined_obligations());

        if operation_prefix == 0 {
            operation_prefix = source.operations_slice().len();
        }
        if work_prefix == 0 {
            work_prefix = source.work_slice().len();
        }
        merged
            .operations
            .extend_from_slice(source.operations_slice());
        merged.work.extend_from_slice(source.work_slice());
        merged.edges.extend_from_slice(source.edges_slice());
        merged
            .obligations
            .extend_from_slice(source.obligations_slice());
    }

    if operation_prefix != 0 {
        merged
            .operations
            .extend_from_slice(target.operations_slice());
        coalesce(
            &mut merged.operations,
            operation_prefix,
            |operation| *operation,
            |_, _| {},
        );
        target.set_operations(merged.operations);
    }
    if work_prefix != 0 {
        merged.work.extend_from_slice(target.work_slice());
        coalesce(
            &mut merged.work,
            work_prefix,
            |item| item.site,
            |existing, item| {
                existing.units = existing.units.saturating_add(item.units);
            },
        );
        target.set_work(merged.work);
    }
    if !merged.obligations.is_empty() {
        target.set_obligations(merge_set(target.obligations_slice(), merged.obligations));
    }
    if !merged.edges.is_empty() {
        target.set_edges(merge_set(target.edges_slice(), merged.edges));
    }
    if !inlined_obligations.is_empty() {
        target.extend_inlined_obligations(inlined_obligations);
    }
}

fn merge_set<Entry: Ord + Copy>(target: &[Entry], mut source: Vec<Entry>) -> Vec<Entry> {
    source.extend_from_slice(target);
    if !source.is_sorted() {
        source.sort_unstable();
    }
    source.dedup();
    source
}

/// Keep the first occurrence in transfer order. Leave the newest nonempty
/// source intact, including any duplicates that validation must still see.
/// Older work charges go to the first matching site, with saturating addition.
fn coalesce<Entry: Copy, Key: Ord>(
    entries: &mut Vec<Entry>,
    prefix: usize,
    key: impl Fn(&Entry) -> Key,
    combine: impl Fn(&mut Entry, Entry),
) {
    if entries.len() == prefix {
        return;
    }
    // Keep short instruction records allocation-free.
    if entries.len() <= 16 {
        let mut kept = prefix;
        for position in prefix..entries.len() {
            let item = entries[position];
            if let Some(existing) = entries[..kept]
                .iter_mut()
                .find(|row| key(row) == key(&item))
            {
                combine(existing, item);
            } else {
                entries[kept] = item;
                kept += 1;
            }
        }
        entries.truncate(kept);
        return;
    }

    // Sort positions only. The position tie-break gives each group a stable
    // representative without changing the order of the published evidence.
    let mut positions: Vec<_> = (0..entries.len()).collect();
    positions.sort_unstable_by_key(|&position| (key(&entries[position]), position));
    let mut removed = vec![false; entries.len()];
    let mut first = positions[0];
    for &position in &positions[1..] {
        let item = entries[position];
        if key(&item) != key(&entries[first]) {
            first = position;
        } else if position >= prefix {
            combine(&mut entries[first], item);
            removed[position] = true;
        }
    }
    let mut flags = removed.into_iter();
    entries.retain(|_| !flags.next().expect("one flag per entry"));
}

#[cfg(test)]
#[path = "provenance/tests.rs"]
mod tests;
