use std::borrow::Borrow;
use std::cmp::Ordering;
use std::sync::Arc;

use crate::descriptors::descriptor_lifetimes::DescriptorLocation;

use super::pages::{chunk_index_for, push_split_chunks};
use super::{
    ChunkRows, IntoIter, Iter, LocationMap, PageData, StoredLocation, cmp_stored, eq_stored,
};

pub(super) fn retain_chunk<Value: Clone>(
    chunk: &mut Arc<ChunkRows<Value>>,
    keep: &mut impl FnMut(&DescriptorLocation, &Value) -> bool,
) -> bool {
    if let Some(rows) = Arc::get_mut(chunk) {
        rows.retain(|(location, value)| keep(location, value));
        return !rows.is_empty();
    }
    let Some(copy) = retain_shared_slice(chunk, keep) else {
        return true;
    };
    if copy.is_empty() {
        return false;
    }
    *chunk = Arc::new(copy);
    true
}

/// Filter a shared slice, returning `None` when every row stays (so the caller
/// can keep its existing `Arc`) or `Some(kept_rows)` when at least one row leaves.
pub(super) fn retain_shared_slice<Value: Clone>(
    rows: &[(StoredLocation, Value)],
    keep: &mut impl FnMut(&DescriptorLocation, &Value) -> bool,
) -> Option<ChunkRows<Value>> {
    let mut iter = rows.iter();
    let mut kept = 0;
    let removed = iter.by_ref().find(|(location, value)| {
        let stays = keep(location, value);
        kept += usize::from(stays);
        !stays
    });
    removed?;
    let mut copy = Vec::with_capacity(rows.len() - 1);
    copy.extend(
        rows.iter()
            .take(kept)
            .map(|(location, value)| (Arc::clone(location), value.clone())),
    );
    copy.extend(
        iter.filter(|(location, value)| keep(location, value))
            .map(|(location, value)| (Arc::clone(location), value.clone())),
    );
    Some(copy)
}

pub(super) fn intersect_page_data<Value: Clone>(
    left: &PageData<Value>,
    right: &PageData<Value>,
    merge: &mut impl FnMut(&Value, &Value) -> Value,
) -> Option<PageData<Value>> {
    match (left, right) {
        (PageData::Flat(left_rows), PageData::Flat(right_rows)) => {
            let mut merged = Vec::with_capacity(left_rows.len().min(right_rows.len()));
            let (mut li, mut ri) = (0, 0);
            while li < left_rows.len() && ri < right_rows.len() {
                match cmp_stored(&left_rows[li].0, &right_rows[ri].0) {
                    Ordering::Less => li += 1,
                    Ordering::Greater => ri += 1,
                    Ordering::Equal => {
                        merged.push((
                            Arc::clone(&left_rows[li].0),
                            merge(&left_rows[li].1, &right_rows[ri].1),
                        ));
                        li += 1;
                        ri += 1;
                    }
                }
            }
            (!merged.is_empty()).then(|| PageData::from_sorted_rows(merged))
        }
        (PageData::Chunked(lc), PageData::Chunked(rc)) => {
            let mut out_chunks: Vec<Arc<ChunkRows<Value>>> = Vec::new();
            let mut buf: ChunkRows<Value> = Vec::new();
            let (mut li, mut lo) = (0usize, 0usize);
            let (mut ri, mut ro) = (0usize, 0usize);
            while li < lc.len() && ri < rc.len() {
                if lo == 0 && ro == 0 && Arc::ptr_eq(&lc[li], &rc[ri]) {
                    if !buf.is_empty() {
                        push_split_chunks(&mut out_chunks, std::mem::take(&mut buf));
                    }
                    out_chunks.push(Arc::clone(&lc[li]));
                    li += 1;
                    ri += 1;
                    continue;
                }
                let (lk, lv) = &lc[li][lo];
                let (rk, rv) = &rc[ri][ro];
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                    }
                    Ordering::Greater => {
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                    Ordering::Equal => {
                        buf.push((Arc::clone(lk), merge(lv, rv)));
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                }
            }
            if !buf.is_empty() {
                push_split_chunks(&mut out_chunks, buf);
            }
            if out_chunks.is_empty() {
                None
            } else {
                Some(PageData::Chunked(out_chunks))
            }
        }
        _ => {
            let mut merged = Vec::new();
            let mut left_iter = left.iter().peekable();
            let mut right_iter = right.iter().peekable();
            while let (Some(&(lk, lv)), Some(&(rk, rv))) = (left_iter.peek(), right_iter.peek()) {
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        let _ = left_iter.next();
                    }
                    Ordering::Greater => {
                        let _ = right_iter.next();
                    }
                    Ordering::Equal => {
                        merged.push((Arc::clone(lk), merge(lv, rv)));
                        let _ = left_iter.next();
                        let _ = right_iter.next();
                    }
                }
            }
            (!merged.is_empty()).then(|| PageData::from_sorted_rows(merged))
        }
    }
}

fn chunk_incoming_count<Value>(
    rest: &[(StoredLocation, Value)],
    next_first: Option<&StoredLocation>,
) -> usize {
    if rest.is_empty() {
        return 0;
    }
    match next_first {
        Some(next_first) if cmp_stored(&rest[0].0, next_first) != Ordering::Less => 0,
        Some(next_first) => rest.partition_point(|(loc, _)| cmp_stored(loc, next_first).is_lt()),
        None => rest.len(),
    }
}

pub(super) fn extend_sorted_page<Value: Clone + PartialEq>(
    page: &mut Arc<PageData<Value>>,
    incoming: ChunkRows<Value>,
) {
    if incoming.is_empty() {
        return;
    }
    if matches!(page.as_ref(), PageData::Flat(_)) {
        if let Some(data) = Arc::get_mut(page) {
            let PageData::Flat(rows) = data else {
                unreachable!()
            };
            let merged = merge_sorted_owned_rows(std::mem::take(rows), incoming.into_iter());
            *data = PageData::from_sorted_rows(merged);
        } else {
            let PageData::Flat(existing) = page.as_ref() else {
                unreachable!()
            };
            if !page_already_matches(existing, &incoming) {
                let merged = merge_sorted_cloned(existing, incoming.into_iter());
                *page = Arc::new(PageData::from_sorted_rows(merged));
            }
        }
        return;
    }
    let start_ci = {
        let PageData::Chunked(chunks) = page.as_ref() else {
            unreachable!();
        };
        chunk_index_for(chunks, incoming[0].0.as_ref())
    };
    let mut inc = incoming.into_iter();
    if Arc::strong_count(page) == 1 {
        let PageData::Chunked(chunks_mut) = Arc::get_mut(page).expect("unique page") else {
            unreachable!();
        };
        let tail = chunks_mut.split_off(start_ci);
        let mut tail_iter = tail.into_iter().peekable();
        while let Some(mut chunk) = tail_iter.next() {
            let rest = inc.as_slice();
            if rest.is_empty() {
                chunks_mut.push(chunk);
                chunks_mut.extend(tail_iter);
                break;
            }
            let count = chunk_incoming_count(rest, tail_iter.peek().map(|c| &c[0].0));
            if count == 0 {
                chunks_mut.push(chunk);
                continue;
            }
            if Arc::strong_count(&chunk) > 1
                && page_already_matches(chunk.as_slice(), &rest[..count])
            {
                let _ = inc.nth(count - 1);
                chunks_mut.push(chunk);
                continue;
            }
            let merged = if let Some(existing) = Arc::get_mut(&mut chunk) {
                merge_sorted_owned_rows(std::mem::take(existing), inc.by_ref().take(count))
            } else {
                merge_sorted_cloned(chunk.as_slice(), inc.by_ref().take(count))
            };
            push_split_chunks(chunks_mut, merged);
        }
        return;
    }
    let PageData::Chunked(chunks) = page.as_ref() else {
        unreachable!();
    };
    let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
    for ci in start_ci..chunks.len() {
        let rest = inc.as_slice();
        if rest.is_empty() {
            if let Some(ref mut out) = new_chunks {
                out.extend(chunks[ci..].iter().map(Arc::clone));
            }
            break;
        }
        let chunk = &chunks[ci];
        let count = chunk_incoming_count(rest, chunks.get(ci + 1).map(|c| &c[0].0));
        if count == 0 {
            if let Some(ref mut out) = new_chunks {
                out.push(Arc::clone(chunk));
            }
            continue;
        }
        if page_already_matches(chunk.as_slice(), &rest[..count]) {
            let _ = inc.nth(count - 1);
            if let Some(ref mut out) = new_chunks {
                out.push(Arc::clone(chunk));
            }
            continue;
        }
        let out = new_chunks.get_or_insert_with(|| chunks[..ci].iter().map(Arc::clone).collect());
        let merged = merge_sorted_cloned(chunk.as_slice(), inc.by_ref().take(count));
        push_split_chunks(out, merged);
    }
    if let Some(out) = new_chunks {
        *page = Arc::new(PageData::Chunked(out));
    }
}

/// A replacement can extend into the next chunk only if it covers that
/// chunk's first key. Borrow the prefix from that key on the next step.
/// Depth zero is a whole-root replacement, distinct from no coverage.
#[derive(Default)]
struct SubtreeCoverage {
    depth: Option<usize>, // Path length of an active subtree replacement crossing into the next chunk (`Some(0)` = whole root; `None` = no active replacement).
}

impl SubtreeCoverage {
    fn advance<Value>(
        &mut self,
        chunk: &[(StoredLocation, Value)],
        replacements: &[(StoredLocation, Value)],
        next_first: Option<&StoredLocation>,
    ) -> usize {
        let mut skipped = 0;
        if let Some(depth) = self.depth {
            let first = &chunk[0].0;
            let prefix = &first.path[..depth];
            let covered =
                |key: &StoredLocation| key.root == first.root && key.path.starts_with(prefix);
            // An outer replacement still spans the boundary even if this
            // chunk restores a more deeply nested key.
            if next_first.is_some_and(covered) {
                return chunk.len();
            }
            skipped = chunk.partition_point(|(key, _)| covered(key));
        }
        self.depth = next_first.and_then(|next| {
            replacements
                .iter()
                .find(|(key, _)| key.contains(next))
                .map(|(key, _)| key.path.len())
        });
        skipped
    }
}

pub(super) fn replace_subtrees_page<Value: Clone + PartialEq>(
    page: &mut Arc<PageData<Value>>,
    incoming: ChunkRows<Value>,
) {
    let Some((first, _)) = incoming.first() else {
        return;
    };
    let start = match page.as_ref() {
        PageData::Flat(rows) => {
            if replace_slice_already_matches(rows, &incoming, None) {
                return;
            }
            let merged = if let Some(PageData::Flat(owned)) = Arc::get_mut(page) {
                replace_subtree_rows(
                    std::mem::take(owned).into_iter(),
                    incoming.into_iter(),
                    std::convert::identity,
                )
            } else {
                let PageData::Flat(shared) = page.as_ref() else {
                    unreachable!();
                };
                replace_subtree_rows(shared.iter(), incoming.into_iter(), Clone::clone)
            };
            *page = Arc::new(PageData::from_sorted_rows(merged));
            return;
        }
        PageData::Chunked(chunks) => chunk_index_for(chunks, first.as_ref()),
    };

    let mut replacements = incoming.into_iter();
    let mut coverage = SubtreeCoverage::default();
    if let Some(PageData::Chunked(chunks)) = Arc::get_mut(page) {
        let mut tail = chunks.split_off(start).into_iter().peekable();
        while let Some(chunk) = tail.next() {
            let remaining = replacements.as_slice();
            if remaining.is_empty() && coverage.depth.is_none() {
                chunks.push(chunk);
                chunks.extend(tail);
                break;
            }
            let next_first = tail.peek().map(|next| &next[0].0);
            let count = chunk_incoming_count(remaining, next_first);
            let batch = &remaining[..count];
            let skipped = coverage.advance(&chunk, batch, next_first);
            if skipped == 0
                && (count == 0 || replace_slice_already_matches(&chunk, batch, next_first))
            {
                if count > 0 {
                    replacements.nth(count - 1);
                }
                chunks.push(chunk);
                continue;
            }
            let updates = replacements.by_ref().take(count);
            let merged = match Arc::try_unwrap(chunk) {
                Ok(owned) => replace_subtree_rows(
                    owned.into_iter().skip(skipped),
                    updates,
                    std::convert::identity,
                ),
                Err(shared) => {
                    replace_subtree_rows(shared[skipped..].iter(), updates, Clone::clone)
                }
            };
            push_split_chunks(chunks, merged);
        }
        return;
    }

    let PageData::Chunked(chunks) = page.as_ref() else {
        unreachable!();
    };
    let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
    for index in start..chunks.len() {
        let remaining = replacements.as_slice();
        if remaining.is_empty() && coverage.depth.is_none() {
            if let Some(output) = &mut new_chunks {
                output.extend_from_slice(&chunks[index..]);
            }
            break;
        }
        let chunk = &chunks[index];
        let next_first = chunks.get(index + 1).map(|next| &next[0].0);
        let count = chunk_incoming_count(remaining, next_first);
        let batch = &remaining[..count];
        let skipped = coverage.advance(chunk, batch, next_first);
        if skipped == 0 && replace_slice_already_matches(chunk, batch, next_first) {
            if count > 0 {
                replacements.nth(count - 1);
            }
            if let Some(output) = &mut new_chunks {
                output.push(Arc::clone(chunk));
            }
            continue;
        }
        let output = new_chunks.get_or_insert_with(|| {
            let mut output = Vec::with_capacity(chunks.len());
            output.extend_from_slice(&chunks[..index]);
            output
        });
        let merged = replace_subtree_rows(
            chunk[skipped..].iter(),
            replacements.by_ref().take(count),
            Clone::clone,
        );
        push_split_chunks(output, merged);
    }
    if let Some(output) = new_chunks {
        *page = Arc::new(PageData::Chunked(output));
    }
}

/// An exact value match is unchanged only if the next key, even across
/// a chunk boundary, is outside the replaced subtree.
fn replace_slice_already_matches<Value: PartialEq>(
    existing: &[(StoredLocation, Value)],
    incoming: &[(StoredLocation, Value)],
    next_chunk_first: Option<&StoredLocation>,
) -> bool {
    let mut rows = existing.iter();
    incoming.iter().all(|update| {
        rows.find(|(key, _)| cmp_stored(key, &update.0) != Ordering::Less)
            .is_some_and(|(key, value)| eq_stored(key, &update.0) && value == &update.1)
            && !rows
                .as_slice()
                .first()
                .map(|(key, _)| key)
                .or(next_chunk_first)
                .is_some_and(|next| update.0.contains(next))
    })
}

/// Consume only the old rows in each replacement's subtree. Later incoming
/// rows always survive, including writes nested under an earlier replacement.
fn replace_subtree_rows<Value, Row: Borrow<(StoredLocation, Value)>>(
    existing: impl ExactSizeIterator<Item = Row>,
    replacements: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
    retain: impl Fn(Row) -> (StoredLocation, Value),
) -> ChunkRows<Value> {
    let mut merged = Vec::with_capacity(existing.len() + replacements.len());
    let mut existing = existing.peekable();
    for replacement in replacements {
        while let Some(row) =
            existing.next_if(|row| cmp_stored(&row.borrow().0, &replacement.0).is_lt())
        {
            merged.push(retain(row));
        }
        while existing
            .next_if(|row| replacement.0.contains(&row.borrow().0))
            .is_some()
        {}
        merged.push(replacement);
    }
    merged.extend(existing.map(retain));
    merged
}

fn page_already_matches<Value: PartialEq>(
    existing: &[(StoredLocation, Value)],
    incoming: &[(StoredLocation, Value)],
) -> bool {
    let mut rows = existing.iter();
    incoming.iter().all(|update| {
        rows.find(|(key, _)| cmp_stored(key, &update.0) != Ordering::Less)
            .is_some_and(|(key, value)| eq_stored(key, &update.0) && value == &update.1)
    })
}

/// Apply updates in input order for each location, as sequential insertion would.
/// Only unordered batches need a stable sort. Compact equal runs in the same buffer.
pub(in crate::descriptors::dataflow) fn sort_and_dedup_last_wins<Value>(
    entries: &mut Vec<(DescriptorLocation, Value)>,
) {
    let Some(first_repeat_or_inversion) =
        entries.windows(2).position(|pair| pair[0].0 >= pair[1].0)
    else {
        return;
    };
    if !entries[first_repeat_or_inversion..].is_sorted_by(|earlier, later| earlier.0 <= later.0) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    // dedup_by passes the row it would discard first.
    entries.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        std::mem::swap(earlier, later);
        true
    });
}

pub(in crate::descriptors::dataflow) fn merge_sorted_owned<Value>(
    mut existing: Vec<(DescriptorLocation, Value)>,
    incoming: impl ExactSizeIterator<Item = (DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut incoming = incoming.peekable();
    let Some((first, _)) = incoming.peek() else {
        return existing;
    };
    if !existing.last().is_some_and(|(last, _)| last >= first) {
        existing.extend(incoming);
        return existing;
    }
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut existing = existing.into_iter().peekable();
    while let (Some(previous), Some((key, _))) = (existing.peek(), incoming.peek()) {
        match previous.0.cmp(key) {
            Ordering::Less => merged.push(existing.next().expect("peeked")),
            Ordering::Greater => merged.push(incoming.next().expect("peeked")),
            Ordering::Equal => {
                existing.next();
                merged.push(incoming.next().expect("peeked"));
            }
        }
    }
    merged.extend(existing);
    merged.extend(incoming);
    merged
}

fn merge_sorted_owned_rows<Value>(
    mut existing: ChunkRows<Value>,
    incoming: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
) -> ChunkRows<Value> {
    let mut incoming = incoming.peekable();
    let Some((first, _)) = incoming.peek() else {
        return existing;
    };
    if !existing
        .last()
        .is_some_and(|(last, _)| !cmp_stored(last, first).is_lt())
    {
        existing.extend(incoming);
        return existing;
    }
    merge_sorted_rows(existing.into_iter(), incoming, std::convert::identity)
}

fn merge_sorted_cloned<Value: Clone>(
    existing: &[(StoredLocation, Value)],
    incoming: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
) -> ChunkRows<Value> {
    merge_sorted_rows(existing.iter(), incoming.peekable(), Clone::clone)
}

// Move owned rows or clone retained shared rows only after resolving equal keys.
fn merge_sorted_rows<Value, Row: Borrow<(StoredLocation, Value)>>(
    existing: impl ExactSizeIterator<Item = Row>,
    mut incoming: std::iter::Peekable<impl ExactSizeIterator<Item = (StoredLocation, Value)>>,
    retain: impl Fn(Row) -> (StoredLocation, Value),
) -> ChunkRows<Value> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut existing = existing.peekable();
    while let (Some(previous), Some((key, _))) = (existing.peek(), incoming.peek()) {
        match cmp_stored(&previous.borrow().0, key) {
            Ordering::Less => merged.push(retain(existing.next().expect("peeked"))),
            Ordering::Greater => merged.push(incoming.next().expect("peeked")),
            Ordering::Equal => {
                existing.next();
                merged.push(incoming.next().expect("peeked"));
            }
        }
    }
    merged.extend(existing.map(retain));
    merged.extend(incoming);
    merged
}

impl<Value: Clone + PartialEq> Extend<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn extend<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(&mut self, items: Items) {
        let mut entries: Vec<(DescriptorLocation, Value)> = items.into_iter().collect();
        if entries.len() <= 4 {
            for (location, value) in entries {
                self.insert(location, value);
            }
            return;
        }
        sort_and_dedup_last_wins(&mut entries);
        self.extend_sorted(entries);
    }
}

impl<Value: Clone + PartialEq> FromIterator<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn from_iter<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(items: Items) -> Self {
        let mut locations = Self::new();
        locations.extend(items);
        locations
    }
}

impl<Value: Clone + PartialEq, const COUNT: usize> From<[(DescriptorLocation, Value); COUNT]>
    for LocationMap<Value>
{
    fn from(items: [(DescriptorLocation, Value); COUNT]) -> Self {
        items.into_iter().collect()
    }
}

impl<'map, Value> Iterator for Iter<'map, Value> {
    type Item = (&'map DescriptorLocation, &'map Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.next() {
                return Some((key.as_ref(), value));
            }
            self.current = self.pages.next()?.1.iter();
        }
    }
}

impl<'map, Value> IntoIterator for &'map LocationMap<Value> {
    type Item = (&'map DescriptorLocation, &'map Value);
    type IntoIter = Iter<'map, Value>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<Value: Clone> Iterator for IntoIter<Value> {
    type Item = (DescriptorLocation, Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.as_mut().and_then(Iterator::next) {
                let key = Arc::try_unwrap(key).unwrap_or_else(|shared| (*shared).clone());
                return Some((key, value));
            }
            if let Some(chunk) = self.chunks.as_mut().and_then(Iterator::next) {
                let rows = Arc::try_unwrap(chunk).unwrap_or_else(|shared| (*shared).clone());
                self.current = Some(rows.into_iter());
                continue;
            }
            let (_, page) = self.pages.next()?;
            let page = Arc::try_unwrap(page).unwrap_or_else(|shared| (*shared).clone());
            match page {
                PageData::Flat(rows) => {
                    self.chunks = None;
                    self.current = Some(rows.into_iter());
                }
                PageData::Chunked(chunks) => {
                    self.chunks = Some(chunks.into_iter());
                    self.current = None;
                }
            }
        }
    }
}

impl<Value: Clone> IntoIterator for LocationMap<Value> {
    type Item = (DescriptorLocation, Value);
    type IntoIter = IntoIter<Value>;

    fn into_iter(self) -> Self::IntoIter {
        IntoIter {
            pages: self.pages.into_pages().into_iter(),
            chunks: None,
            current: None,
        }
    }
}
