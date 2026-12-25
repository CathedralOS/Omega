use std::cmp::Ordering;
use std::sync::Arc;

use semantic_vocabulary::PlaceId;

use crate::descriptors::descriptor_lifetimes::{
    DescriptorContentsStep, DescriptorLocation, DescriptorPathSegment,
};

use super::mutations::visit_ordered_pairs;
use super::{
    CHUNK_SPLIT_THRESHOLD, CHUNK_TARGET, ChunkRows, PageData, PageRowsIter, StoredLocation,
    cmp_stored, eq_stored,
};

#[inline]
pub(super) fn chunk_index_for<Value>(
    chunks: &[Arc<ChunkRows<Value>>],
    location: &DescriptorLocation,
) -> usize {
    let after = chunks.partition_point(|chunk| chunk[0].0.as_ref() <= location);
    after.saturating_sub(1)
}

pub(super) fn push_split_chunks<Value>(
    out: &mut Vec<Arc<ChunkRows<Value>>>,
    rows: ChunkRows<Value>,
) {
    let total = rows.len();
    if total == 0 {
        return;
    }
    if total <= CHUNK_SPLIT_THRESHOLD {
        out.push(Arc::new(rows));
        return;
    }
    push_split_chunks_iter(out, total, rows.into_iter());
}

pub(super) fn push_split_chunks_iter<Value>(
    out: &mut Vec<Arc<ChunkRows<Value>>>,
    total: usize,
    mut iter: impl Iterator<Item = (StoredLocation, Value)>,
) {
    if total == 0 {
        return;
    }
    let chunk_count = if total <= CHUNK_SPLIT_THRESHOLD {
        1
    } else {
        total.div_ceil(CHUNK_TARGET)
    };
    let base_size = total / chunk_count;
    let remainder = total % chunk_count;
    for chunk_index in 0..chunk_count {
        let len = base_size + usize::from(chunk_index < remainder);
        let mut chunk = Vec::with_capacity(len);
        for _ in 0..len {
            chunk.push(iter.next().expect("exact chunk count"));
        }
        out.push(Arc::new(chunk));
    }
}

impl<Value> PageData<Value> {
    pub(super) fn from_sorted_rows(rows: ChunkRows<Value>) -> Self {
        if rows.len() <= CHUNK_SPLIT_THRESHOLD {
            Self::Flat(rows)
        } else {
            let mut chunks = Vec::with_capacity(rows.len().div_ceil(CHUNK_TARGET));
            push_split_chunks(&mut chunks, rows);
            Self::Chunked(chunks)
        }
    }

    pub(super) fn iter(&self) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => PageRowsIter {
                chunks: [].iter(),
                current: rows.iter(),
            },
            Self::Chunked(chunks) => {
                let mut iter = chunks.iter();
                let current = iter.next().map_or([].iter(), |chunk| chunk.iter());
                PageRowsIter {
                    chunks: iter,
                    current,
                }
            }
        }
    }

    #[inline]
    pub(super) fn get_by(
        &self,
        compare: impl Fn(&DescriptorLocation) -> Ordering,
    ) -> Option<&Value> {
        let rows = match self {
            Self::Flat(rows) => rows,
            Self::Chunked(chunks) => {
                let after =
                    chunks.partition_point(|chunk| compare(&chunk[0].0) != Ordering::Greater);
                chunks[after.checked_sub(1)?].as_ref()
            }
        };
        let index = rows.binary_search_by(|(key, _)| compare(key)).ok()?;
        Some(&rows[index].1)
    }

    #[inline]
    pub(super) fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        self.get_by(|key| key.cmp(location))
    }

    #[inline]
    pub(in crate::descriptors::dataflow) fn get_by_parts(
        &self,
        root: PlaceId,
        path: &[DescriptorPathSegment],
    ) -> Option<&Value> {
        self.get_by(|key| {
            key.root
                .cmp(&root)
                .then_with(|| key.path.as_slice().cmp(path))
        })
    }

    /// Compare address steps in stored path order without materializing a path.
    /// A dynamic element sorts after all addresses and cannot be an exact hit.
    #[inline]
    pub(in crate::descriptors::dataflow) fn get_by_steps(
        &self,
        root: PlaceId,
        steps: &[DescriptorContentsStep],
    ) -> Option<&Value> {
        self.get_by(|key| {
            key.root.cmp(&root).then_with(|| {
                for (segment, step) in key.path.iter().zip(steps) {
                    let DescriptorContentsStep::Address(address) = step else {
                        return Ordering::Less;
                    };
                    let order = segment.cmp(address);
                    if order != Ordering::Equal {
                        return order;
                    }
                }
                key.path.len().cmp(&steps.len())
            })
        })
    }

    #[inline]
    pub(super) fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        self.get_by(|key| (key.root, !key.path.is_empty()).cmp(&(root, false)))
    }

    pub(super) fn iter_from(&self, start: &DescriptorLocation) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| key.as_ref() < start);
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| chunk[chunk.len() - 1].0.as_ref() < start);
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index =
                    chunks[chunk_index].partition_point(|(key, _)| key.as_ref() < start);
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    pub(super) fn rows_from(&self, root: PlaceId) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| key.root < root);
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| chunk[chunk.len() - 1].0.root < root);
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index = chunks[chunk_index].partition_point(|(key, _)| key.root < root);
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    pub(super) fn projected_from(&self, root: PlaceId) -> PageRowsIter<'_, Value> {
        let before_projected =
            |key: &DescriptorLocation| key.root < root || (key.root == root && key.path.is_empty());
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| before_projected(key));
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| before_projected(&chunk[chunk.len() - 1].0));
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index =
                    chunks[chunk_index].partition_point(|(key, _)| before_projected(key));
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    pub(super) fn projected_from_first_segment(
        &self,
        root: PlaceId,
        first_seg: crate::descriptors::descriptor_lifetimes::DescriptorPathSegment,
    ) -> PageRowsIter<'_, Value> {
        let before_seg = |key: &DescriptorLocation| match key.root.cmp(&root) {
            Ordering::Less => true,
            Ordering::Greater => false,
            Ordering::Equal => !key.path.first().is_some_and(|seg| *seg >= first_seg),
        };
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| before_seg(key));
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| before_seg(&chunk[chunk.len() - 1].0));
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index = chunks[chunk_index].partition_point(|(key, _)| before_seg(key));
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    pub(super) fn eq_rows(&self, other: &Self) -> bool
    where
        Value: PartialEq,
    {
        match (self, other) {
            (Self::Flat(left), Self::Flat(right)) => {
                left.len() == right.len()
                    && left.iter().zip(right.iter()).all(
                        |((left_key, left_value), (right_key, right_value))| {
                            eq_stored(left_key, right_key) && left_value == right_value
                        },
                    )
            }
            (Self::Chunked(left_chunks), Self::Chunked(right_chunks)) => {
                let (mut left_chunk_index, mut left_offset) = (0usize, 0usize);
                let (mut right_chunk_index, mut right_offset) = (0usize, 0usize);
                while left_chunk_index < left_chunks.len() && right_chunk_index < right_chunks.len()
                {
                    if left_offset == 0
                        && right_offset == 0
                        && Arc::ptr_eq(
                            &left_chunks[left_chunk_index],
                            &right_chunks[right_chunk_index],
                        )
                    {
                        left_chunk_index += 1;
                        right_chunk_index += 1;
                        continue;
                    }
                    let l_chunk = left_chunks[left_chunk_index].as_slice();
                    let r_chunk = right_chunks[right_chunk_index].as_slice();
                    let step = (l_chunk.len() - left_offset).min(r_chunk.len() - right_offset);
                    if !l_chunk[left_offset..left_offset + step]
                        .iter()
                        .zip(&r_chunk[right_offset..right_offset + step])
                        .all(|((left_key, left_value), (right_key, right_value))| {
                            eq_stored(left_key, right_key) && left_value == right_value
                        })
                    {
                        return false;
                    }
                    left_offset += step;
                    right_offset += step;
                    if left_offset == l_chunk.len() {
                        left_chunk_index += 1;
                        left_offset = 0;
                    }
                    if right_offset == r_chunk.len() {
                        right_chunk_index += 1;
                        right_offset = 0;
                    }
                }
                left_chunk_index == left_chunks.len() && right_chunk_index == right_chunks.len()
            }
            _ => {
                let mut left = self.iter();
                let mut right = other.iter();
                loop {
                    match (left.next(), right.next()) {
                        (None, None) => return true,
                        (Some((left_key, left_value)), Some((right_key, right_value)))
                            if eq_stored(left_key, right_key) && left_value == right_value => {}
                        _ => return false,
                    }
                }
            }
        }
    }
}

impl<Value: PartialEq> PartialEq for PageData<Value> {
    fn eq(&self, other: &Self) -> bool {
        self.eq_rows(other)
    }
}

impl<Value: Eq> Eq for PageData<Value> {}

impl<'a, Value> PageRowsIter<'a, Value> {
    #[inline]
    pub(super) fn empty() -> Self {
        Self {
            chunks: [].iter(),
            current: [].iter(),
        }
    }
}

impl<'a, Value> Iterator for PageRowsIter<'a, Value> {
    type Item = (&'a StoredLocation, &'a Value);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.next() {
                return Some((key, value));
            }
            self.current = self.chunks.next()?.iter();
        }
    }
}

pub(super) fn visit_page_differences<Value>(
    left: &PageData<Value>,
    right: &PageData<Value>,
    same: &mut impl FnMut(&Value, &Value) -> bool,
    visit: &mut impl FnMut(&StoredLocation, Option<&Value>, Option<&Value>),
) {
    match (left, right) {
        (PageData::Chunked(lc), PageData::Chunked(rc)) => {
            let (mut li, mut lo) = (0usize, 0usize);
            let (mut ri, mut ro) = (0usize, 0usize);
            while li < lc.len() && ri < rc.len() {
                if lo == 0 && ro == 0 && Arc::ptr_eq(&lc[li], &rc[ri]) {
                    li += 1;
                    ri += 1;
                    continue;
                }
                let (lk, lv) = &lc[li][lo];
                let (rk, rv) = &rc[ri][ro];
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        visit(lk, Some(lv), None);
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                    }
                    Ordering::Greater => {
                        visit(rk, None, Some(rv));
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                    Ordering::Equal => {
                        if !same(lv, rv) {
                            visit(lk, Some(lv), Some(rv));
                        }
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
            while li < lc.len() {
                for (k, v) in &lc[li][lo..] {
                    visit(k, Some(v), None);
                }
                li += 1;
                lo = 0;
            }
            while ri < rc.len() {
                for (k, v) in &rc[ri][ro..] {
                    visit(k, None, Some(v));
                }
                ri += 1;
                ro = 0;
            }
        }
        _ => {
            visit_ordered_pairs(left.iter(), right.iter(), |key, l, r| match (l, r) {
                (Some(lv), Some(rv)) if same(lv, rv) => {}
                _ => visit(key, l, r),
            });
        }
    }
}
