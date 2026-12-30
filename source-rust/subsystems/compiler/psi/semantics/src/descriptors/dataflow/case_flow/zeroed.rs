//! Compact symbolic tracking of zero-initialized sum cases.
//!
//! `EstablishZeroedStructural` initializes every nested sum inside a value
//! (including every element of a fixed array) to its declared zero case.
//! Materializing one `CaseSet` entry per array element turns a single `zeroed`
//! record holding `[Item; 128]` into thousands of rows cloned at every CFG
//! step and branch join. Recording the zeroed root symbolically with the small
//! set of overwritten subpaths keeps establishment, transport, joins, and
//! summaries O(1) while answering exact case queries on demand.

use super::*;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
use semantic_vocabulary::StructuralCaseId;
use std::sync::Arc;

/// Cap on distinct relative exclusion paths kept on one zeroed root before
/// widening repeated `FixedIndex` segments into `Element` (and finally
/// retiring the symbolic root if still exceeded). Widening exclusions only
/// drops zeroed guarantees, never invents them.
const MAX_EXCLUDED_PATHS: usize = 64;

/// Flat `u32` CSR table of canonical relative exclusion paths beneath a
/// zeroed root. Stored inside `Option<Arc<ZeroedExclusions>>` so empty
/// (`fresh`) subtrees perform zero heap allocations and zero atomic refcount
/// operations across CFG copies and joins.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ZeroedExclusions {
    offsets: Vec<u32>, // Always length `path_count + 1` with `offsets[0] == 0`; path `i` is `segments[offsets[i]..offsets[i + 1]]`.
    segments: Vec<DescriptorPathSegment>, // Flattened relative exclusion paths stored in canonical sorted order after compaction.
}

impl ZeroedExclusions {
    fn with_capacity(path_cap: usize, segment_cap: usize) -> Self {
        let mut offsets = Vec::with_capacity(path_cap.saturating_add(1));
        offsets.push(0);
        Self {
            offsets,
            segments: Vec::with_capacity(segment_cap),
        }
    }

    fn from_single(path: &[DescriptorPathSegment]) -> Option<Arc<Self>> {
        let len = u32::try_from(path.len()).ok()?;
        Some(Arc::new(Self {
            offsets: vec![0, len],
            segments: path.to_vec(),
        }))
    }

    #[inline]
    fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn path(&self, index: usize) -> &[DescriptorPathSegment] {
        let start = self.offsets[index] as usize;
        let end = self.offsets[index + 1] as usize;
        &self.segments[start..end]
    }

    #[inline]
    fn iter(&self) -> impl Iterator<Item = &[DescriptorPathSegment]> + '_ {
        self.offsets
            .windows(2)
            .map(|bounds| &self.segments[bounds[0] as usize..bounds[1] as usize])
    }

    fn push(&mut self, path: &[DescriptorPathSegment]) -> Option<()> {
        let next_end = u32::try_from(self.segments.len().checked_add(path.len())?).ok()?;
        self.segments.extend_from_slice(path);
        self.offsets.push(next_end);
        Some(())
    }

    fn extend_from(&mut self, other: &Self) -> Option<()> {
        let base = self.segments.len();
        let total = base.checked_add(other.segments.len())?;
        u32::try_from(total).ok()?;
        self.segments.extend_from_slice(&other.segments);
        self.offsets.reserve(other.len());
        for &offset in &other.offsets[1..] {
            self.offsets.push((base + offset as usize) as u32);
        }
        Some(())
    }

    fn retain_uncovered(&mut self, covering: &[DescriptorPathSegment]) {
        let count = self.len();
        let mut write_path = 0usize;
        let mut write_seg = 0usize;
        for read_path in 0..count {
            let start = self.offsets[read_path] as usize;
            let end = self.offsets[read_path + 1] as usize;
            if path_covers(covering, &self.segments[start..end]) {
                continue;
            }
            if write_seg != start {
                self.segments.copy_within(start..end, write_seg);
            }
            write_seg += end - start;
            write_path += 1;
            self.offsets[write_path] = write_seg as u32;
        }
        self.segments.truncate(write_seg);
        self.offsets.truncate(write_path + 1);
    }

    fn widen_indices_in_place(&mut self) {
        for segment in &mut self.segments {
            if matches!(
                segment,
                DescriptorPathSegment::FixedIndex(_)
                    | DescriptorPathSegment::FixedRange { .. }
                    | DescriptorPathSegment::RuntimeIndex { .. }
            ) {
                *segment = DescriptorPathSegment::AnyElement;
            }
        }
    }

    fn pack_ordered(&self, order: &[u32]) -> Option<Self> {
        let mut total_segments = 0usize;
        for &path_index in order {
            total_segments = total_segments.checked_add(self.path(path_index as usize).len())?;
        }
        u32::try_from(total_segments).ok()?;
        let mut offsets = Vec::with_capacity(order.len() + 1);
        offsets.push(0);
        let mut segments = Vec::with_capacity(total_segments);
        for &path_index in order {
            segments.extend_from_slice(self.path(path_index as usize));
            offsets.push(segments.len() as u32);
        }
        Some(Self { offsets, segments })
    }

    fn sort_and_dedup_order_lex(&self, order: &mut Vec<u32>) {
        if order.len() <= 1 {
            return;
        }
        order.sort_unstable_by(|&left, &right| {
            self.path(left as usize).cmp(self.path(right as usize))
        });
        let mut unique_len = 1usize;
        for read in 1..order.len() {
            if self.path(order[read] as usize) != self.path(order[unique_len - 1] as usize) {
                order[unique_len] = order[read];
                unique_len += 1;
            }
        }
        order.truncate(unique_len);
    }

    fn compact_with_order(&mut self, mut order: Vec<u32>) -> Option<Self> {
        self.sort_and_dedup_order_lex(&mut order);
        if order.len() <= MAX_EXCLUDED_PATHS {
            if order
                .iter()
                .any(|&path_index| self.path(path_index as usize).is_empty())
            {
                return None;
            }
            return self.pack_ordered(&order);
        }
        // Widen element-index segments into `AnyElement` so unrolled element writes
        // collapse into one conservative exclusion without dropping sibling fields.
        self.widen_indices_in_place();
        self.sort_and_dedup_order_lex(&mut order);
        // After widening, no concrete index segments remain, so `path_covers` is
        // exact slice prefix matching (`starts_with`). In lexicographically sorted
        // order, only the immediately preceding retained path can be a prefix of
        // the current path, collapsing subsumption to a single O(N) in-place pass.
        let mut write_index = 0usize;
        for read_index in 0..order.len() {
            let candidate = self.path(order[read_index] as usize);
            let covered = write_index > 0
                && candidate.starts_with(self.path(order[write_index - 1] as usize));
            if !covered {
                order[write_index] = order[read_index];
                write_index += 1;
            }
        }
        order.truncate(write_index);
        if order.len() > MAX_EXCLUDED_PATHS
            || order
                .iter()
                .any(|&path_index| self.path(path_index as usize).is_empty())
        {
            return None;
        }
        self.pack_ordered(&order)
    }

    fn compact(mut self) -> Option<Self> {
        let count = u32::try_from(self.len()).ok()?;
        let order: Vec<u32> = (0..count).collect();
        self.compact_with_order(order)
    }

    fn compact_in_place(&mut self) -> Option<()> {
        let count = u32::try_from(self.len()).ok()?;
        let order: Vec<u32> = (0..count).collect();
        let compacted = self.compact_with_order(order)?;
        self.offsets = compacted.offsets;
        self.segments = compacted.segments;
        Some(())
    }

    fn sort_and_dedup(self) -> Option<Self> {
        let count = u32::try_from(self.len()).ok()?;
        let mut order: Vec<u32> = (0..count).collect();
        self.sort_and_dedup_order_lex(&mut order);
        self.pack_ordered(&order)
    }

    fn intersect_and_compact(mut self) -> Option<Self> {
        let count = u32::try_from(self.len()).ok()?;
        let mut order: Vec<u32> = (0..count).collect();
        // Order broader paths first: if `path_covers(broad, narrow)` holds for
        // distinct paths, either `broad.len() < narrow.len()` or they have equal
        // length and `broad` has strictly more `AnyElement` segments. Thus a
        // later path can never subsume an earlier path, removing the backwards
        // `retain` pass completely.
        order.sort_unstable_by(|&left_idx, &right_idx| {
            let left = self.path(left_idx as usize);
            let right = self.path(right_idx as usize);
            left.len()
                .cmp(&right.len())
                .then_with(|| any_element_count(right).cmp(&any_element_count(left)))
                .then_with(|| left.cmp(right))
        });
        let mut dedup_len = 0usize;
        for read in 0..order.len() {
            if dedup_len == 0
                || self.path(order[read] as usize) != self.path(order[dedup_len - 1] as usize)
            {
                order[dedup_len] = order[read];
                dedup_len += 1;
            }
        }
        order.truncate(dedup_len);
        let mut write_index = 0usize;
        for read_index in 0..order.len() {
            let candidate = self.path(order[read_index] as usize);
            let covered = order[..write_index]
                .iter()
                .any(|&existing| path_covers(self.path(existing as usize), candidate));
            if !covered {
                order[write_index] = order[read_index];
                write_index += 1;
            }
        }
        order.truncate(write_index);
        self.compact_with_order(order)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ZeroedSubtree {
    pub(crate) structural_type: StructuralTypeId, // Declared type of the zeroed root; `rel_path` queries walk downward from this type.
    /// Relative paths beneath the zeroed root whose tags may have been
    /// overwritten since zero-initialization. `None` when empty (zero allocation);
    /// otherwise sorted, deduplicated, and stripped of paths already subsumed
    /// by a coarser exclusion in one flat `u32` CSR table.
    excluded: Option<Arc<ZeroedExclusions>>,
}

impl ZeroedSubtree {
    pub(crate) fn fresh(structural_type: StructuralTypeId) -> Self {
        Self {
            structural_type,
            excluded: None,
        }
    }

    /// Return the declared zero case at `rel_path` beneath this zeroed root,
    /// or `None` if `rel_path` was overwritten, crosses a non-zero case, or
    /// does not name a sum/mixed type.
    pub(crate) fn case_at<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        rel_path: &[DescriptorPathSegment],
    ) -> Option<StructuralCaseId> {
        if self.excludes_tag(rel_path) {
            return None;
        }
        zeroed_case_at_path(types, self.structural_type, rel_path)
    }

    pub(crate) fn excludes_tag(&self, rel_path: &[DescriptorPathSegment]) -> bool {
        self.excluded.as_deref().is_some_and(|excluded| {
            excluded
                .iter()
                .any(|write| values::path_overwrites_tag(write, rel_path))
        })
    }

    /// True if adding `rel_write` would leave `self` unchanged.
    pub(crate) fn write_is_noop(&self, rel_write: &[DescriptorPathSegment]) -> bool {
        !rel_write.is_empty()
            && !matches!(rel_write, [DescriptorPathSegment::AnyElement])
            && self.excluded.as_deref().is_some_and(|excluded| {
                excluded
                    .iter()
                    .any(|existing| path_covers(existing, rel_write))
            })
    }

    /// Record a write to `rel_write` beneath this zeroed root. Returns `None`
    /// when the write invalidates the entire root (empty path or whole-array
    /// `AnyElement` write).
    pub(crate) fn exclude_write(&self, rel_write: &[DescriptorPathSegment]) -> Option<Self> {
        if rel_write.is_empty() || matches!(rel_write, [DescriptorPathSegment::AnyElement]) {
            return None;
        }
        let Some(excluded) = self.excluded.as_deref() else {
            return Some(Self {
                structural_type: self.structural_type,
                excluded: Some(ZeroedExclusions::from_single(rel_write)?),
            });
        };
        if excluded
            .iter()
            .any(|existing| path_covers(existing, rel_write))
        {
            return Some(self.clone());
        }
        let mut next = ZeroedExclusions::with_capacity(
            excluded.len() + 1,
            excluded.segments.len() + rel_write.len(),
        );
        for existing in excluded.iter() {
            if !path_covers(rel_write, existing) {
                next.push(existing)?;
            }
        }
        next.push(rel_write)?;
        let compacted = next.compact()?;
        Some(Self {
            structural_type: self.structural_type,
            excluded: Some(Arc::new(compacted)),
        })
    }

    /// Record a batch of writes beneath this zeroed root without allocating
    /// intermediate `Arc` slices. Returns `None` when every write is already
    /// covered (unchanged), `Some(None)` when a write or compaction invalidates
    /// the entire root, and `Some(Some(next))` when exclusions changed.
    pub(crate) fn exclude_writes_batch<'a>(
        &self,
        rel_writes: impl IntoIterator<Item = &'a [DescriptorPathSegment]>,
    ) -> Option<Option<Self>> {
        let mut next: Option<ZeroedExclusions> = None;
        for rel_write in rel_writes {
            if rel_write.is_empty() || matches!(rel_write, [DescriptorPathSegment::AnyElement]) {
                return Some(None);
            }
            let covered = match &next {
                Some(paths) => paths
                    .iter()
                    .any(|existing| path_covers(existing, rel_write)),
                None => self.excluded.as_deref().is_some_and(|excluded| {
                    excluded
                        .iter()
                        .any(|existing| path_covers(existing, rel_write))
                }),
            };
            if covered {
                continue;
            }
            let paths = next.get_or_insert_with(|| match self.excluded.as_deref() {
                Some(excluded) => excluded.clone(),
                None => ZeroedExclusions::with_capacity(4, rel_write.len()),
            });
            paths.retain_uncovered(rel_write);
            if paths.push(rel_write).is_none() {
                return Some(None);
            }
            if paths.len() > MAX_EXCLUDED_PATHS && paths.compact_in_place().is_none() {
                return Some(None);
            }
        }
        let paths = next?;
        if paths.is_empty() {
            return Some(Some(Self::fresh(self.structural_type)));
        }
        let Some(compacted) = paths.sort_and_dedup() else {
            return Some(None);
        };
        Some(Some(Self {
            structural_type: self.structural_type,
            excluded: Some(Arc::new(compacted)),
        }))
    }

    /// Project a zeroed subtree down to a strict descendant at `rel`, for
    /// copying/moving a field or fixed-array element out of a zeroed owner.
    pub(crate) fn slice_descendant<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        rel: &[DescriptorPathSegment],
    ) -> Option<Self> {
        if rel.is_empty() {
            return Some(self.clone());
        }
        if rel.contains(&DescriptorPathSegment::Referent) {
            return None;
        }
        let sub_type = zeroed_tip(types.clone(), self.structural_type, rel)?;
        if !values::contains_case(types, sub_type) {
            return None;
        }
        let Some(excluded) = self.excluded.as_deref() else {
            return Some(Self::fresh(sub_type));
        };
        let mut next = ZeroedExclusions::with_capacity(excluded.len(), excluded.segments.len());
        for existing in excluded.iter() {
            if let Some(tail) = existing.strip_prefix(rel) {
                if tail.is_empty() {
                    return None;
                }
                next.push(tail)?;
                continue;
            }
            if !crate::storage::place_paths::may_overlap(&Default::default(), existing, rel) {
                continue;
            }
            if existing.len() <= rel.len() {
                return None;
            }
            // `existing` overlaps `rel` via an earlier dynamic `Element`
            // segment and extends deeper into the copied element.
            next.push(&existing[rel.len()..])?;
        }
        if next.is_empty() {
            return Some(Self::fresh(sub_type));
        }
        let compacted = next.compact()?;
        Some(Self {
            structural_type: sub_type,
            excluded: Some(Arc::new(compacted)),
        })
    }

    /// Meet two zeroed subtrees at the same root location across a branch join.
    /// Both sides guarantee zero-initialization except where either side wrote.
    pub(crate) fn intersect(&self, other: &Self) -> Option<Self> {
        if self.structural_type != other.structural_type {
            return None;
        }
        let (left, right) = match (&self.excluded, &other.excluded) {
            (None, None) => return Some(Self::fresh(self.structural_type)),
            (Some(_), None) => return Some(self.clone()),
            (None, Some(_)) => return Some(other.clone()),
            (Some(left), Some(right)) => (left, right),
        };
        if Arc::ptr_eq(left, right) || left == right {
            return Some(self.clone());
        }
        if right
            .iter()
            .all(|path| left.iter().any(|mine| path_covers(mine, path)))
        {
            return Some(self.clone());
        }
        if left
            .iter()
            .all(|path| right.iter().any(|theirs| path_covers(theirs, path)))
        {
            return Some(other.clone());
        }
        let mut merged = ZeroedExclusions::with_capacity(
            left.len() + right.len(),
            left.segments.len() + right.segments.len(),
        );
        merged.extend_from(left)?;
        merged.extend_from(right)?;
        let compacted = merged.intersect_and_compact()?;
        Some(Self {
            structural_type: self.structural_type,
            excluded: Some(Arc::new(compacted)),
        })
    }
}

fn any_element_count(path: &[DescriptorPathSegment]) -> usize {
    path.iter()
        .filter(|segment| matches!(segment, DescriptorPathSegment::AnyElement))
        .count()
}

/// True if every storage location overwritten by `narrow` is already
/// overwritten by `broad`.
fn path_covers(broad: &[DescriptorPathSegment], narrow: &[DescriptorPathSegment]) -> bool {
    if broad.len() > narrow.len() {
        return false;
    }
    broad
        .iter()
        .zip(narrow.iter())
        .all(|(broad_segment, narrow_segment)| {
            broad_segment == narrow_segment
                || matches!(
                    (broad_segment, narrow_segment),
                    (
                        DescriptorPathSegment::AnyElement,
                        DescriptorPathSegment::FixedIndex(_)
                            | DescriptorPathSegment::FixedRange { .. }
                            | DescriptorPathSegment::RuntimeIndex { .. }
                            | DescriptorPathSegment::AnyElement
                    )
                )
        })
}

/// Walk `path` from `root_type` staying strictly inside zero-initialized
/// storage (record/common fields, literal fixed-array elements, and each sum's
/// declared `zero_case`). Returns the unique structural type at the tip.
pub(crate) fn zeroed_tip<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<StructuralTypeId> {
    let mut tip = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for segment in path {
        match segment {
            DescriptorPathSegment::Field(id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => types.unique(tip)?.shape.direct_fields()?,
                };
                let mut found = None;
                for field in fields {
                    if field.id == *id && !field.relevance.is_erased() {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(field);
                    }
                }
                tip = found?.field_type.as_structural()?;
            }
            DescriptorPathSegment::Case(id) if case_fields.is_none() => {
                let declaration = types.unique(tip)?;
                let (selected, _) = declaration.shape.zero_case()?;
                if selected.id != *id {
                    return None;
                }
                case_fields = Some(selected.fields.as_slice());
            }
            DescriptorPathSegment::FixedIndex(ordinal) if case_fields.is_none() => {
                let declaration = types.unique(tip)?;
                let StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } = declaration.shape
                else {
                    return None;
                };
                if *ordinal >= length {
                    return None;
                }
                tip = element;
            }
            _ => return None,
        }
    }
    case_fields.is_none().then_some(tip)
}

pub(crate) fn zeroed_case_at_path<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root_type: StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<StructuralCaseId> {
    let tip = zeroed_tip(types.clone(), root_type, path)?;
    let declaration = types.unique(tip)?;
    match declaration.shape {
        StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. } => {
            declaration.shape.zero_case().map(|(case, _)| case.id)
        }
        _ => None,
    }
}

/// Find the deepest zeroed root covering `location` (if any) and look up its
/// implied zero case at `location`.
pub(crate) fn lookup_in_map<'a>(
    map: &LocationMap<ZeroedSubtree>,
    types: impl crate::StructuralDeclarations<'a>,
    location: &DescriptorLocation,
) -> Option<StructuralCaseId> {
    if map.is_empty() {
        return None;
    }
    if let Some(subtree) = map.get_whole(location.root)
        && !location.path.contains(&DescriptorPathSegment::Referent)
        && let Some(case) = subtree.case_at(types.clone(), &location.path)
    {
        return Some(case);
    }
    if location.path.is_empty() {
        return None;
    }
    for (root_loc, subtree) in map.projected_rows(location.root) {
        if root_loc.contains(location) {
            let rel = &location.path[root_loc.path.len()..];
            if !rel.contains(&DescriptorPathSegment::Referent)
                && let Some(case) = subtree.case_at(types.clone(), rel)
            {
                return Some(case);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{ScalarType, StructuralFieldId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralRecordStorage,
        TerminalIdentityIndex,
    };

    const SCALAR: u64 = 1;
    const CHOICE: u64 = 2;
    const HOLDER: u64 = 3;
    const ARRAY: u64 = 4;

    fn tid(n: u64) -> StructuralTypeId {
        StructuralTypeId::new(n).unwrap()
    }

    fn cid(n: u64) -> StructuralCaseId {
        StructuralCaseId::new(n).unwrap()
    }

    fn fid(n: u64) -> StructuralFieldId {
        StructuralFieldId::new(n).unwrap()
    }

    fn decl(n: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: tid(n),
            identity: TerminalIdentityIndex(n as u32),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape,
        }
    }

    fn field(n: u32, member: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: fid(u64::from(n)),
            identity: TerminalIdentityIndex(n),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(tid(member)),
            storage: None,
        }
    }

    fn sample_types() -> Vec<StructuralTypeDeclaration> {
        vec![
            decl(
                SCALAR,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            decl(
                CHOICE,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: cid(1),
                            identity: TerminalIdentityIndex(1),
                            fields: vec![field(10, SCALAR)],
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: cid(2),
                            identity: TerminalIdentityIndex(2),
                            fields: Vec::new(),
                        },
                    ],
                },
            ),
            decl(
                HOLDER,
                StructuralTypeShape::Record {
                    fields: vec![field(1, CHOICE), field(2, CHOICE)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                ARRAY,
                StructuralTypeShape::FixedArray {
                    element: tid(HOLDER),
                    length: ArrayExtent::Literal(128),
                },
            ),
        ]
    }

    #[test]
    fn zeroed_array_answers_exact_cases_and_isolated_exclusions() {
        let types = sample_types();
        let index = crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(&types);
        let root = ZeroedSubtree::fresh(tid(ARRAY));

        let elem3_f1 = [
            DescriptorPathSegment::FixedIndex(3),
            DescriptorPathSegment::Field(fid(1)),
        ];
        let elem3_f2 = [
            DescriptorPathSegment::FixedIndex(3),
            DescriptorPathSegment::Field(fid(2)),
        ];
        let elem4_f1 = [
            DescriptorPathSegment::FixedIndex(4),
            DescriptorPathSegment::Field(fid(1)),
        ];
        assert_eq!(root.case_at(&index, &elem3_f1), Some(cid(1)));
        assert_eq!(root.case_at(&index, &elem4_f1), Some(cid(1)));

        // Overwriting elem[3].f1 leaves elem[3].f2 and elem[4].f1 zeroed.
        let after_f1 = root.exclude_write(&elem3_f1).unwrap();
        assert_eq!(after_f1.case_at(&index, &elem3_f1), None);
        assert_eq!(after_f1.case_at(&index, &elem3_f2), Some(cid(1)));
        assert_eq!(after_f1.case_at(&index, &elem4_f1), Some(cid(1)));

        // Writing a payload field inside elem[3].f2 keeps elem[3].f2's tag intact.
        let payload_write = [
            DescriptorPathSegment::FixedIndex(3),
            DescriptorPathSegment::Field(fid(2)),
            DescriptorPathSegment::Case(cid(1)),
            DescriptorPathSegment::Field(fid(10)),
        ];
        let after_payload = after_f1.exclude_write(&payload_write).unwrap();
        assert_eq!(after_payload.case_at(&index, &elem3_f2), Some(cid(1)));

        // Dynamic element write on f1 retires elem[4].f1 while preserving f2.
        let dyn_f1 = [
            DescriptorPathSegment::AnyElement,
            DescriptorPathSegment::Field(fid(1)),
        ];
        let after_dyn = after_f1.exclude_write(&dyn_f1).unwrap();
        assert_eq!(after_dyn.case_at(&index, &elem4_f1), None);
        assert_eq!(after_dyn.case_at(&index, &elem3_f2), Some(cid(1)));

        // Slicing elem[3] out of after_dyn retains f2 and drops f1.
        let elem3_slice = after_dyn
            .slice_descendant(&index, &[DescriptorPathSegment::FixedIndex(3)])
            .unwrap();
        assert_eq!(elem3_slice.structural_type, tid(HOLDER));
        assert_eq!(
            elem3_slice.case_at(&index, &[DescriptorPathSegment::Field(fid(1))]),
            None
        );
        assert_eq!(
            elem3_slice.case_at(&index, &[DescriptorPathSegment::Field(fid(2))]),
            Some(cid(1))
        );
    }

    #[test]
    fn intersect_combines_branch_exclusions_soundly() {
        let types = sample_types();
        let index = crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(&types);
        let base = ZeroedSubtree::fresh(tid(ARRAY));
        let left_write = [
            DescriptorPathSegment::FixedIndex(2),
            DescriptorPathSegment::Field(fid(1)),
        ];
        let right_write = [
            DescriptorPathSegment::FixedIndex(5),
            DescriptorPathSegment::Field(fid(2)),
        ];
        let left = base.exclude_write(&left_write).unwrap();
        let right = base.exclude_write(&right_write).unwrap();
        let joined = left.intersect(&right).unwrap();
        assert_eq!(joined.case_at(&index, &left_write), None);
        assert_eq!(joined.case_at(&index, &right_write), None);
        assert_eq!(
            joined.case_at(
                &index,
                &[
                    DescriptorPathSegment::FixedIndex(2),
                    DescriptorPathSegment::Field(fid(2)),
                ]
            ),
            Some(cid(1))
        );
    }

    #[test]
    fn exclude_writes_batch_matches_sequential_across_widening_and_invalidation() {
        let base = ZeroedSubtree::fresh(tid(ARRAY));
        // Cross MAX_EXCLUDED_PATHS (64) on field 1, then add a write on field 2.
        // Batch compaction must trigger at the exact same threshold as sequential
        // updates so field 2's write is not over-widened into AnyElement.
        let mut writes: Vec<[DescriptorPathSegment; 2]> = (0..=MAX_EXCLUDED_PATHS as u64)
            .map(|element_index| {
                [
                    DescriptorPathSegment::FixedIndex(element_index),
                    DescriptorPathSegment::Field(fid(1)),
                ]
            })
            .collect();
        writes.push([
            DescriptorPathSegment::FixedIndex(7),
            DescriptorPathSegment::Field(fid(2)),
        ]);
        // Duplicate/subsumed write after widening must be a no-op.
        writes.push([
            DescriptorPathSegment::FixedIndex(99),
            DescriptorPathSegment::Field(fid(1)),
        ]);

        let mut sequential = Some(base.clone());
        for write in &writes {
            sequential = sequential.and_then(|current_paths| current_paths.exclude_write(write));
        }
        let batched = base.exclude_writes_batch(writes.iter().map(|write| write.as_slice()));
        assert_eq!(batched, Some(sequential.clone()));

        // Re-applying already-covered writes reports None (unchanged).
        let already = sequential.unwrap();
        assert_eq!(
            already.exclude_writes_batch([
                [
                    DescriptorPathSegment::FixedIndex(12),
                    DescriptorPathSegment::Field(fid(1)),
                ]
                .as_slice(),
                [
                    DescriptorPathSegment::FixedIndex(7),
                    DescriptorPathSegment::Field(fid(2)),
                ]
                .as_slice(),
            ]),
            None
        );

        // Negative twin: a whole-array AnyElement write invalidates the entire root.
        assert_eq!(
            already.exclude_writes_batch([
                [
                    DescriptorPathSegment::FixedIndex(8),
                    DescriptorPathSegment::Field(fid(2)),
                ]
                .as_slice(),
                [DescriptorPathSegment::AnyElement].as_slice(),
            ]),
            Some(None)
        );
    }

    #[test]
    fn intersect_and_compact_preserve_canonical_subsumption_for_mixed_wildcards() {
        let base = ZeroedSubtree::fresh(tid(ARRAY));
        // Left branch writes specific indices + nested payload; right branch writes
        // a broader AnyElement on f1 and a shorter prefix on index 4.
        let left = base
            .exclude_write(&[
                DescriptorPathSegment::FixedIndex(1),
                DescriptorPathSegment::Field(fid(1)),
            ])
            .unwrap()
            .exclude_write(&[
                DescriptorPathSegment::FixedIndex(4),
                DescriptorPathSegment::Field(fid(2)),
                DescriptorPathSegment::Case(cid(1)),
                DescriptorPathSegment::Field(fid(10)),
            ])
            .unwrap();
        let right = base
            .exclude_write(&[
                DescriptorPathSegment::AnyElement,
                DescriptorPathSegment::Field(fid(1)),
            ])
            .unwrap()
            .exclude_write(&[DescriptorPathSegment::FixedIndex(4)])
            .unwrap();

        let joined_lr = left.intersect(&right).unwrap();
        let joined_rl = right.intersect(&left).unwrap();
        assert_eq!(joined_lr, joined_rl);
        let excluded = joined_lr.excluded.as_deref().unwrap();
        assert_eq!(excluded.len(), 2);
        assert_eq!(excluded.path(0), &[DescriptorPathSegment::FixedIndex(4)]);
        assert_eq!(
            excluded.path(1),
            &[
                DescriptorPathSegment::AnyElement,
                DescriptorPathSegment::Field(fid(1)),
            ]
        );
        assert!(excluded.path(0) < excluded.path(1));

        // Fresh zeroed roots carry `None` (no Arc allocation), and intersecting
        // with a fresh root preserves `None` or shares the existing `Arc`.
        assert!(base.excluded.is_none());
        assert!(base.intersect(&base).unwrap().excluded.is_none());
        let with_fresh = joined_lr.intersect(&base).unwrap();
        assert!(Arc::ptr_eq(
            joined_lr.excluded.as_ref().unwrap(),
            with_fresh.excluded.as_ref().unwrap(),
        ));
    }
}
