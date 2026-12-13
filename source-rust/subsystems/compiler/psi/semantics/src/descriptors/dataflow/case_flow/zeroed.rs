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

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ZeroedSubtree {
    pub(crate) structural_type: StructuralTypeId,
    /// Relative paths beneath the zeroed root whose tags may have been
    /// overwritten since zero-initialization. Sorted, deduplicated, and
    /// stripped of paths already subsumed by a coarser exclusion.
    excluded: Arc<[Vec<DescriptorPathSegment>]>,
}

impl ZeroedSubtree {
    pub(crate) fn fresh(structural_type: StructuralTypeId) -> Self {
        Self {
            structural_type,
            excluded: Arc::from([]),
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
        !self.excluded.is_empty()
            && self
                .excluded
                .iter()
                .any(|write| values::path_overwrites_tag(write, rel_path))
    }

    /// True if adding `rel_write` would leave `self` unchanged.
    pub(crate) fn write_is_noop(&self, rel_write: &[DescriptorPathSegment]) -> bool {
        !self.excluded.is_empty()
            && !rel_write.is_empty()
            && !matches!(rel_write, [DescriptorPathSegment::AnyElement])
            && self
                .excluded
                .iter()
                .any(|existing| path_covers(existing, rel_write))
    }

    /// Record a write to `rel_write` beneath this zeroed root. Returns `None`
    /// when the write invalidates the entire root (empty path or whole-array
    /// `AnyElement` write).
    pub(crate) fn exclude_write(&self, rel_write: &[DescriptorPathSegment]) -> Option<Self> {
        if rel_write.is_empty() || matches!(rel_write, [DescriptorPathSegment::AnyElement]) {
            return None;
        }
        if self.excluded.is_empty() {
            return Some(Self {
                structural_type: self.structural_type,
                excluded: Arc::from([rel_write.to_vec()]),
            });
        }
        if self
            .excluded
            .iter()
            .any(|existing| path_covers(existing, rel_write))
        {
            return Some(self.clone());
        }
        let mut next = Vec::with_capacity(self.excluded.len() + 1);
        for existing in self.excluded.iter() {
            if !path_covers(rel_write, existing) {
                next.push(existing.clone());
            }
        }
        next.push(rel_write.to_vec());
        compact_exclusions(&mut next)?;
        Some(Self {
            structural_type: self.structural_type,
            excluded: Arc::from(next),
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
        let mut next: Option<Vec<Vec<DescriptorPathSegment>>> = None;
        for rel_write in rel_writes {
            if rel_write.is_empty() || matches!(rel_write, [DescriptorPathSegment::AnyElement]) {
                return Some(None);
            }
            let covered = match &next {
                Some(paths) => paths
                    .iter()
                    .any(|existing| path_covers(existing, rel_write)),
                None => self
                    .excluded
                    .iter()
                    .any(|existing| path_covers(existing, rel_write)),
            };
            if covered {
                continue;
            }
            let paths = next.get_or_insert_with(|| self.excluded.to_vec());
            paths.retain(|existing| !path_covers(rel_write, existing));
            paths.push(rel_write.to_vec());
            if paths.len() > MAX_EXCLUDED_PATHS && compact_exclusions(paths).is_none() {
                return Some(None);
            }
        }
        let mut paths = next?;
        paths.sort();
        paths.dedup();
        Some(Some(Self {
            structural_type: self.structural_type,
            excluded: Arc::from(paths),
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
        if !values::contains_case(types, sub_type, &mut Vec::new(), &mut Vec::new()) {
            return None;
        }
        if self.excluded.is_empty() {
            return Some(Self::fresh(sub_type));
        }
        let mut next = Vec::new();
        for existing in self.excluded.iter() {
            if let Some(tail) = existing.strip_prefix(rel) {
                if tail.is_empty() {
                    return None;
                }
                next.push(tail.to_vec());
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
            next.push(existing[rel.len()..].to_vec());
        }
        if next.is_empty() {
            return Some(Self::fresh(sub_type));
        }
        compact_exclusions(&mut next)?;
        Some(Self {
            structural_type: sub_type,
            excluded: Arc::from(next),
        })
    }

    /// Meet two zeroed subtrees at the same root location across a branch join.
    /// Both sides guarantee zero-initialization except where either side wrote.
    pub(crate) fn intersect(&self, other: &Self) -> Option<Self> {
        if self.structural_type != other.structural_type {
            return None;
        }
        if Arc::ptr_eq(&self.excluded, &other.excluded) || self.excluded == other.excluded {
            return Some(self.clone());
        }
        if other.excluded.is_empty()
            || other
                .excluded
                .iter()
                .all(|path| self.excluded.iter().any(|mine| path_covers(mine, path)))
        {
            return Some(self.clone());
        }
        if self.excluded.is_empty()
            || self.excluded.iter().all(|path| {
                other
                    .excluded
                    .iter()
                    .any(|theirs| path_covers(theirs, path))
            })
        {
            return Some(other.clone());
        }
        let mut merged = Vec::with_capacity(self.excluded.len() + other.excluded.len());
        merged.extend(self.excluded.iter().cloned());
        merged.extend(other.excluded.iter().cloned());
        // Order broader paths first: if `path_covers(broad, narrow)` holds for
        // distinct paths, either `broad.len() < narrow.len()` or they have equal
        // length and `broad` has strictly more `AnyElement` segments. Thus a
        // later path can never subsume an earlier path, removing the backwards
        // `retain` pass completely.
        merged.sort_unstable_by(|left, right| {
            left.len()
                .cmp(&right.len())
                .then_with(|| any_element_count(right).cmp(&any_element_count(left)))
                .then_with(|| left.cmp(right))
        });
        merged.dedup();
        let mut write_index = 0usize;
        for read_index in 0..merged.len() {
            let covered = merged[..write_index]
                .iter()
                .any(|existing| path_covers(existing, &merged[read_index]));
            if !covered {
                if write_index != read_index {
                    merged.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        merged.truncate(write_index);
        compact_exclusions(&mut merged)?;
        Some(Self {
            structural_type: self.structural_type,
            excluded: Arc::from(merged),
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
    broad.iter().zip(narrow.iter()).all(|(b, n)| {
        b == n
            || matches!(
                (b, n),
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

fn compact_exclusions(paths: &mut Vec<Vec<DescriptorPathSegment>>) -> Option<()> {
    if paths.len() > 1 {
        paths.sort();
        paths.dedup();
    }
    if paths.len() <= MAX_EXCLUDED_PATHS {
        return Some(());
    }
    // Widen element-index segments into `AnyElement` so unrolled element writes
    // collapse into one conservative exclusion without dropping sibling fields.
    for path in paths.iter_mut() {
        for segment in path.iter_mut() {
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
    paths.sort();
    paths.dedup();
    // After widening, no concrete index segments remain, so `path_covers` is
    // exact slice prefix matching (`starts_with`). In lexicographically sorted
    // order, only the immediately preceding retained path can be a prefix of
    // the current path, collapsing subsumption to a single O(N) in-place pass.
    let mut write_index = 0usize;
    for read_index in 0..paths.len() {
        let covered = write_index > 0 && paths[read_index].starts_with(&paths[write_index - 1]);
        if !covered {
            if write_index != read_index {
                paths.swap(write_index, read_index);
            }
            write_index += 1;
        }
    }
    paths.truncate(write_index);
    if paths.len() > MAX_EXCLUDED_PATHS || paths.iter().any(|path| path.is_empty()) {
        return None;
    }
    Some(())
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
                StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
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
        let mut writes: Vec<Vec<DescriptorPathSegment>> = (0..=MAX_EXCLUDED_PATHS as u64)
            .map(|i| {
                vec![
                    DescriptorPathSegment::FixedIndex(i),
                    DescriptorPathSegment::Field(fid(1)),
                ]
            })
            .collect();
        writes.push(vec![
            DescriptorPathSegment::FixedIndex(7),
            DescriptorPathSegment::Field(fid(2)),
        ]);
        // Duplicate/subsumed write after widening must be a no-op.
        writes.push(vec![
            DescriptorPathSegment::FixedIndex(99),
            DescriptorPathSegment::Field(fid(1)),
        ]);

        let mut sequential = Some(base.clone());
        for write in &writes {
            sequential = sequential.and_then(|cur| cur.exclude_write(write));
        }
        let batched = base.exclude_writes_batch(writes.iter().map(Vec::as_slice));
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
        assert!(joined_lr.excluded.is_sorted());
        assert_eq!(
            joined_lr.excluded.as_ref(),
            &[
                vec![DescriptorPathSegment::FixedIndex(4)],
                vec![
                    DescriptorPathSegment::AnyElement,
                    DescriptorPathSegment::Field(fid(1)),
                ],
            ]
        );
    }
}
