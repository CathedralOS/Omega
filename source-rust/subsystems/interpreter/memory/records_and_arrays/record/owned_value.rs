// Flat path-span arena and staging helper that captures an owned structural
// value together with its storage subtree, claim paths, and affine frontier.

use super::storage::{ConstructorStorage, ConstructorValue};
use crate::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
    StructuralOperationResult, StructuralPathSegment, StructuralResultClaimBinding,
};

// Stores many short structural paths in one contiguous segment buffer so
// resident cells avoid a separate heap `Vec` allocation per claim or hole path.
#[derive(Default)]
pub(crate) struct FlatSegmentSpans {
    segments: Vec<StructuralPathSegment>, // Concatenated path segments; dead interior slices are compacted lazily on `swap_remove`.
    spans: Vec<(u32, u32)>,               // `(start, len)` slices into `segments`.
}

impl FlatSegmentSpans {
    pub(crate) fn len(&self) -> usize {
        self.spans.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    pub(crate) fn get(&self, index: usize) -> Option<&[StructuralPathSegment]> {
        let &(start, len) = self.spans.get(index)?;
        let start = start as usize;
        Some(&self.segments[start..start + len as usize])
    }

    pub(crate) fn push(&mut self, path: &[StructuralPathSegment]) {
        let start = u32::try_from(self.segments.len())
            .expect("FlatSegmentSpans segment offset fits in u32");
        let len = u32::try_from(path.len()).expect("FlatSegmentSpans segment length fits in u32");
        self.segments.extend_from_slice(path);
        self.spans.push((start, len));
    }

    pub(crate) fn push_joined(
        &mut self,
        prefix: &[StructuralPathSegment],
        suffix: &[StructuralPathSegment],
    ) {
        let start = u32::try_from(self.segments.len())
            .expect("FlatSegmentSpans segment offset fits in u32");
        let len = u32::try_from(prefix.len() + suffix.len())
            .expect("FlatSegmentSpans segment length fits in u32");
        self.segments.reserve(prefix.len() + suffix.len());
        self.segments.extend_from_slice(prefix);
        self.segments.extend_from_slice(suffix);
        self.spans.push((start, len));
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &[StructuralPathSegment]> {
        self.spans.iter().map(|&(start, len)| {
            let start = start as usize;
            &self.segments[start..start + len as usize]
        })
    }

    pub(crate) fn swap_remove(&mut self, index: usize) {
        let (start, len) = self.spans.swap_remove(index);
        if self.spans.is_empty() {
            self.segments.clear();
        } else if start as usize + len as usize == self.segments.len() {
            self.segments.truncate(start as usize);
        } else if self.segments.len() > 256 {
            let live_segments: usize = self.spans.iter().map(|&(_, l)| l as usize).sum();
            if live_segments * 2 < self.segments.len() {
                let mut compacted = Vec::with_capacity(live_segments);
                for span in &mut self.spans {
                    let old_start = span.0 as usize;
                    let span_len = span.1 as usize;
                    let new_start = u32::try_from(compacted.len())
                        .expect("FlatSegmentSpans segment offset fits in u32");
                    compacted.extend_from_slice(&self.segments[old_start..old_start + span_len]);
                    span.0 = new_start;
                }
                self.segments = compacted;
            }
        }
    }

    pub(crate) fn sort_spans(&mut self) {
        if self.spans.len() <= 1 {
            return;
        }
        let segments = &self.segments;
        let span_slice = |&(start, len): &(u32, u32)| {
            let start = start as usize;
            &segments[start..start + len as usize]
        };
        if !self
            .spans
            .is_sorted_by(|a, b| span_slice(a) <= span_slice(b))
        {
            self.spans
                .sort_unstable_by(|a, b| span_slice(a).cmp(span_slice(b)));
        }
    }
}

pub(crate) struct StagedOwnedValue {
    pub(crate) value: TerminalStructuralValue,
    pub(crate) storage: ConstructorStorage,
    pub(crate) vacant_fields: FlatSegmentSpans, // Resident holes created by `Take` and cleared by exact-path `Write`.
    pub(crate) claim_paths: FlatSegmentSpans, // Value-relative paths of linear claims carried inside this value.
    pub(crate) affine_regions: Vec<OwnedAffineRegion>,
}

pub(crate) struct OwnedAffineRegion {
    pub(crate) path: Vec<StructuralPathSegment>,
    pub(crate) structural_type: StructuralTypeId,
}

impl TerminalExecution<'_> {
    pub(crate) fn stage_owned_value(
        &self,
        source: &StructuralArgument,
        structural_type: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
        identity_cursor: &mut Option<u64>,
    ) -> Result<StagedOwnedValue, TerminalInterpretError> {
        self.stage_owned_value_for_move(
            source,
            structural_type,
            multiplicity,
            identity_cursor,
            None,
        )
    }

    pub(crate) fn stage_owned_value_for_move(
        &self,
        source: &StructuralArgument,
        structural_type: StructuralTypeId,
        multiplicity: StructuralMultiplicity,
        identity_cursor: &mut Option<u64>,
        operation: Option<&terminal_psi::Operation>,
    ) -> Result<StagedOwnedValue, TerminalInterpretError> {
        if source.access != StructuralAccess::Owned {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let child = ConstructorValue::resolve(self, source)?;
        let (whole, projected) = child.memberships();
        let (qualifications, projected_qualifications) =
            if child.structural_type() == structural_type {
                (whole.to_vec(), projected.to_vec())
            } else {
                let operation = operation.ok_or_else(malformed)?;
                let machine = self.program.verified_machine(self.current_machine)?;
                let public = terminal_semantics::structural_qualifications::Memberships {
                    whole: whole.to_vec(),
                    projected: projected.to_vec(),
                };
                let result = operation.result.structural().ok_or_else(malformed)?;
                if result.structural_type != structural_type
                    || !self.program.package_sites()?.moved_owner_carries(
                        &self.program.catalogs,
                        machine,
                        operation,
                        child.structural_type(),
                        &public,
                    )
                {
                    return Err(malformed());
                }
                (
                    result.qualifications.clone(),
                    result.projected_qualifications.clone(),
                )
            };
        if let ConstructorValue::Access(value) = &child
            && crate::engine::custody::has_live_loan(self.reference_referents.as_map(), value)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "owned value cannot transfer while its storage is borrowed",
            ));
        }
        let claims = crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?;
        let mut claim_paths = FlatSegmentSpans::default();
        for (_, claim) in &claims {
            claim_paths.push(&claim.path);
        }
        let retained = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(identity_cursor)?,
            structural_type,
            qualifications,
            projected_qualifications,
            path: Vec::new(),
        };
        let frontier_start = StructuralAffineDiscard {
            place: source.place,
            path: Vec::new(),
            structural_type: StructuralTypeId::new(1).expect("1 is nonzero"),
        };
        let transfers_custody = !claims.is_empty()
            || self
                .live_affine_frontier
                .range(frontier_start..)
                .take_while(|region| region.place == source.place)
                .any(|region| {
                    terminal_semantics::structural_paths_may_overlap(&region.path, &source.path)
                });
        if multiplicity != StructuralMultiplicity::Unrestricted && !transfers_custody {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage(
            self,
            source,
            &child,
            &StructuralRuntimePlace::from(&retained),
            transfers_custody,
        )?;

        let expected = StructuralOperationResult {
            place: source.place,
            structural_type,
            multiplicity,
            qualifications: retained.qualifications.clone(),
            projected_qualifications: retained.projected_qualifications.clone(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: claims
                .into_iter()
                .map(|(identity, claim)| StructuralResultClaimBinding {
                    claim: identity,
                    path: claim.path,
                })
                .collect(),
        };
        let membership = |region: &StructuralAffineDiscard| {
            storage.case_at_projection(self, &retained, &region.path)
        };
        let mut frontier = SortedIdSet::new();
        self.stage_result_affine_frontier(&expected, &mut frontier, &membership)?;
        self.validate_transferred_affine_complement(source, &expected, &frontier, &membership)?;
        let affine_regions = frontier
            .into_iter()
            .map(|region| OwnedAffineRegion {
                path: region.path,
                structural_type: region.structural_type,
            })
            .collect();

        Ok(StagedOwnedValue {
            value: retained,
            storage,
            vacant_fields: FlatSegmentSpans::default(),
            claim_paths,
            affine_regions,
        })
    }
}
