// Borrowed-storage projections, overlap regions, alias-DAG resolution, carried
// writable referents, and call-site write-frame instantiation.
//
// Each `Projection` carries two synchronized views of a borrow:
//   - A conservative overlap bound (`path`, `exact`, `indirect`, `window`,
//     `captured_at`) that `Region::overlaps` uses to test aliasing.
//   - A step-by-step captured `address` (`Vec<AddressStep>`) and
//     `DescriptorPrefix` so composition (`Projection::then`), coordinate
//     erasure (`without_runtime_coordinates_in_type`), and view/window queries
//     retain exact field or element identity whenever it is provable, while
//     falling back cleanly to the conservative bound when an address is
//     forgotten or exceeds the 4096-step work limit.
//
// For calls, `carried_writable_referents_indexed` enumerates every writable
// referent and `ElementView` reachable through an argument, and
// `call_write_regions_indexed` / `precise_call_write_regions` instantiate a
// callee's `published_writes` (or transitive sum-case write frame) onto the
// caller's actuals.

// Scope boundary: this file owns projection algebra, call-site write-region
// instantiation, and local alias-DAG expansion (`resolve`). Whole-module
// write-frame inference, SCC-parallel summary computation, portable conversion,
// and validation live in `write_frames.rs`; native address provenance lives in
// sibling `native_borrows/`.

// Unit tests live in `tests.rs` and inline `#[test]` modules below.

mod write_frames;
pub use write_frames::{
    DirectWriteFrameDependency, DirectWriteFrameRequest, ForwardedWriteFrameSite, WriteFrameError,
    direct_write_frame_dependencies, inferred_published_write_frames,
    inferred_published_write_frames_for_in, inferred_published_write_frames_in,
    inferred_write_frames, portable_write_frame, portable_write_frame_dependency,
    portable_write_path, validate_write_frames, validate_write_frames_with_analyses,
};

use semantic_vocabulary::{BlockId, PlaceId, StructuralTypeId, ValueId};
use terminal_psi::StructuralPathSegment;

pub type Position = (BlockId, u32);
/// Flat CSR table mapping each alias `PlaceId` to its `(source, prefix)` entries.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AliasSources {
    aliases: Vec<(PlaceId, u32, u32)>,
    entries: Vec<(PlaceId, Projection)>,
}

impl AliasSources {
    pub fn push_alias(
        &mut self,
        alias: PlaceId,
        sources: impl IntoIterator<Item = (PlaceId, Projection)>,
    ) {
        let start =
            u32::try_from(self.entries.len()).expect("AliasSources entry start fits in u32");
        self.entries.extend(sources);
        let end = u32::try_from(self.entries.len()).expect("AliasSources entry end fits in u32");
        self.aliases.push((alias, start, end));
    }

    pub fn sources(&self, alias: PlaceId) -> Option<&[(PlaceId, Projection)]> {
        self.aliases
            .iter()
            .find(|(entry_alias, _, _)| *entry_alias == alias)
            .map(|&(_, start, end)| &self.entries[start as usize..end as usize])
    }
}

/// Flat CSR range-pool of contiguous segment slices indexed by end offsets.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SegmentPool<Segment> {
    segments: Vec<Segment>,
    ends: Vec<u32>,
}

impl<Segment> Default for SegmentPool<Segment> {
    fn default() -> Self {
        Self {
            segments: Vec::new(),
            ends: Vec::new(),
        }
    }
}

impl<Segment> SegmentPool<Segment> {
    pub fn len(&self) -> usize {
        self.ends.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ends.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<&[Segment]> {
        let end = *self.ends.get(index)? as usize;
        let start = if index == 0 {
            0
        } else {
            self.ends[index - 1] as usize
        };
        Some(&self.segments[start..end])
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[Segment]> + '_ {
        (0..self.ends.len()).map(|index| {
            let start = if index == 0 {
                0
            } else {
                self.ends[index - 1] as usize
            };
            let end = self.ends[index] as usize;
            &self.segments[start..end]
        })
    }

    pub(crate) fn try_reserve_exact(&mut self, entries: usize, segments: usize) -> Option<()> {
        u32::try_from(self.segments.len().checked_add(segments)?).ok()?;
        self.ends.try_reserve_exact(entries).ok()?;
        self.segments.try_reserve_exact(segments).ok()?;
        Some(())
    }

    pub(crate) fn push(&mut self, slice: &[Segment]) -> Option<()>
    where
        Segment: Clone,
    {
        let end = u32::try_from(self.segments.len().checked_add(slice.len())?).ok()?;
        self.segments.extend_from_slice(slice);
        self.ends.push(end);
        Some(())
    }

    pub(crate) fn push_mut(
        &mut self,
        template: &[Segment],
        patch: impl FnOnce(&mut [Segment]),
    ) -> Option<()>
    where
        Segment: Clone,
    {
        let start = self.segments.len();
        let end = u32::try_from(start.checked_add(template.len())?).ok()?;
        self.segments.extend_from_slice(template);
        patch(&mut self.segments[start..]);
        self.ends.push(end);
        Some(())
    }
}

impl SegmentPool<terminal_psi::ResolvedStructuralPathSegment> {
    fn repeat_element(&mut self, first: usize, prefix_len: usize, length: u64) -> Option<()> {
        let end_entry = self.ends.len();
        if end_entry == first || length <= 1 {
            return Some(());
        }
        let repeat_count = usize::try_from(length - 1).ok()?;
        let additional_entries = (end_entry - first).checked_mul(repeat_count)?;
        let first_segment = if first == 0 {
            0
        } else {
            self.ends[first - 1] as usize
        };
        let end_segment = self.segments.len();
        let additional_segments = (end_segment - first_segment).checked_mul(repeat_count)?;
        u32::try_from(end_segment.checked_add(additional_segments)?).ok()?;
        self.ends.try_reserve(additional_entries).ok()?;
        self.segments.try_reserve(additional_segments).ok()?;
        for index in 1..length {
            for position in first..end_entry {
                let source_start = if position == 0 {
                    0
                } else {
                    self.ends[position - 1] as usize
                };
                let source_end = self.ends[position] as usize;
                let dest_start = self.segments.len();
                self.segments.extend_from_within(source_start..source_end);
                self.segments[dest_start + prefix_len] =
                    terminal_psi::ResolvedStructuralPathSegment::FixedIndex(index);
                self.ends.push(self.segments.len() as u32);
            }
        }
        Some(())
    }
}

/// Writable referents carried by a call argument, split into exact static
/// paths and writable `ElementView` descriptors, whose elements and anything
/// those elements carry are invalidated through their resolved backings.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CarriedWritableReferents {
    pub exact: SegmentPool<terminal_psi::ResolvedStructuralPathSegment>,
    pub element_views: SegmentPool<terminal_psi::ResolvedStructuralPathSegment>,
}

impl CarriedWritableReferents {
    pub fn is_empty(&self) -> bool {
        self.exact.is_empty() && self.element_views.is_empty()
    }
}

/// The referents a callee can store into through the `@mutable` references
/// carried by a value it receives with `access`: exact paths relative to the
/// value and ending in `Referent` (outermost first), plus any writable
/// `ElementView` descriptors, whose elements the callee can store into.
/// Lowering writes each of them at a call that has no narrower frame,
/// and the checker derives the same rows, because a caller's fact
/// survives a call only when its storage is disjoint from the callee's
/// frame, "aliases included" (dependent_values.md, "Mutation frames").
/// A shared or write-only borrow of the value grants no store through
/// what it carries, and a shared reference grants none beneath it
/// (loans.md, "Reborrow lineage and access"). `None` when the referents
/// are not a finite list of exact paths or view descriptors: a recursive
/// type or an array of open extent carrying references.
#[cfg(test)]
pub fn carried_exclusive_referents(
    types: &[terminal_psi::StructuralTypeDeclaration],
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> Option<CarriedWritableReferents> {
    carried_writable_referents(types, structural_type, access, false)
}

pub fn carried_writable_referents(
    types: &[terminal_psi::StructuralTypeDeclaration],
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
    upgrade: bool,
) -> Option<CarriedWritableReferents> {
    let type_index = crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(types);
    carried_writable_referents_indexed(&type_index, structural_type, access, upgrade)
}

pub fn carried_writable_referents_indexed(
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
    upgrade: bool,
) -> Option<CarriedWritableReferents> {
    use terminal_psi::{
        ResolvedStructuralPathSegment as Segment, StructuralAccess, StructuralFieldType,
        StructuralTypeShape,
    };

    let walk = matches!(
        access,
        StructuralAccess::Owned | StructuralAccess::MutableBorrow
    ) || (upgrade && access == StructuralAccess::SharedBorrow);
    if !walk {
        return Some(CarriedWritableReferents::default());
    }

    // Only the current branch is active. Siblings may revisit the same type
    // with a different prefix and must emit distinct paths in declaration order.
    enum Step<I> {
        Enter,
        Fields(I, bool),
        Referent,
        Array {
            length: Option<u64>,
            first_exact: usize,
            first_view: usize,
        },
        View,
    }

    let mut found = CarriedWritableReferents::default();
    let mut active = arena::IdSet::<StructuralTypeId>::new();
    let mut prefix = Vec::new();
    let mut stack = vec![(structural_type, 0, true, Step::Enter)];
    // Whether the just-completed subtree carries a writable path, including
    // when an enclosing view or array suppressed emission.
    let mut carries = false;
    while let Some((id, base, emit, step)) = stack.pop() {
        prefix.truncate(base);
        match step {
            Step::Enter => {
                if !active.insert(id) {
                    return None;
                }
                carries = false;
                let declaration = types.find(id)?;
                match &declaration.shape {
                    StructuralTypeShape::Reference { referent, access } => {
                        let descend = *access == StructuralAccess::MutableBorrow
                            || (upgrade && *access == StructuralAccess::SharedBorrow);
                        if descend || *access == StructuralAccess::WriteOnlyBorrow {
                            prefix.push(Segment::Referent);
                            if emit {
                                found.exact.push(&prefix)?;
                            }
                            if descend {
                                stack.push((id, base, emit, Step::Referent));
                                stack.push((*referent, prefix.len(), emit, Step::Enter));
                                continue;
                            }
                            carries = true;
                        }
                    }
                    StructuralTypeShape::FixedArray { element, length } => {
                        let length = length.literal().filter(|length| *length <= 4096);
                        let expand = emit && length.is_some_and(|length| length > 0);
                        let after = Step::Array {
                            length,
                            first_exact: found.exact.len(),
                            first_view: found.element_views.len(),
                        };
                        prefix.push(Segment::FixedIndex(0));
                        stack.push((id, base, emit, after));
                        stack.push((*element, prefix.len(), expand, Step::Enter));
                        continue;
                    }
                    StructuralTypeShape::ElementView {
                        element,
                        access: Some(access),
                    } if upgrade || *access == StructuralAccess::MutableBorrow => {
                        stack.push((id, base, emit, Step::View));
                        stack.push((*element, base, false, Step::Enter));
                        continue;
                    }
                    _ => {
                        stack.push((
                            id,
                            base,
                            emit,
                            Step::Fields(declaration.shape.fields_with_case(), false),
                        ));
                        continue;
                    }
                }
            }
            Step::Fields(mut fields, previous) => {
                carries |= previous;
                if let Some((case, field, child)) = fields.find_map(|(case, field)| {
                    let StructuralFieldType::Structural(child) = field.field_type else {
                        return None;
                    };
                    (!field.relevance.is_erased()).then_some((case, field.id, child))
                }) {
                    if let Some(case) = case {
                        prefix.push(Segment::Case(case.id));
                    }
                    prefix.push(Segment::Field(field));
                    stack.push((id, base, emit, Step::Fields(fields, carries)));
                    stack.push((child, prefix.len(), emit, Step::Enter));
                    continue;
                }
            }
            Step::Referent => carries = true,
            Step::Array {
                length,
                first_exact,
                first_view,
            } => {
                if carries {
                    let length = length?;
                    if emit && length > 0 {
                        found.exact.repeat_element(first_exact, base, length)?;
                        found
                            .element_views
                            .repeat_element(first_view, base, length)?;
                    }
                    carries = length > 0;
                }
            }
            Step::View => {
                if emit {
                    found.element_views.push(&prefix)?;
                }
                carries = true;
            }
        }
        active.remove(id);
    }
    Some(found)
}

/// The checked formal identifies how the callee can change this region. A
/// shared formal with only inline atomic mutation cannot replace the storage.
pub struct CallWriteRegion {
    pub region: Region,
    pub shared_atomic: bool,
    /// When `precise_call_write_regions` retains a direct write through a
    /// sum-case reference field (`Case(..).Field(..).Referent..`), this keeps
    /// the exact referent path so callers invalidate the referent backing
    /// without widening across the enclosing sum's discriminant.
    pub referent_path: Option<Vec<StructuralPathSegment>>,
}

impl CallWriteRegion {
    pub fn written_storage_path(&self) -> Vec<StructuralPathSegment> {
        self.referent_path
            .clone()
            .unwrap_or_else(|| self.region.written_storage_path())
    }
}

fn write_frame_actual_compatible_application(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    actual: Option<semantic_vocabulary::StructuralTypeId>,
    formal: semantic_vocabulary::StructuralTypeId,
) -> bool {
    let (Some(actual_decl), Some(formal_decl)) =
        (actual.and_then(|ty| types.find(ty)), types.find(formal))
    else {
        return false;
    };
    if !actual_decl.declaration_identity.is_absent()
        && actual_decl.declaration_identity == formal_decl.declaration_identity
    {
        return true;
    }
    use terminal_psi::StructuralTypeShape::{
        ByteSequence, ElementView, FixedArray, PrimitiveScalar, Reference,
    };
    match (&actual_decl.shape, &formal_decl.shape) {
        (PrimitiveScalar(left), PrimitiveScalar(right)) => left == right,
        (ByteSequence(left), ByteSequence(right)) => left.is_borrowed() == right.is_borrowed(),
        (
            ElementView {
                element: left_element,
                access: left_access,
            },
            ElementView {
                element: right_element,
                access: right_access,
            },
        ) => {
            let access_compatible = match (*left_access, *right_access) {
                (None, None) | (None, Some(terminal_psi::StructuralAccess::SharedBorrow)) => true,
                (Some(actual_access), None) => {
                    actual_access != terminal_psi::StructuralAccess::WriteOnlyBorrow
                }
                (Some(actual_access), Some(formal_access)) => {
                    terminal_psi::structural_access_covers(actual_access, formal_access)
                }
                _ => false,
            };
            access_compatible
                && (left_element == right_element
                    || write_frame_actual_compatible_application(
                        types,
                        Some(*left_element),
                        *right_element,
                    ))
        }
        (
            FixedArray {
                element: left_element,
                ..
            },
            ElementView {
                element: right_element,
                ..
            },
        ) => {
            left_element == right_element
                || write_frame_actual_compatible_application(
                    types,
                    Some(*left_element),
                    *right_element,
                )
        }
        (FixedArray { .. }, ByteSequence(right)) => {
            right.is_borrowed() && crate::fixed_byte_extent(types, actual_decl.id).is_some()
        }
        (
            Reference {
                referent: left_referent,
                access: left_access,
            },
            Reference {
                referent: right_referent,
                access: right_access,
            },
        ) => {
            terminal_psi::structural_access_covers(*left_access, *right_access)
                && (left_referent == right_referent
                    || write_frame_actual_compatible_application(
                        types,
                        Some(*left_referent),
                        *right_referent,
                    ))
        }
        (
            FixedArray {
                element: left_element,
                length: left_length,
            },
            FixedArray {
                element: right_element,
                length: right_length,
            },
        ) => {
            left_length == right_length
                && (left_element == right_element
                    || write_frame_actual_compatible_application(
                        types,
                        Some(*left_element),
                        *right_element,
                    ))
        }
        _ => false,
    }
}

fn write_frame_selected_type(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[StructuralPathSegment],
    formal: semantic_vocabulary::StructuralTypeId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    crate::runtime_structural_path_tip(types, root, path)
        .map(|declaration| declaration.id)
        .or_else(|| {
            crate::borrowed_primitive_projection_declaration(types, root, path, Some(formal))
        })
        .or_else(|| {
            let window = crate::fixed_collection_storage_window(types, root, path)?;
            crate::runtime_structural_path_tip(types, root, window.backing_path)
                .map(|declaration| declaration.id)
        })
}

pub fn call_write_regions_indexed(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
) -> Result<Option<Vec<CallWriteRegion>>, String> {
    use semantic_vocabulary::CanonicalStructuralPathSegment;

    let Some(call) = terminal_psi::direct_call_parts(&operation.kind) else {
        return Ok(None);
    };
    let callee = if let Some(fast) = usize::try_from(call.callee.get() - 1)
        .ok()
        .and_then(|pos| module.machines.get(pos))
        .filter(|m| m.id == call.callee)
    {
        fast
    } else {
        let mut callees = module
            .machines
            .iter()
            .filter(|callee| callee.id == call.callee);
        let callee = callees.next().ok_or("write-frame call has no callee")?;
        if callees.next().is_some() {
            return Err("write-frame call has an ambiguous callee".to_owned());
        }
        callee
    };
    let Some(frame) = &callee.contract.published_writes else {
        return Ok(None);
    };
    if call.structural_arguments.len() != callee.structural_parameters.len() {
        return Err("write-frame actuals do not match the structural telescope".to_owned());
    }
    let mut regions = Vec::with_capacity(frame.len());
    for (ordinal, fields) in frame {
        let (kind, parameter) = callee
            .contract
            .write_formal(*ordinal)
            .ok_or("write frame names a missing formal")?;
        if kind == terminal_psi::BoundaryParameterKind::Scalar {
            if !fields.is_empty() {
                return Err("native address write frame cannot carry structural fields".to_owned());
            }
            let actual = call
                .arguments
                .get(parameter)
                .ok_or("write frame has no scalar actual")?;
            let address = crate::storage::native_borrows::address_origin(module, caller, *actual);
            if address.expired
                || address.opaque
                || address.sources.is_empty()
                || !address.parameters.is_empty()
            {
                return Ok(None);
            }
            for (at, source) in address.observed_sources() {
                // A scalar actual retains the storage observed by address_of,
                // even if its temporary descriptor has since been released.
                let mut projection = Projection::new(&source.path);
                projection.captured_at = Some(at);
                regions.push(CallWriteRegion {
                    region: Region {
                        root: Some(source.place),
                        projection,
                    },
                    shared_atomic: false,
                    referent_path: None,
                });
            }
            continue;
        }
        let formal = callee
            .structural_parameters
            .get(parameter)
            .ok_or("write frame names a missing structural formal")?;
        let actual = call
            .structural_arguments
            .get(parameter)
            .ok_or("write frame has no evaluated actual")?;
        let root = caller
            .structural_place_type(actual.place)
            .ok_or("write-frame actual has no declared root")?;
        let selected = write_frame_selected_type(types, root, &actual.path, formal.structural_type);
        if selected != Some(formal.structural_type) {
            if write_frame_actual_compatible_application(types, selected, formal.structural_type) {
                // Distinct applications (including lifetime-instantiated views)
                // can assign different local type/field IDs. Keep the full
                // borrow ceiling until the frame's fields can be mapped to the
                // actual type. Call checking still verifies the exact type and
                // its const arguments.
                return Ok(None);
            }
            return Err("write-frame actual does not have its formal's exact type".to_owned());
        }
        let field_path: Vec<_> = fields
            .iter()
            .copied()
            .map(CanonicalStructuralPathSegment::Field)
            .collect();
        let relative = if let Some((&last, _)) = fields.split_last() {
            let relative = crate::canonical_field_storage_region(
                types,
                formal.structural_type,
                &field_path[..fields.len() - 1],
                last,
            );
            if relative.len() != fields.len() {
                return Err("write frame does not follow its formal's declared fields".to_owned());
            }
            relative
        } else {
            Vec::new()
        };
        let mutation = crate::shared_mutation_indexed(types, formal.structural_type, &field_path);
        if mutation == crate::SharedMutation::Unbounded
            || crate::canonical_structural_path_tip(types, formal.structural_type, &field_path)
                .is_some_and(|declaration| {
                    matches!(
                        declaration.shape,
                        terminal_psi::StructuralTypeShape::Reference { .. }
                            | terminal_psi::StructuralTypeShape::ElementView { .. }
                            | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    )
                })
        {
            return Ok(None);
        }
        let Some(region) = crate::projected_storage_region(&actual.path, relative) else {
            return Ok(None);
        };
        regions.push(CallWriteRegion {
            region: Region {
                root: Some(actual.place),
                projection: Projection::from_storage_path(region),
            },
            shared_atomic: formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && actual.access == formal.access
                && mutation == crate::SharedMutation::Inline,
            referent_path: None,
        });
    }
    Ok(Some(regions))
}

// Each declaration is queued at most once across the entire write frame.
// A one-based link connects only words with pending bits. Zero ends the list.
#[derive(Clone, Copy, Default)]
struct SumWord {
    seen: u64,
    pending: u64,
    next: usize,
}

#[derive(Default)]
struct SumReachability {
    inline_index: usize,
    inline: SumWord,
    words: Box<[SumWord]>,
    head: usize,
}

impl SumReachability {
    // Keep the first touched word inline even when the root is late in a
    // large catalog. Size the remaining storage only on crossing a word.
    fn word(&mut self, index: usize) -> &mut SumWord {
        if index == self.inline_index {
            &mut self.inline
        } else {
            &mut self.words[index]
        }
    }

    fn schedule(
        &mut self,
        types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
        identity: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        let Some(slot) = types.position(identity) else {
            return false;
        };
        let index = slot / 64;
        if self.inline.seen == 0 {
            self.inline_index = index;
        } else if index != self.inline_index && self.words.is_empty() {
            self.words = vec![SumWord::default(); types.len().div_ceil(64)].into_boxed_slice();
        }
        let bit = 1u64 << (slot % 64);
        let head = self.head;
        let word = self.word(index);
        if word.seen & bit == 0 {
            word.seen |= bit;
            let was_empty = word.pending == 0;
            word.pending |= bit;
            if was_empty {
                word.next = head;
                self.head = index + 1;
            }
        }
        true
    }

    fn pop(&mut self) -> Option<usize> {
        let index = self.head.checked_sub(1)?;
        let word = self.word(index);
        let bit = word.pending.trailing_zeros() as usize;
        word.pending &= word.pending - 1;
        if word.pending == 0 {
            self.head = word.next;
        }
        Some(index * 64 + bit)
    }
}

fn type_may_reach_sum(
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    work: &mut SumReachability,
) -> bool {
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};
    if !work.schedule(types, root) {
        return true;
    }
    while let Some(slot) = work.pop() {
        match &types.types()[slot].shape {
            StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::TypeParameter => return true,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_) => {}
            StructuralTypeShape::Reference {
                referent: child, ..
            }
            | StructuralTypeShape::ElementView { element: child, .. }
            | StructuralTypeShape::FixedArray { element: child, .. } => {
                if !work.schedule(types, *child) {
                    return true;
                }
            }
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    if !field.relevance.is_erased()
                        && let StructuralFieldType::Structural(child) = field.field_type
                        && !work.schedule(types, child)
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Returns `false` when no entry of `callee.contract.published_writes` can
/// possibly contain a sum-case payload write (`DescriptorPathSegment::Case`),
/// allowing `precise_call_write_regions` to skip computing the transitive
/// precise write frame and use `call_write_regions_indexed` directly.
fn published_writes_may_reach_sum(
    types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>,
    callee: &terminal_psi::TerminalMachine,
) -> bool {
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};
    let Some(frame) = &callee.contract.published_writes else {
        return false;
    };
    let mut work = SumReachability::default();
    for (ordinal, fields) in frame {
        let Some((kind, parameter)) = callee.contract.write_formal(*ordinal) else {
            return true;
        };
        if kind == terminal_psi::BoundaryParameterKind::Scalar {
            continue;
        }
        let Some(formal) = callee.structural_parameters.get(parameter) else {
            return true;
        };
        let mut current = formal.structural_type;
        let mut reached_scalar = false;
        for &field_id in fields {
            let Some(declaration) = types.find(current) else {
                return true;
            };
            let record_fields = match &declaration.shape {
                StructuralTypeShape::Record { fields, .. } => fields,
                StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::TypeParameter => return true,
                _ => return true,
            };
            let Some(field) = record_fields.iter().find(|field| field.id == field_id) else {
                return true;
            };
            match field.field_type {
                StructuralFieldType::Structural(next) => current = next,
                _ => {
                    reached_scalar = true;
                    break;
                }
            }
        }
        if !reached_scalar && type_may_reach_sum(types, current, &mut work) {
            return true;
        }
    }
    false
}

/// Like [`call_write_regions`], but for direct calls whose callee body lives in
/// `module` and has a checked `published_writes` frame, retains sum-case
/// payload subpaths from the internal transitive write frame. Writes beneath a
/// sum case invalidate that payload without claiming the sum's discriminant
/// changed. A shared formal qualifies when the write is an inline atomic cell
/// of the payload, the only change a shared borrow permits. Falls back to
/// [`call_write_regions`] whenever no case-payload write
/// appears or any target cannot be projected precisely.
pub fn precise_call_write_regions(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptors::dataflow::DescriptorAnalysis<'_>,
) -> Result<Option<Vec<CallWriteRegion>>, String> {
    use crate::descriptors::dataflow::StorageWriteTarget;
    use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
    use semantic_vocabulary::CanonicalStructuralPathSegment;

    let Some(call) = terminal_psi::direct_call_parts(&operation.kind) else {
        return Ok(None);
    };
    let callee = if let Some(fast) = usize::try_from(call.callee.get() - 1)
        .ok()
        .and_then(|pos| module.machines.get(pos))
        .filter(|m| m.id == call.callee)
    {
        fast
    } else {
        let mut callees = module
            .machines
            .iter()
            .filter(|callee| callee.id == call.callee);
        let callee = callees.next().ok_or("write-frame call has no callee")?;
        if callees.next().is_some() {
            return Err("write-frame call has an ambiguous callee".to_owned());
        }
        callee
    };
    if callee
        .contract
        .published_writes
        .as_ref()
        .is_none_or(Vec::is_empty)
        || callee.blocks.is_empty()
        || !published_writes_may_reach_sum(analysis.type_index(), callee)
    {
        return call_write_regions_indexed(module, caller, operation, analysis.type_index());
    }
    let targets = analysis
        .precise_write_frame(callee.id)
        .map_err(str::to_owned)?;
    let Some(targets) = targets.as_deref().and_then(Option::as_deref) else {
        return call_write_regions_indexed(module, caller, operation, analysis.type_index());
    };
    let has_case_write = targets.iter().any(|target| {
        matches!(
            target,
            StorageWriteTarget::Storage(location)
                if location
                    .path
                    .iter()
                    .any(|segment| matches!(segment, DescriptorPathSegment::Case(_)))
        )
    });
    if !has_case_write {
        return call_write_regions_indexed(module, caller, operation, analysis.type_index());
    }
    if call.structural_arguments.len() != callee.structural_parameters.len() {
        return Err("write-frame actuals do not match the structural telescope".to_owned());
    }
    let types = analysis.type_index();
    let mut regions = Vec::with_capacity(targets.len());
    for target in targets {
        match target {
            StorageWriteTarget::Unlocated => {
                return call_write_regions_indexed(module, caller, operation, types);
            }
            StorageWriteTarget::NativeAddress(formal) => {
                let Some(parameter) = callee
                    .parameters
                    .iter()
                    .position(|parameter| parameter.id == *formal)
                else {
                    return call_write_regions_indexed(module, caller, operation, types);
                };
                let actual = call
                    .arguments
                    .get(parameter)
                    .ok_or("write frame has no scalar actual")?;
                let address =
                    crate::storage::native_borrows::address_origin(module, caller, *actual);
                if address.expired
                    || address.opaque
                    || address.sources.is_empty()
                    || !address.parameters.is_empty()
                {
                    return Ok(None);
                }
                for (at, source) in address.observed_sources() {
                    let mut projection = Projection::new(&source.path);
                    projection.captured_at = Some(at);
                    regions.push(CallWriteRegion {
                        region: Region {
                            root: Some(source.place),
                            projection,
                        },
                        shared_atomic: false,
                        referent_path: None,
                    });
                }
            }
            StorageWriteTarget::Storage(location) => {
                let mut parameters = callee
                    .structural_parameters
                    .iter()
                    .enumerate()
                    .filter(|(_, parameter)| parameter.place == location.root);
                let (Some((position, formal)), None) = (parameters.next(), parameters.next())
                else {
                    return call_write_regions_indexed(module, caller, operation, types);
                };
                let actual = call
                    .structural_arguments
                    .get(position)
                    .ok_or("write frame has no evaluated actual")?;
                let root = caller
                    .structural_place_type(actual.place)
                    .ok_or("write-frame actual has no declared root")?;
                let selected =
                    write_frame_selected_type(types, root, &actual.path, formal.structural_type);
                if selected != Some(formal.structural_type) {
                    if write_frame_actual_compatible_application(
                        types,
                        selected,
                        formal.structural_type,
                    ) {
                        return Ok(None);
                    }
                    return Err(
                        "write-frame actual does not have its formal's exact type".to_owned()
                    );
                }
                if location
                    .path
                    .iter()
                    .any(|segment| matches!(segment, DescriptorPathSegment::Referent))
                {
                    if formal.access == terminal_psi::StructuralAccess::SharedBorrow {
                        return call_write_regions_indexed(module, caller, operation, types);
                    }
                    let mut static_prefix = Vec::with_capacity(location.path.len());
                    for segment in &location.path {
                        match segment {
                            DescriptorPathSegment::Field(_)
                            | DescriptorPathSegment::Case(_)
                            | DescriptorPathSegment::FixedIndex(_)
                            | DescriptorPathSegment::Referent => {
                                static_prefix.push(*segment);
                            }
                            _ => break,
                        }
                    }
                    while static_prefix
                        .last()
                        .is_some_and(|segment| matches!(segment, DescriptorPathSegment::Case(_)))
                    {
                        static_prefix.pop();
                    }
                    if !static_prefix
                        .iter()
                        .any(|segment| matches!(segment, DescriptorPathSegment::Referent))
                    {
                        return call_write_regions_indexed(module, caller, operation, types);
                    }
                    let Some(resolved_relative) =
                        types.descriptor_path(formal.structural_type, &static_prefix)
                    else {
                        return call_write_regions_indexed(module, caller, operation, types);
                    };
                    if let Some(tip_type) =
                        types.descriptor_location_type(formal.structural_type, &static_prefix)
                        && types.find(tip_type).is_some_and(|declaration| {
                            matches!(
                                declaration.shape,
                                terminal_psi::StructuralTypeShape::Reference { .. }
                                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                            )
                        })
                    {
                        return Ok(None);
                    }
                    let mut full_path =
                        Vec::with_capacity(actual.path.len() + resolved_relative.len());
                    full_path.extend_from_slice(&actual.path);
                    full_path.extend(resolved_relative);
                    regions.push(CallWriteRegion {
                        region: Region {
                            root: Some(actual.place),
                            projection: Projection::from_storage_path(full_path.clone()),
                        },
                        shared_atomic: false,
                        referent_path: Some(full_path),
                    });
                    continue;
                }
                let mut canonical_path = Vec::with_capacity(location.path.len());
                for segment in &location.path {
                    match segment {
                        DescriptorPathSegment::Field(field) => {
                            canonical_path.push(CanonicalStructuralPathSegment::Field(*field));
                        }
                        DescriptorPathSegment::Case(case) => {
                            canonical_path.push(CanonicalStructuralPathSegment::Case(*case));
                        }
                        DescriptorPathSegment::FixedIndex(index) => {
                            canonical_path.push(CanonicalStructuralPathSegment::FixedIndex(*index));
                        }
                        _ => break,
                    }
                }
                while canonical_path.last().is_some_and(|segment| {
                    matches!(segment, CanonicalStructuralPathSegment::Case(_))
                }) {
                    canonical_path.pop();
                }
                let Some(relative) = crate::canonical_storage_region(
                    &module.types.structural_types,
                    formal.structural_type,
                    &canonical_path,
                ) else {
                    return call_write_regions_indexed(module, caller, operation, types);
                };
                let mutation =
                    crate::shared_mutation_indexed(types, formal.structural_type, &canonical_path);
                // A callee can change a shared formal only through an inline
                // atomic cell. Any other write keeps the whole-formal frame.
                let shared = formal.access == terminal_psi::StructuralAccess::SharedBorrow;
                if shared && mutation != crate::SharedMutation::Inline {
                    return call_write_regions_indexed(module, caller, operation, types);
                }
                if mutation == crate::SharedMutation::Unbounded
                    || crate::canonical_structural_path_tip(
                        types,
                        formal.structural_type,
                        &canonical_path,
                    )
                    .is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            terminal_psi::StructuralTypeShape::Reference { .. }
                                | terminal_psi::StructuralTypeShape::ElementView { .. }
                                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                        )
                    })
                {
                    return Ok(None);
                }
                let Some(region) = crate::projected_storage_region(&actual.path, relative) else {
                    return Ok(None);
                };
                regions.push(CallWriteRegion {
                    region: Region {
                        root: Some(actual.place),
                        projection: Projection::from_storage_path(region),
                    },
                    shared_atomic: shared && actual.access == formal.access,
                    referent_path: None,
                });
            }
        }
    }
    Ok(Some(regions))
}

// Resolve the last window and its presentation once. Direct views still
// require the caller's parameter authority before exposing a backing.
enum WindowCarrier<'types> {
    FixedArray {
        byte_recast: bool,
        element_offsets: Option<(ValueId, ValueId)>,
    },
    View(&'types terminal_psi::StructuralTypeShape),
}

struct WindowPresentation<'address, 'types> {
    carrier: WindowCarrier<'types>,
    path: std::borrow::Cow<'address, [StructuralPathSegment]>,
    depth: usize,
    presentation: semantic_vocabulary::StructuralTypeId,
}

impl WindowPresentation<'_, '_> {
    fn into_backing(self) -> Vec<StructuralPathSegment> {
        match self.path {
            std::borrow::Cow::Borrowed(path) => path[..self.depth].to_vec(),
            std::borrow::Cow::Owned(mut path) => {
                path.truncate(self.depth);
                path
            }
        }
    }
}

/// An inline read through a fixed-array reference to a captured window.
pub struct CapturedArrayWindow {
    pub(crate) byte_recast: bool,
    /// Endpoints counted in elements of the backing array. A byte recast
    /// uses the same units only when the backing elements are bytes.
    pub element_offsets: Option<(ValueId, ValueId)>,
    path: Vec<StructuralPathSegment>,
    depth: usize,
    pub presentation: semantic_vocabulary::StructuralTypeId,
}

impl CapturedArrayWindow {
    pub fn backing(&self) -> &[StructuralPathSegment] {
        &self.path[..self.depth]
    }

    pub fn selection(&self) -> &[StructuralPathSegment] {
        &self.path[self.depth + 1..]
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Projection {
    address: Option<Vec<AddressStep>>,
    descriptor: DescriptorPrefix,
    /// The derivation includes a checked upgrade of this backing.
    pub(crate) upgraded_mutability: bool,
    /// This storage bounds the lifetime of a native borrow; its static layout
    /// need not describe the address or type used to access the native value.
    native_enclosing_storage: bool,
    /// This storage bounds a `WithinRegion` public call result to its enclosing
    /// input descriptor without asserting an exact inline sub-field address.
    within_region_enclosing_storage: bool,
    /// Formed by `view_resident_mut` over a resident `Extent`: borrows the
    /// `Extent` for loan soundness, while writes through the view mutate the
    /// resident payload memory rather than the `Extent` descriptor itself.
    resident_extent_view: bool,
    pub path: Vec<StructuralPathSegment>, // Conservative static prefix (plus at most one leading FixedRange/RuntimeIndex).
    pub exact: bool, // True iff `path` names the exact selected storage with no trailing indirection/window.
    pub indirect: bool, // True when the projection crosses an unaliased reference beyond `path`.
    pub window: Option<(ValueId, ValueId)>, // Active `(start, end)` bounds of the outermost captured slice window.
    pub captured_at: Option<Position>, // Producer `(block, op)` that captured the runtime index or window; `None` if repeated.
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DescriptorPrefix {
    Open(Vec<StructuralPathSegment>),
    Closed(Vec<StructuralPathSegment>),
    // The original descriptor remains known, but its element indices do
    // not address the converted window. Keep both ends of the conversion.
    Converted {
        path: Vec<StructuralPathSegment>,
        source: StructuralTypeId,
        target: StructuralTypeId,
    },
    Unknown,
}

/// One step of a projection's captured address. Stripping runtime
/// coordinates for publication erases each runtime selector to a
/// coordinate-free step rather than forgetting the whole address, so a
/// returned view of one runtime element still names the storage after
/// that element (`cells[*].x`) instead of the whole array it lies in.
/// A forgotten public region has no address at all, which keeps the
/// two kinds of inexact bound apart.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum AddressStep {
    Path(Vec<StructuralPathSegment>, Option<Position>),
    Window {
        start: ValueId,
        end: ValueId,
        at: Position,
        /// A byte-window recast records the type established by its layout proof.
        referent: Option<semantic_vocabulary::StructuralTypeId>,
        /// The same instruction selected this window from a previous
        /// result of itself. Each selection stays inside its predecessor,
        /// but a single execution's offsets cannot identify the result.
        repeated: bool,
    },
    /// A callee's ordinal cannot be used as a caller-local scalar. Only an
    /// index captured at a live producer instruction can name a returned element.
    ErasedElement {
        captured: bool,
    },
    /// A runtime window whose bounds were stripped. It selects some part of
    /// the storage the steps before it name, so that storage bounds it:
    /// "unresolved callee-local range coordinates retain the whole enclosing
    /// backing conservatively" (byte_views.md). `interval` keeps bounds that
    /// were constants at the window's producer, for the readers that can
    /// use an exact range.
    ErasedWindow {
        interval: Option<(u64, u64)>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CapturedAddressShape {
    Finite,
    TrailingWindows,
    InteriorWindow,
}

// Validation borrows the capture records. Only a reader that needs a
// contiguous path spanning several records pays to join their segments.
struct ValidatedAddress<'address> {
    steps: &'address [AddressStep],
    shape: CapturedAddressShape,
    first_path: &'address [StructuralPathSegment],
    segment_count: usize,
    last_window_depth: usize,
}

impl<'address> ValidatedAddress<'address> {
    fn segments(&self) -> std::borrow::Cow<'address, [StructuralPathSegment]> {
        if self.segment_count == self.first_path.len() {
            return std::borrow::Cow::Borrowed(self.first_path);
        }
        let mut path = Vec::with_capacity(self.segment_count);
        for step in self.steps {
            if let AddressStep::Path(segments, _) = step {
                path.extend_from_slice(segments);
            }
        }
        std::borrow::Cow::Owned(path)
    }
}

fn fixed_byte_array_length(
    types: &[terminal_psi::StructuralTypeDeclaration],
    root_type: semantic_vocabulary::StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<u64> {
    if !crate::projection_stays_in_inline_storage(types.iter(), root_type, path) {
        return None;
    }
    let array = crate::runtime_structural_path_tip(types.iter(), root_type, path)?;
    if !matches!(
        array.shape,
        terminal_psi::StructuralTypeShape::FixedArray { .. }
    ) {
        return None;
    }
    crate::fixed_byte_extent(types.iter(), array.id)
}

impl Projection {
    /// The fixed array presents the view's payload at the same address. Keep
    /// the original descriptor path when recording the type used for reads.
    pub(crate) fn fixed_array_presentation(array: semantic_vocabulary::StructuralTypeId) -> Self {
        let mut projection = Self::new(&[]);
        projection.address = Some(vec![AddressStep::Path(
            vec![StructuralPathSegment::RepresentationView {
                structural_type: array,
                stored_scalar: None,
            }],
            None,
        )]);
        projection
    }

    pub(crate) fn only_presents_array(&self) -> bool {
        self.path.is_empty()
            && self.exact
            && !self.upgraded_mutability
            && !self.native_enclosing_storage
            && !self.within_region_enclosing_storage
            && !self.resident_extent_view
            && matches!(self.address.as_deref(), Some([AddressStep::Path(path, None)])
                if matches!(path.as_slice(), [StructuralPathSegment::RepresentationView { stored_scalar: None, .. }]))
    }

    pub fn new(path: &[StructuralPathSegment]) -> Self {
        Self::from_storage_path(path.to_vec())
    }

    fn from_storage_path(path: Vec<StructuralPathSegment>) -> Self {
        let mut projection = Self::storage_bound(&path);
        if projection.exact {
            projection.descriptor = DescriptorPrefix::Open(path.clone());
        }
        projection.address = Some(if path.is_empty() {
            Vec::new()
        } else {
            vec![AddressStep::Path(path, None)]
        });
        projection
    }

    // A selector can bound the storage without determining its address.
    // The caller supplies either a capture or a declared descriptor.
    fn storage_bound(path: &[StructuralPathSegment]) -> Self {
        let static_length = path
            .iter()
            .position(|segment| {
                !matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::RepresentationView { .. }
                )
            })
            .unwrap_or(path.len());
        let bounded_length = static_length
            + usize::from(matches!(
                path.get(static_length),
                Some(
                    StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RuntimeIndex { .. }
                )
            ));
        Self {
            upgraded_mutability: false,
            native_enclosing_storage: false,
            within_region_enclosing_storage: false,
            resident_extent_view: false,
            descriptor: DescriptorPrefix::Unknown,
            path: path[..bounded_length].to_vec(),
            exact: static_length == path.len(),
            indirect: static_length < path.len() && crate::crosses_unaliased_reference(path),
            address: None,
            window: None,
            captured_at: None,
        }
    }

    /// An exclusive reborrow of exactly the same storage, formed by the
    /// checked mutability upgrade operation.
    pub fn upgraded() -> Self {
        Self {
            upgraded_mutability: true,
            ..Self::new(&[])
        }
    }

    pub(crate) fn erased_element() -> Self {
        Self {
            upgraded_mutability: false,
            native_enclosing_storage: false,
            within_region_enclosing_storage: false,
            resident_extent_view: false,
            descriptor: DescriptorPrefix::Unknown,
            address: Some(vec![AddressStep::ErasedElement { captured: false }]),
            path: Vec::new(),
            exact: false,
            indirect: false,
            window: None,
            captured_at: None,
        }
    }

    /// The selected address within an admitted invocation's region is unknown,
    /// while the typed path named by the public header is retained in full.
    pub(crate) fn declared_reference_region(path: &[StructuralPathSegment]) -> Self {
        Self {
            descriptor: DescriptorPrefix::Closed(path.to_vec()),
            exact: false,
            ..Self::storage_bound(path)
        }
    }

    pub(crate) fn declared_reference_path(&self) -> Option<&[StructuralPathSegment]> {
        match &self.descriptor {
            DescriptorPrefix::Closed(path) | DescriptorPrefix::Converted { path, .. } => Some(path),
            _ => None,
        }
    }

    pub(crate) fn into_native_enclosing_storage(mut self) -> Self {
        self.native_enclosing_storage = true;
        self
    }

    pub fn is_native_enclosing_storage(&self) -> bool {
        self.native_enclosing_storage
    }

    pub(crate) fn into_within_region_enclosing_storage(mut self) -> Self {
        self.within_region_enclosing_storage = true;
        self
    }

    /// True when this projection bounds a `WithinRegion` public call result to
    /// its enclosing input descriptor path (`!indirect && !exact`).
    pub fn is_within_region_enclosing_storage(&self) -> bool {
        self.within_region_enclosing_storage
            && self.address.is_none()
            && self.original_descriptor_path().is_some()
    }

    pub(crate) fn into_resident_extent_view(mut self) -> Self {
        self.resident_extent_view = true;
        self
    }

    pub fn is_resident_extent_view(&self) -> bool {
        self.resident_extent_view
    }

    pub fn at(mut self, position: Position) -> Self {
        if let Some(steps) = &mut self.address {
            for step in steps {
                if let AddressStep::Path(path, captured @ None) = step
                    && path.iter().any(|segment| segment.runtime_index().is_some())
                {
                    *captured = Some(position);
                }
            }
        }
        if self.window.is_some()
            || self
                .path
                .iter()
                .any(|segment| segment.runtime_index().is_some())
        {
            self.captured_at = Some(position);
        }
        self
    }

    pub(crate) fn is_captured_element(&self) -> bool {
        matches!(self.address.as_deref(), Some([AddressStep::Path(steps, Some(_))])
            if matches!(steps.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }]))
    }

    /// Recover the complete captured address, including fields after a
    /// dynamic selector. A widened region or a window has no single such
    /// path; a dynamic coordinate must retain its formation point.
    pub fn captured_storage_path(&self) -> Option<Vec<StructuralPathSegment>> {
        if self.indirect || self.window.is_some() {
            return None;
        }
        let mut result = Vec::new();
        for step in self.address.as_ref()? {
            let AddressStep::Path(path, at) = step else {
                return None;
            };
            if path.iter().any(|segment| segment.runtime_index().is_some()) && at.is_none() {
                return None;
            }
            result.extend_from_slice(path);
        }
        Some(result)
    }

    /// Access rules name the field that an operation uses. A case payload
    /// retains this address even though its alias bound includes the whole sum.
    pub(crate) fn static_access_path(
        &self,
    ) -> Option<std::borrow::Cow<'_, [StructuralPathSegment]>> {
        if self.window.is_some()
            || self.captured_at.is_some()
            || self.is_native_enclosing_storage()
            || self.is_within_region_enclosing_storage()
            || self.is_resident_extent_view()
        {
            return None;
        }
        if !self.indirect && self.exact {
            return Some(std::borrow::Cow::Borrowed(&self.path));
        }
        let mut path = Vec::new();
        for step in self.address.as_ref()? {
            let AddressStep::Path(segments, at) = step else {
                return None;
            };
            if segments
                .iter()
                .any(|segment| segment.runtime_index().is_some())
                && at.is_none()
            {
                return None;
            }
            path.extend_from_slice(segments);
        }
        path.iter()
            .all(|step| {
                matches!(
                    step,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                        | StructuralPathSegment::Referent
                        | StructuralPathSegment::RepresentationView { .. }
                )
            })
            .then_some(std::borrow::Cow::Owned(path))
    }

    /// A window changes the origin of an index but preserves its element
    /// type. Its selections can inventory carriers without identifying a
    /// physical location. The depth of the last window distinguishes a
    /// subview from a complete element selected within it. A reference
    /// crossing may introduce another lender.
    pub(crate) fn captured_window_carrier_path(
        &self,
    ) -> Option<(Vec<StructuralPathSegment>, usize)> {
        let mut path = Vec::new();
        let mut window_depth = None;
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Path(segments, _)
                    if !segments.contains(&StructuralPathSegment::Referent) =>
                {
                    path.extend_from_slice(segments);
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => {
                    window_depth = Some(path.len())
                }
                _ => return None,
            }
        }
        Some((path, window_depth?))
    }

    /// Recover the declared array on each side of a view-to-array conversion.
    /// Only inline selections can use the backing array's initialization.
    pub fn captured_array_window<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<CapturedArrayWindow> {
        let window = self.window_presentation(types, root, position_exists)?;
        let WindowCarrier::FixedArray {
            byte_recast,
            element_offsets,
        } = window.carrier
        else {
            return None;
        };
        Some(CapturedArrayWindow {
            element_offsets,
            byte_recast,
            presentation: window.presentation,
            path: window.path.into_owned(),
            depth: window.depth,
        })
    }

    fn window_presentation<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<WindowPresentation<'_, 'types>> {
        use terminal_psi::{ArrayExtent, StructuralTypeShape};

        self.window?;
        self.captured_at?;
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        let address = self.validated_address(position_exists).ok()?;
        if address.shape != CapturedAddressShape::InteriorWindow {
            return None;
        }
        let depth = address.last_window_depth;
        let path = address.segments();
        if path.contains(&StructuralPathSegment::Referent) {
            return None;
        }
        let (backing, presented) = path.split_at(depth);
        let (
            StructuralPathSegment::RepresentationView {
                structural_type,
                stored_scalar,
            },
            selection,
        ) = presented.split_first()?
        else {
            return None;
        };
        let source = crate::runtime_structural_path_tip(types.clone(), root, backing)?;
        let mut windows = address
            .steps
            .iter()
            .filter(|step| !matches!(step, AddressStep::Path(..)));
        let last_window = windows.next_back();
        let byte_recast = matches!(last_window, Some(AddressStep::Window { referent: Some(referent), .. }) if referent == structural_type);
        let typed_window = if byte_recast {
            types
                .representation_view(*structural_type, *stored_scalar)
                .is_some()
                && matches!(source.shape, StructuralTypeShape::FixedArray { .. })
                && crate::representation_byte_extent(types.clone(), source.id).is_some()
        } else {
            stored_scalar.is_none()
                && matches!(crate::structural_shape(types.clone(), *structural_type)?, StructuralTypeShape::FixedArray { element, length: ArrayExtent::Literal(length) }
                if source.shape.fixed_range_element(0, *length) == Some(*element))
        };
        if !crate::projection_stays_in_inline_storage(types.clone(), root, backing)
            || !crate::projection_stays_in_inline_storage(
                types.clone(),
                *structural_type,
                selection,
            )
        {
            return None;
        }
        let carrier = if typed_window {
            let element_offsets = match last_window {
                Some(AddressStep::Window {
                    start,
                    end,
                    referent,
                    repeated: false,
                    ..
                }) if windows.next().is_none()
                    && (referent.is_none()
                        || (byte_recast
                            && crate::fixed_byte_extent(types.clone(), source.id).is_some())) =>
                {
                    Some((*start, *end))
                }
                _ => None,
            };
            WindowCarrier::FixedArray {
                byte_recast,
                element_offsets,
            }
        } else if stored_scalar.is_none()
            && matches!(
                source.shape,
                StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. }
            )
        {
            WindowCarrier::View(&source.shape)
        } else {
            return None;
        };
        Some(WindowPresentation {
            carrier,
            presentation: *structural_type,
            path,
            depth,
        })
    }

    /// Recover the underlying carrier path for a checked view-to-array cast.
    /// Inline fixed arrays and bounded owned byte fields belong to `root`;
    /// borrowed views and element views only resolve when `direct_view_access`
    /// supplies the parameter authority of a direct incoming view parameter.
    pub(crate) fn captured_window_reference_backing<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        root: semantic_vocabulary::StructuralTypeId,
        reference: semantic_vocabulary::StructuralTypeId,
        direct_view_access: Option<terminal_psi::StructuralAccess>,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<(Vec<StructuralPathSegment>, bool)> {
        let window = self.window_presentation(types.clone(), root, position_exists)?;
        let selection = &window.path[window.depth + 1..];
        if !crate::reference_source_projection_compatible(
            types.clone(),
            window.presentation,
            selection,
            reference,
        ) {
            return None;
        }
        let source = match window.carrier {
            WindowCarrier::FixedArray { byte_recast, .. } => {
                return Some((window.into_backing(), byte_recast));
            }
            WindowCarrier::View(source) => source,
        };
        let Some(terminal_psi::StructuralTypeShape::Reference {
            access: reference_access,
            ..
        }) = crate::structural_shape(types.clone(), reference)
        else {
            return None;
        };
        let needs_writable = matches!(
            reference_access,
            terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::WriteOnlyBorrow
        );
        let access_permits_write = |access: Option<terminal_psi::StructuralAccess>| {
            matches!(
                access.or(direct_view_access),
                Some(
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::StructuralAccess::MutableBorrow
                        | terminal_psi::StructuralAccess::WriteOnlyBorrow
                )
            )
        };
        let Some(terminal_psi::StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(_),
        }) = crate::structural_shape(types.clone(), window.presentation)
        else {
            return None;
        };
        let compatible = match *source {
            terminal_psi::StructuralTypeShape::ByteSequence(carrier) => {
                let inline_bounded = matches!(
                    carrier,
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                );
                let carrier_allowed =
                    inline_bounded || (direct_view_access.is_some() && window.depth == 0);
                let access_allowed = !needs_writable
                    || match carrier {
                        terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => true,
                        terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. } => {
                            access_permits_write(access)
                        }
                    };
                let is_byte = matches!(
                    crate::structural_shape(types.clone(), *element),
                    Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
                        semantic_vocabulary::ScalarType::Integer(integer)
                    )) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(8)
                );
                carrier_allowed && access_allowed && is_byte
            }
            terminal_psi::StructuralTypeShape::ElementView {
                element: view_element,
                access: view_access,
            } => {
                let access_allowed = !needs_writable || access_permits_write(view_access);
                direct_view_access.is_some()
                    && window.depth == 0
                    && access_allowed
                    && *element == view_element
            }
            _ => false,
        };
        compatible.then(|| (window.into_backing(), false))
    }

    fn validated_address(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Result<ValidatedAddress<'_>, &'static str> {
        use CapturedAddressShape::{Finite, InteriorWindow, TrailingWindows};
        let steps = self
            .address
            .as_deref()
            .ok_or("captured storage address was forgotten")?;
        let mut shape = Finite;
        let mut last_window_depth = 0;
        let mut first_path: &[StructuralPathSegment] = &[];
        let mut segment_count = 0usize;
        for step in steps {
            match step {
                AddressStep::Path(segments, at) => {
                    if at.is_none()
                        && segments
                            .iter()
                            .any(|segment| segment.runtime_index().is_some())
                    {
                        return Err("captured storage selector has no formation position");
                    }
                    if at.is_some_and(|position| !position_exists(position)) {
                        return Err("captured storage selector formation position is stale");
                    }
                    if shape == TrailingWindows {
                        shape = InteriorWindow;
                    }
                    if first_path.is_empty() {
                        first_path = segments;
                    }
                    segment_count = segment_count
                        .checked_add(segments.len())
                        .ok_or("captured storage address is too long")?;
                }
                AddressStep::Window { at, .. } if !position_exists(*at) => {
                    return Err("captured storage window formation position is stale");
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => {
                    last_window_depth = segment_count;
                    if shape == Finite {
                        shape = TrailingWindows;
                    }
                }
                AddressStep::ErasedElement { .. } => {
                    return Err("captured storage address has an erased element selector");
                }
            }
        }
        Ok(ValidatedAddress {
            steps,
            shape,
            first_path,
            segment_count,
            last_window_depth,
        })
    }

    pub(crate) fn finite_captured_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Result<Option<std::borrow::Cow<'_, [StructuralPathSegment]>>, &'static str> {
        let address = self.validated_address(position_exists)?;
        Ok((address.shape == CapturedAddressShape::Finite).then(|| address.segments()))
    }

    /// Validate the complete retained address without erasing dynamic
    /// capture coordinates. A window is complete but not a single path. An
    /// erased window is one too: it lies in the storage named before it,
    /// whichever part it selects. An erased element selector or a forgotten
    /// address never forms a complete storage family.
    pub fn validate_captured_storage_address(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Result<Option<Vec<StructuralPathSegment>>, &'static str> {
        Ok(self
            .finite_captured_path(position_exists)?
            .map(std::borrow::Cow::into_owned))
    }

    /// Validate a captured path optionally narrowed by trailing windows on that
    /// inline backing. Trailing `Window` / `ErasedWindow` steps return the path
    /// before those windows; any path or erased element after a window returns
    /// `None`. Borrow a single path and join distinct captures only after
    /// validating the complete address.
    pub(crate) fn captured_window_or_storage_address(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<std::borrow::Cow<'_, [StructuralPathSegment]>> {
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        let address = self.validated_address(position_exists).ok()?;
        (address.shape != CapturedAddressShape::InteriorWindow).then(|| address.segments())
    }

    /// A window into an indexed inline field is still backed by that
    /// particular field. Preserve each selector's original capture point
    /// when removing the trailing windows, including callee-erased bounds.
    /// This describes the array holding the view, never its byte coverage.
    pub fn captured_indexed_window_backing(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Self> {
        let steps = self.address.as_ref()?;
        let depth = steps
            .iter()
            .position(|step| !matches!(step, AddressStep::Path(..)))?;
        let (_, first) = self.index_captures().next()?;
        let path = self.captured_window_or_storage_address(position_exists)?;
        if !path.iter().all(|segment| {
            matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
            )
        }) {
            return None;
        }
        Some(Self {
            address: Some(steps[..depth].to_vec()),
            captured_at: Some(first),
            upgraded_mutability: self.upgraded_mutability,
            ..Self::new(&path)
        })
    }

    /// A callee may return a window from some element of an array whose
    /// enclosing row was selected by the caller. Keep only the captured
    /// prefix up to that array. It bounds the loan, but does not identify
    /// the erased element or the array that stores the window's bytes.
    pub fn captured_window_element_enclosure(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Self> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};

        let steps = self.address.as_ref()?;
        let depth = steps
            .iter()
            .position(|step| !matches!(step, AddressStep::Path(..)))?;
        if !matches!(steps[depth], AddressStep::ErasedElement { captured: true }) {
            return None;
        }
        let bound = self.captured_window_element_bound_path(position_exists)?;
        if !bound.iter().all(|step| {
            matches!(
                step,
                Element
                    | Exact(
                        StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                    )
            )
        }) {
            return None;
        }
        let mut prefix = Self::new(&[]);
        prefix.address = Some(steps[..depth].to_vec());
        let (_, first) = prefix.index_captures().next()?;
        let path = prefix.captured_address_path().ok()?;
        Some(Self {
            address: prefix.address,
            captured_at: Some(first),
            upgraded_mutability: self.upgraded_mutability,
            ..Self::new(&path)
        })
    }

    /// Reference completeness must inspect every captured crossing. The
    /// overlap-oriented `indirect` flag intentionally skips a leading
    /// Referent and cannot authenticate that descriptor's entry identity.
    pub(crate) fn has_captured_reference_crossing(&self) -> Result<bool, &'static str> {
        let address = self.validated_address(|_| true)?;
        Ok(address.steps.iter().any(|step| {
            matches!(step, AddressStep::Path(path, _) if path.contains(&StructuralPathSegment::Referent))
        }))
    }

    /// The complete finite captured path, including Referent crossings.
    /// Unlike captured_storage_path, this grants no inline-storage or loan
    /// permission. Windows retain an address account but are not one path.
    pub fn captured_address_path(&self) -> Result<Vec<StructuralPathSegment>, &'static str> {
        self.validate_captured_storage_address(|_| true)?
            .ok_or("captured storage window is not a finite structural path")
    }

    fn validate_captured_element_steps(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<()> {
        if self.indirect
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Path(segments, at) => {
                    if segments
                        .iter()
                        .any(|segment| segment.runtime_index().is_some())
                        && at.is_none()
                    {
                        return None;
                    }
                    if at.is_some_and(|at| !position_exists(at)) {
                        return None;
                    }
                }
                AddressStep::Window { at, .. } => {
                    if !position_exists(*at) {
                        return None;
                    }
                }
                AddressStep::ErasedElement { captured: true }
                | AddressStep::ErasedWindow { .. } => {}
                AddressStep::ErasedElement { captured: false } => return None,
            }
        }
        Some(())
    }

    /// An exported element selector has lost its runtime coordinate, while its
    /// captured origin remains bounded by the enclosing array or view and any
    /// trailing inline field or case selection stays exact.
    pub(crate) fn captured_element_bound_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        self.validate_captured_element_steps(position_exists)?;
        // A window can be followed by an element and its inline fields.
        // The origin walk consumes the window at the index and rejects
        // any trailing window that still needs an array access bound.
        self.origin_path_with(|_, _| None)
    }

    /// A captured slice over an indexed element or nested field stays within
    /// the enclosing array, byte sequence, or view before the trailing window.
    pub(crate) fn captured_window_element_bound_path(
        &self,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        self.validate_captured_element_steps(position_exists)?;
        let mut path = Vec::new();
        let has_trailing_window = self.append_origin_path_with(&mut path, |_, _| None)?;
        has_trailing_window.then_some(path)
    }

    /// The type of the backing array when a window selects an inline
    /// field of an indexed element. A call can erase the index while
    /// retaining the element and field types. This is not an address or
    /// evidence that two calls selected the same element.
    pub fn indexed_inline_window_array<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: semantic_vocabulary::StructuralTypeId,
        position_exists: impl FnMut(Position) -> bool,
    ) -> Option<(
        semantic_vocabulary::StructuralTypeId,
        &'types terminal_psi::ArrayExtent,
    )> {
        use terminal_psi::{ReferenceOriginProjection, StructuralTypeShape};

        // Ordinary windows without an index already have a static backing.
        if !self.address.as_ref()?.iter().any(|step| match step {
            AddressStep::ErasedElement { .. } => true,
            AddressStep::Path(path, _) => path.iter().any(|part| part.runtime_index().is_some()),
            _ => false,
        }) {
            return None;
        }
        let path = self.captured_window_element_bound_path(position_exists)?;
        let mut selected = root;
        let mut fields = Vec::new();
        for step in path {
            match step {
                ReferenceOriginProjection::Exact(
                    segment @ (StructuralPathSegment::Field(_) | StructuralPathSegment::Case(_)),
                ) => fields.push(segment),
                ReferenceOriginProjection::Element
                | ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(_)) => {
                    let collection =
                        crate::runtime_structural_path_tip(types.clone(), selected, &fields)?;
                    let StructuralTypeShape::FixedArray { element, length } = &collection.shape
                    else {
                        return None;
                    };
                    if let ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(
                        index,
                    )) = step
                        && length.literal().is_some_and(|extent| index >= extent)
                    {
                        return None;
                    }
                    selected = *element;
                    fields.clear();
                }
                _ => return None,
            }
        }
        let array = crate::runtime_structural_path_tip(types, selected, &fields)?;
        match &array.shape {
            StructuralTypeShape::FixedArray { element, length } => Some((*element, length)),
            _ => None,
        }
    }

    /// A checked fixed array supplies its declared length. Each subsequent
    /// captured slice supplies its own length within the preceding window.
    pub(crate) fn fixed_byte_view_extent(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        root_type: semantic_vocabulary::StructuralTypeId,
    ) -> Option<u64> {
        if self.indirect || self.native_enclosing_storage {
            return None;
        }
        let mut prefix = Vec::new();
        let mut extent = None;
        for step in self.address.as_ref()? {
            let captured;
            let segments = match step {
                AddressStep::Path(path, _) => path.as_slice(),
                AddressStep::ErasedWindow {
                    interval: Some((start, end)),
                } => {
                    captured = StructuralPathSegment::FixedRange {
                        start: *start,
                        end: *end,
                    };
                    std::slice::from_ref(&captured)
                }
                _ => return None,
            };
            for segment in segments {
                match segment {
                    StructuralPathSegment::FixedRange { start, end } => {
                        let size = extent
                            .or_else(|| fixed_byte_array_length(types, root_type, &prefix))?;
                        if *end > size {
                            return None;
                        }
                        extent = Some(end.checked_sub(*start)?);
                    }
                    StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                        if extent.is_none() =>
                    {
                        prefix.push(segment.clone())
                    }
                    _ => return None,
                }
            }
        }
        extent.or_else(|| fixed_byte_array_length(types, root_type, &prefix))
    }

    /// A callee returned one element of this finite input region. Keep the
    /// suffix selecting storage inside that element, and enforce each nested
    /// slice's original bounds before translating its offset.
    pub(crate) fn returned_element_addresses(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        source: PlaceId,
        root_type: semantic_vocabulary::StructuralTypeId,
    ) -> Option<SegmentPool<StructuralPathSegment>> {
        let mut prefix = Vec::new();
        let mut suffix = None;
        let mut interval: Option<std::ops::Range<u64>> = None;
        for step in self.address.as_ref()? {
            let window;
            let segments = match step {
                AddressStep::ErasedElement { captured: true } if suffix.is_none() => {
                    suffix = Some(Vec::new());
                    continue;
                }
                AddressStep::ErasedWindow {
                    interval: Some((start, end)),
                } => {
                    window = StructuralPathSegment::FixedRange {
                        start: *start,
                        end: *end,
                    };
                    std::slice::from_ref(&window)
                }
                AddressStep::Path(segments, _) => segments.as_slice(),
                _ => return None,
            };
            for segment in segments {
                match segment {
                    StructuralPathSegment::FixedRange { start, end }
                        if suffix.is_none() && start <= end =>
                    {
                        interval = Some(match interval {
                            Some(enclosing) if *end <= enclosing.end - enclosing.start => {
                                enclosing.start + *start..enclosing.start + *end
                            }
                            None => *start..*end,
                            _ => return None,
                        });
                    }
                    StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RepresentationView { .. } => {
                        if let Some(suffix) = &mut suffix {
                            suffix.push(segment.clone());
                        } else if interval.is_none() {
                            prefix.push(segment.clone());
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
        let suffix = suffix?;
        let paths = crate::descriptor_lifetimes::locations::fixed_element_paths(
            types, source, root_type, &prefix, &suffix, interval,
        )?;
        // A bounded descriptor can describe the extent of another object's
        // storage. Only an inline member belongs to this captured source.
        let mut collected = SegmentPool::default();
        for path in paths {
            if !crate::projection_stays_in_inline_storage(types.iter(), root_type, &path) {
                return None;
            }
            collected.push(&path)?;
        }
        Some(collected)
    }

    /// Each runtime index keeps the instruction that captured it, including
    /// indices inherited from a parent projection.
    pub fn index_captures(&self) -> impl Iterator<Item = (ValueId, Position)> + '_ {
        self.address
            .iter()
            .flatten()
            .filter_map(|step| match step {
                AddressStep::Path(path, Some(at)) => Some((path, *at)),
                _ => None,
            })
            .flat_map(|(path, at)| {
                path.iter()
                    .filter_map(move |step| step.runtime_index().map(|(value, _)| (value, at)))
            })
    }

    /// Compare complete addresses while keeping each runtime selector's
    /// capture position. A loop can execute a position more than once. Callers
    /// comparing physical addresses must account for the lifetime of those indices.
    pub fn captured_address_is_prefix_of(&self, other: &Self) -> bool {
        let (Some(parent), Some(child)) = (&self.address, &other.address) else {
            return false;
        };
        let complete = |steps: &[AddressStep]| {
            steps.iter().all(|step| match step {
                AddressStep::Path(path, at) => path.iter().all(|segment| match segment {
                    StructuralPathSegment::RuntimeIndex { .. } => at.is_some(),
                    StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent => true,
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::FixedRange { .. } => false,
                }),
                AddressStep::Window { .. }
                | AddressStep::ErasedElement { .. }
                | AddressStep::ErasedWindow { .. } => false,
            })
        };
        if !complete(parent) || !complete(child) {
            return false;
        }
        // Step boundaries can differ after composition. Compare the retained
        // segments directly; both lists were checked as complete paths above.
        fn segments(
            steps: &[AddressStep],
        ) -> impl Iterator<Item = (&StructuralPathSegment, Option<Position>)> {
            steps
                .iter()
                .filter_map(|step| match step {
                    AddressStep::Path(path, at) => Some((path.as_slice(), *at)),
                    _ => None,
                })
                .flat_map(|(path, at)| path.iter().map(move |segment| (segment, at)))
        }
        let mut child = segments(child);
        segments(parent).all(|(segment, at)| {
            child.next().is_some_and(|(selected, captured)| {
                segment == selected && (segment.runtime_index().is_none() || at == captured)
            })
        })
    }

    pub fn window(start: ValueId, end: ValueId, position: Position) -> Self {
        Self::new(&[]).with_window(start, end, position)
    }

    /// The input field still bounds every byte in a checked slice. Selecting
    /// another field or element after slicing no longer denotes that field.
    pub(crate) fn captured_window_input_path(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        self.input_before_windows(
            |step| matches!(step, AddressStep::Window { at, .. } if position_exists(*at)),
        )
    }

    /// An exported window has lost its bounds in the caller, but every byte
    /// still belongs to the enclosing input. Use this only to check permissions
    /// on that entire backing after its inline storage type is established.
    pub(crate) fn enclosing_window_input_path(
        &self,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        self.input_before_windows(|step| match step {
            AddressStep::Window { at, .. } => position_exists(*at),
            AddressStep::ErasedWindow { .. } => true,
            _ => false,
        })
    }

    /// Recover the inline backing path before any window when the remaining
    /// steps only narrow through captured windows and fixed-array window
    /// presentations (`[T; N]`) whose elements have plain owned shapes.
    pub fn window_presentation_input_path<'a>(
        &self,
        types: impl crate::StructuralDeclarations<'a>,
        mut position_exists: impl FnMut(Position) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        let mut presentation_index_allowed = false;
        self.input_before_windows(|step| match step {
            AddressStep::Window { at, .. } => {
                presentation_index_allowed = false;
                position_exists(*at)
            }
            AddressStep::ErasedWindow { .. } => {
                presentation_index_allowed = false;
                true
            }
            AddressStep::ErasedElement { captured: true } if presentation_index_allowed => true,
            AddressStep::Path(segments, captured) if captured.is_none_or(&mut position_exists) => {
                segments.iter().all(|segment| match segment {
                    StructuralPathSegment::RepresentationView {
                        structural_type,
                        stored_scalar: None,
                    } => {
                        let allowed = matches!(
                            crate::structural_shape(types.clone(), *structural_type),
                            Some(terminal_psi::StructuralTypeShape::FixedArray {
                                element,
                                length: terminal_psi::ArrayExtent::Literal(_),
                            }) if crate::descriptor_results::plain_owned_shape(
                                types.clone(),
                                *element,
                            )
                        );
                        presentation_index_allowed = allowed;
                        allowed
                    }
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
                        if presentation_index_allowed =>
                    {
                        true
                    }
                    _ => false,
                })
            }
            _ => false,
        })
    }

    fn input_before_windows(
        &self,
        accepts: impl FnMut(&AddressStep) -> bool,
    ) -> Option<&[StructuralPathSegment]> {
        if self.indirect || self.is_native_enclosing_storage() {
            return None;
        }
        let address = self.address.as_deref()?;
        let start = address.iter().position(|step| {
            matches!(
                step,
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. }
            )
        })?;
        let (first, windows) = address.split_at(start);
        if !windows.iter().all(accepts) {
            return None;
        }
        match first {
            [] => Some(&[]),
            [AddressStep::Path(path, None)]
                if path.iter().all(|step| {
                    matches!(
                        step,
                        StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                    )
                }) =>
            {
                Some(path)
            }
            _ => None,
        }
    }

    pub(crate) fn is_captured_whole_descriptor_window(&self) -> bool {
        self.original_descriptor_path() == Some(&[])
            && self.captured_window_input_path(|_| true) == Some(&[])
    }

    /// Two captured subslice projections from the same deterministic base
    /// sequence that diverge at non-repeated windows and stay inline afterward.
    pub fn competing_windows(
        &self,
        other: &Self,
    ) -> Option<((ValueId, ValueId), (ValueId, ValueId))> {
        if self.indirect
            || other.indirect
            || self.is_native_enclosing_storage()
            || other.is_native_enclosing_storage()
            || self.within_region_enclosing_storage
            || other.within_region_enclosing_storage
            || self.resident_extent_view
            || other.resident_extent_view
        {
            return None;
        }
        let a = self.address.as_deref()?;
        let b = other.address.as_deref()?;
        let i = a.iter().zip(b).position(|(left, right)| left != right)?;
        let prefix_is_deterministic = |step: &AddressStep| match step {
            AddressStep::Path(segments, _) => segments.iter().all(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            }),
            AddressStep::Window { repeated, .. } => !*repeated,
            AddressStep::ErasedElement { .. } | AddressStep::ErasedWindow { .. } => false,
        };
        if !a[..i].iter().all(prefix_is_deterministic) {
            return None;
        }
        let (
            AddressStep::Window {
                start: left_start,
                end: left_end,
                repeated: false,
                ..
            },
            AddressStep::Window {
                start: right_start,
                end: right_end,
                repeated: false,
                ..
            },
        ) = (&a[i], &b[i])
        else {
            return None;
        };
        let stays_inline = |step: &AddressStep| match step {
            AddressStep::Path(segments, _) => !segments
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent)),
            AddressStep::Window { .. }
            | AddressStep::ErasedElement { .. }
            | AddressStep::ErasedWindow { .. } => true,
        };
        if !a[i + 1..].iter().all(stays_inline) || !b[i + 1..].iter().all(stays_inline) {
            return None;
        }
        Some(((*left_start, *left_end), (*right_start, *right_end)))
    }

    pub fn with_window(self, start: ValueId, end: ValueId, position: Position) -> Self {
        self.with_presented_window(start, end, position, None)
    }
    pub(crate) fn with_presented_window(
        mut self,
        start: ValueId,
        end: ValueId,
        position: Position,
        referent: Option<semantic_vocabulary::StructuralTypeId>,
    ) -> Self {
        self.close_descriptor();
        if let Some(steps) = &mut self.address {
            steps.push(AddressStep::Window {
                start,
                end,
                at: position,
                referent,
                repeated: false,
            });
        }
        self.exact = false;
        self.window = Some((start, end));
        self.captured_at = Some(position);
        self
    }

    pub fn without_runtime_coordinates(self) -> Self {
        self.without_runtime_coordinates_checked(|_| None, |_| false, None)
    }

    #[cfg(test)]
    pub(crate) fn without_runtime_coordinates_with(
        self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
    ) -> Self {
        self.without_runtime_coordinates_checked(known_index, producer_position, None)
    }

    pub(crate) fn without_runtime_coordinates_in_type(
        self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
        bounds: Option<(
            &[terminal_psi::StructuralTypeDeclaration],
            semantic_vocabulary::StructuralTypeId,
        )>,
    ) -> Self {
        self.without_runtime_coordinates_checked(known_index, producer_position, bounds)
    }

    fn without_runtime_coordinates_checked(
        mut self,
        known_index: impl Fn(ValueId) -> Option<u64>,
        producer_position: impl Fn(Position) -> bool,
        bounds: Option<(
            &[terminal_psi::StructuralTypeDeclaration],
            semantic_vocabulary::StructuralTypeId,
        )>,
    ) -> Self {
        use terminal_psi::ReferenceOriginProjection;
        let has_window = self.window.is_some()
            || self
                .path
                .iter()
                .any(|step| matches!(step, StructuralPathSegment::FixedRange { .. }));
        if has_window
            && let Some(path) = self.fixed_storage_path_with(|at, index| {
                producer_position(at).then(|| known_index(index)).flatten()
            })
            && fixed_path_within_extents(bounds, &path)
        {
            // A sequence of slices followed by selection names one offset in
            // the original backing. Each window and element still owes its
            // own bounds check. The descriptor that supplied it stays intact.
            let fixed = Self::new(&path);
            self.address = fixed.address;
            self.path = fixed.path;
            self.exact = fixed.exact;
            self.window = None;
            self.captured_at = None;
            return self;
        }
        let mut resolved_index = false;
        let mut prefix = Vec::new();
        let mut in_window = false;
        if let Some(steps) = self.address.take() {
            let mut erased = Vec::with_capacity(steps.len());
            for step in steps {
                match step {
                    AddressStep::Window {
                        start,
                        end,
                        at,
                        repeated,
                        ..
                    } => {
                        in_window = true;
                        let interval = (!repeated && producer_position(at))
                            .then(|| known_index(start).zip(known_index(end)))
                            .flatten();
                        erased.push(AddressStep::ErasedWindow { interval });
                    }
                    AddressStep::Path(path, at) => {
                        let mut run = Vec::new();
                        for segment in path {
                            if let Some((value, _)) = segment.runtime_index() {
                                if !in_window
                                    && at.is_some_and(&producer_position)
                                    && let Some(index) = known_index(value)
                                    && index_within_fixed_extent(bounds, &prefix, index)
                                {
                                    resolved_index = true;
                                    let fixed = StructuralPathSegment::FixedIndex(index);
                                    prefix.push(ReferenceOriginProjection::Exact(fixed.clone()));
                                    run.push(fixed);
                                    continue;
                                }
                                in_window = false;
                                prefix.push(ReferenceOriginProjection::Element);
                                if !run.is_empty() {
                                    erased.push(AddressStep::Path(std::mem::take(&mut run), None));
                                }
                                erased.push(AddressStep::ErasedElement {
                                    captured: at.is_some_and(&producer_position),
                                });
                            } else {
                                if matches!(segment, StructuralPathSegment::FixedRange { .. }) {
                                    in_window = true;
                                } else {
                                    prefix.push(ReferenceOriginProjection::Exact(segment.clone()));
                                }
                                run.push(segment);
                            }
                        }
                        if !run.is_empty() {
                            erased.push(AddressStep::Path(run, None));
                        }
                    }
                    step @ AddressStep::ErasedWindow { .. } => {
                        in_window = true;
                        erased.push(step);
                    }
                    step @ AddressStep::ErasedElement { .. } => {
                        in_window = false;
                        prefix.push(ReferenceOriginProjection::Element);
                        erased.push(step);
                    }
                }
            }
            self.address = Some(erased);
        }
        if resolved_index && let Ok(path) = self.captured_address_path() {
            // All selectors in this address survived as fixed ordinals. Publish
            // the resulting child path using the ordinary static-path rules.
            let fixed = Self::new(&path);
            self.path = fixed.path;
            self.exact = fixed.exact;
        } else if let Some(position) = self
            .path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        {
            self.path.truncate(position);
            self.exact = false;
        }
        self.window = None;
        self.captured_at = None;
        self
    }

    pub fn enclosing_storage(&self) -> Option<Self> {
        if self.indirect {
            return None;
        }
        let mut length = self
            .path
            .iter()
            .take_while(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Field(_)
                        | StructuralPathSegment::Case(_)
                        | StructuralPathSegment::FixedIndex(_)
                )
            })
            .count();
        while length > 0 && matches!(self.path[length - 1], StructuralPathSegment::Case(_)) {
            length -= 1;
        }
        Some(Self::new(&self.path[..length]))
    }

    pub(crate) fn without_captured_address(mut self) -> Self {
        self.address = None;
        self
    }

    fn close_descriptor(&mut self) {
        if self.original_descriptor_path().is_none() {
            self.descriptor = DescriptorPrefix::Unknown;
        } else if let DescriptorPrefix::Open(path) = &mut self.descriptor {
            self.descriptor = DescriptorPrefix::Closed(std::mem::take(path));
        }
    }

    /// A shared WholeRepresentation formation keeps the lifetime of its
    /// source. Its element change is independent of address precision.
    pub(crate) fn convert_view(&mut self, source: StructuralTypeId, target: StructuralTypeId) {
        self.forget_address();
        if let DescriptorPrefix::Closed(path) = &mut self.descriptor {
            self.descriptor = DescriptorPrefix::Converted {
                path: std::mem::take(path),
                source,
                target,
            };
        }
    }

    pub fn converted_view_elements(&self) -> Option<(StructuralTypeId, StructuralTypeId)> {
        let DescriptorPrefix::Converted { source, target, .. } = &self.descriptor else {
            return None;
        };
        if self.upgraded_mutability
            || self.native_enclosing_storage
            || self.within_region_enclosing_storage
            || self.resident_extent_view
        {
            return None;
        }
        self.original_descriptor_path()?;
        Some((*source, *target))
    }

    pub fn forget_address(&mut self) {
        self.close_descriptor();
        self.exact = false;
        self.address = None;
    }

    /// Keep the input field that supplied a view after its address is
    /// forgotten. Selecting another field after slicing loses that
    /// identity, even though `path` still describes overlapping storage.
    pub(crate) fn original_descriptor_path(&self) -> Option<&[StructuralPathSegment]> {
        match &self.descriptor {
            DescriptorPrefix::Open(path) if self.exact && *path == self.path && !self.indirect => {
                Some(path)
            }
            DescriptorPrefix::Closed(path) | DescriptorPrefix::Converted { path, .. }
                if !self.exact && *path == self.path && !self.indirect =>
            {
                Some(path)
            }
            _ => None,
        }
    }

    /// The coordinate-free origin of a projection whose runtime
    /// coordinates were stripped: each erased element selector becomes
    /// `Element`, and the storage named after it stays exact. `None` for
    /// a projection with no erased coordinate, an unaddressed (forgotten)
    /// region, or a stripped window not narrowed back to one element,
    /// whose start is unknown.
    #[cfg(test)]
    pub fn stripped_origin_path(&self) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        let mut path = Vec::new();
        self.append_stripped_origin_path(&mut path).then_some(path)
    }

    /// Append into the caller's path. A failed capture must leave the original
    /// prefix intact for the enclosing-region fallback.
    pub(crate) fn append_stripped_origin_path(
        &self,
        path: &mut Vec<terminal_psi::ReferenceOriginProjection>,
    ) -> bool {
        if !self.address.iter().flatten().any(|step| {
            matches!(
                step,
                AddressStep::ErasedElement { .. } | AddressStep::ErasedWindow { .. }
            )
        }) {
            return false;
        }
        let prefix_len = path.len();
        match self.append_origin_path_with(path, |_, _| None) {
            Some(false) => true,
            Some(true) | None => {
                path.truncate(prefix_len);
                false
            }
        }
    }

    /// Coordinate-free origin path for an erased-element projection that
    /// crosses a reference stored inside a collection element.
    pub fn stripped_reference_origin_path(
        &self,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};
        let steps = self.address.as_ref()?;
        if !steps
            .iter()
            .any(|step| matches!(step, AddressStep::ErasedElement { .. }))
        {
            return None;
        }
        let mut result = Vec::new();
        for step in steps {
            match step {
                AddressStep::ErasedElement { .. } => result.push(Element),
                AddressStep::Path(path, _) => {
                    for segment in path {
                        match segment {
                            StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::FixedIndex(_)
                            | StructuralPathSegment::Referent
                            | StructuralPathSegment::RepresentationView { .. } => {
                                result.push(Exact(segment.clone()))
                            }
                            StructuralPathSegment::RuntimeIndex { .. } => result.push(Element),
                            _ => return None,
                        }
                    }
                }
                AddressStep::Window { .. } | AddressStep::ErasedWindow { .. } => return None,
            }
        }
        Some(result)
    }

    /// Resolve every coordinate of one captured address. A window must select
    /// an element, and both its start and its selector must have fixed values
    /// at their capture points. Bounds are judged on the original descriptor.
    pub fn fixed_storage_path_with(
        &self,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<Vec<StructuralPathSegment>> {
        self.origin_path_with(known_unsigned)?
            .into_iter()
            .map(|segment| match segment {
                terminal_psi::ReferenceOriginProjection::Exact(step) => Some(step),
                terminal_psi::ReferenceOriginProjection::Element => None,
            })
            .collect()
    }

    fn origin_path_with(
        &self,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<Vec<terminal_psi::ReferenceOriginProjection>> {
        let mut result = Vec::new();
        let has_trailing_window = self.append_origin_path_with(&mut result, known_unsigned)?;
        (!has_trailing_window).then_some(result)
    }

    /// Returns whether the path ends in an unconsumed window. A failed walk
    /// can leave partial steps in the destination.
    fn append_origin_path_with(
        &self,
        result: &mut Vec<terminal_psi::ReferenceOriginProjection>,
        known_unsigned: impl Fn(Position, ValueId) -> Option<u64>,
    ) -> Option<bool> {
        use terminal_psi::ReferenceOriginProjection::{Element, Exact};
        if self.indirect {
            return None;
        }
        let mut window: Option<(Option<u64>, Option<u64>)> = None;
        let append_window = |window: &mut Option<(Option<u64>, Option<u64>)>,
                             start: Option<u64>,
                             end: Option<u64>|
         -> Option<()> {
            let length = match (start, end) {
                (Some(start), Some(end)) => Some(end.checked_sub(start)?),
                _ => None,
            };
            let (enclosing_start, enclosing_length) = window.unwrap_or((Some(0), None));
            if let Some(enclosing_length) = enclosing_length {
                if let Some(end) = end
                    && end > enclosing_length
                {
                    return None;
                }
                if let Some(start) = start
                    && start > enclosing_length
                {
                    return None;
                }
            }
            let next_start = match (enclosing_start, start) {
                (Some(left), Some(right)) => Some(left.checked_add(right)?),
                _ => None,
            };
            let next_length = match (length, enclosing_length, start) {
                (Some(length), _, _) => Some(length),
                (None, Some(enclosing_length), Some(start)) => {
                    Some(enclosing_length.checked_sub(start)?)
                }
                _ => None,
            };
            *window = Some((next_start, next_length));
            Some(())
        };
        for step in self.address.as_ref()? {
            match step {
                AddressStep::Window {
                    start,
                    end,
                    at,
                    repeated,
                    ..
                } => {
                    let start = (!repeated).then(|| known_unsigned(*at, *start)).flatten();
                    let end = (!repeated).then(|| known_unsigned(*at, *end)).flatten();
                    append_window(&mut window, start, end)?
                }
                AddressStep::ErasedWindow { .. } => append_window(&mut window, None, None)?,
                AddressStep::ErasedElement { .. } => {
                    window = None;
                    result.push(Element);
                }
                AddressStep::Path(path, at) => {
                    for segment in path {
                        match segment {
                            StructuralPathSegment::FixedRange { start, end } => {
                                append_window(&mut window, Some(*start), Some(*end))?
                            }
                            StructuralPathSegment::FixedIndex(_)
                            | StructuralPathSegment::RuntimeIndex { .. } => {
                                let index = match segment {
                                    StructuralPathSegment::FixedIndex(index) => Some(*index),
                                    StructuralPathSegment::RuntimeIndex { index, .. } => {
                                        known_unsigned((*at)?, *index)
                                    }
                                    _ => unreachable!(),
                                };
                                let (start, length) = window.take().unwrap_or((Some(0), None));
                                if let (Some(index), Some(length)) = (index, length)
                                    && index >= length
                                {
                                    return None;
                                }
                                result.push(match (start, index) {
                                    (Some(start), Some(index)) => {
                                        Exact(StructuralPathSegment::FixedIndex(
                                            start.checked_add(index)?,
                                        ))
                                    }
                                    _ => Element,
                                });
                            }
                            StructuralPathSegment::Field(_)
                            | StructuralPathSegment::Case(_)
                            | StructuralPathSegment::RepresentationView { .. }
                                if window.is_none() =>
                            {
                                result.push(Exact(segment.clone()))
                            }
                            _ => return None,
                        }
                    }
                }
            }
        }
        Some(window.is_some())
    }

    pub fn then(&self, suffix: &Self) -> Self {
        if self.native_enclosing_storage {
            return self.clone();
        }
        if suffix.upgraded_mutability && suffix == &Self::upgraded() {
            // An access upgrade preserves the captured descriptor and window.
            return Self {
                upgraded_mutability: true,
                ..self.clone()
            };
        }

        // Once a selection is inexact, later steps still affect the address
        // but cannot extend the storage path or replace its window.
        let (path, window_owner) = if self.exact {
            (
                [self.path.as_slice(), suffix.path.as_slice()].concat(),
                suffix,
            )
        } else {
            (self.path.clone(), self)
        };
        let descriptor = self.composed_descriptor(suffix, &path);
        let address = self.composed_address(suffix);
        let repeated_window = address.as_ref().is_some_and(|steps| {
            steps
                .iter()
                .any(|step| matches!(step, AddressStep::Window { repeated: true, .. }))
        });
        Self {
            address,
            descriptor,
            upgraded_mutability: self.upgraded_mutability || suffix.upgraded_mutability,
            native_enclosing_storage: suffix.native_enclosing_storage,
            within_region_enclosing_storage: self.within_region_enclosing_storage
                || suffix.within_region_enclosing_storage,
            resident_extent_view: self.resident_extent_view || suffix.resident_extent_view,
            path,
            exact: self.exact && suffix.exact,
            indirect: self.indirect || suffix.indirect,
            window: window_owner.window,
            // A later pass can give the same instruction different bounds.
            captured_at: if repeated_window {
                None
            } else {
                window_owner.captured_at
            },
        }
    }

    fn composed_descriptor(
        &self,
        suffix: &Self,
        path: &[StructuralPathSegment],
    ) -> DescriptorPrefix {
        // Both original paths must still agree with their storage bounds.
        // Keep a separate snapshot so later edits cannot retarget the descriptor.
        if self.original_descriptor_path().is_none() || suffix.original_descriptor_path().is_none()
        {
            return DescriptorPrefix::Unknown;
        }
        if self.exact && suffix.exact {
            return DescriptorPrefix::Open(path.to_vec());
        }
        if !self.exact && !suffix.path.is_empty() {
            return DescriptorPrefix::Unknown;
        }
        let conversion = match (
            self.converted_view_elements(),
            suffix.converted_view_elements(),
        ) {
            (Some((source, middle)), Some((next, target))) if middle == next => {
                Some((source, target))
            }
            (None, Some(pair)) => Some(pair),
            (Some(pair), None)
                if suffix.address.as_deref().is_some_and(|steps| {
                    steps.iter().all(|step| {
                        matches!(
                            step,
                            AddressStep::Window { referent: None, .. }
                                | AddressStep::ErasedWindow { .. }
                        )
                    })
                }) =>
            {
                Some(pair)
            }
            _ => None,
        };
        match conversion {
            Some((source, target)) => DescriptorPrefix::Converted {
                path: path.to_vec(),
                source,
                target,
            },
            None => DescriptorPrefix::Closed(path.to_vec()),
        }
    }

    fn composed_address(&self, suffix: &Self) -> Option<Vec<AddressStep>> {
        let prefix = self.address.as_deref()?;
        let suffix = suffix.address.as_deref()?;
        let work = prefix.iter().chain(suffix).try_fold(0usize, |used, step| {
            used.checked_add(match step {
                AddressStep::Path(path, _) => path.len(),
                AddressStep::Window { .. }
                | AddressStep::ErasedElement { .. }
                | AddressStep::ErasedWindow { .. } => 1,
            })
        })?;
        if work > 4096 {
            return None;
        }
        // Two uncaptured paths always coalesce. Allocate the joined path
        // once instead of cloning the prefix and growing it for the suffix.
        if let ([AddressStep::Path(left, None)], [AddressStep::Path(right, None)]) =
            (prefix, suffix)
        {
            return Some(vec![AddressStep::Path(
                [left.as_slice(), right.as_slice()].concat(),
                None,
            )]);
        }
        let mut steps = Vec::with_capacity(prefix.len() + suffix.len());
        steps.extend_from_slice(prefix);
        for step in suffix {
            if let AddressStep::Window { start, end, at, .. } = step {
                if let Some(AddressStep::Window {
                    start: previous_start,
                    end: previous_end,
                    at: previous_at,
                    repeated,
                    ..
                }) = steps.last_mut()
                    && (*previous_start, *previous_end, *previous_at) == (*start, *end, *at)
                {
                    *repeated = true;
                    continue;
                }
                if let Some(prior_index) = steps.iter().position(|prior| {
                    matches!(prior, AddressStep::Window { at: previous, .. } if previous == at)
                }) {
                    if matches!(
                        steps[prior_index],
                        AddressStep::Window {
                            start: previous_start,
                            end: previous_end,
                            ..
                        } if (previous_start, previous_end) == (*start, *end)
                    ) && steps[prior_index..].iter().all(|prior| {
                        matches!(
                            prior,
                            AddressStep::Window { .. }
                                | AddressStep::ErasedWindow { .. }
                        )
                    }) {
                        // Mutual recursion across multiple slice sites visits windows
                        // in alternating order. Keep each site once and mark the whole
                        // cyclic window run repeated so bounds stay unknown.
                        for prior in &mut steps[prior_index..] {
                            if let AddressStep::Window { repeated, .. } = prior {
                                *repeated = true;
                            }
                        }
                        continue;
                    }
                    return None;
                }
            }
            if let AddressStep::Path(path, Some(at)) = step
                && steps.iter().any(|prior| {
                    let AddressStep::Path(previous, Some(before)) = prior else {
                        return false;
                    };
                    at == before
                        && path
                            .iter()
                            .filter_map(StructuralPathSegment::runtime_index)
                            .any(|selector| {
                                previous
                                    .iter()
                                    .any(|segment| segment.runtime_index() == Some(selector))
                            })
                })
            {
                return None;
            }
            if let AddressStep::Path(path, at) = step
                && let Some(AddressStep::Path(previous, captured)) = steps.last_mut()
                && (captured == at
                    || captured.is_none()
                        && !previous
                            .iter()
                            .any(|segment| segment.runtime_index().is_some())
                    || at.is_none()
                        && !path.iter().any(|segment| segment.runtime_index().is_some()))
            {
                previous.extend_from_slice(path);
                *captured = (*captured).or(*at);
            } else {
                steps.push(step.clone());
            }
        }
        Some(steps)
    }
}

#[test]
fn declared_regions_retain_the_full_descriptor_without_a_captured_address() {
    use semantic_vocabulary::{ObligationId, StructuralCaseId, StructuralTypeId};
    use terminal_psi::StructuralPathSegment::{
        AllElements, Case, Field, FixedIndex, FixedRange, Referent, RepresentationView,
        RuntimeIndex,
    };

    let direct = [
        Field(terminal_psi::TerminalIdentityIndex(1)),
        Case(StructuralCaseId::new(1).unwrap()),
        FixedIndex(3),
        RepresentationView {
            structural_type: StructuralTypeId::new(1).unwrap(),
            stored_scalar: None,
        },
    ];
    let selectors = [
        (FixedRange { start: 1, end: 4 }, true),
        (
            RuntimeIndex {
                index: ValueId::new(1).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
            },
            true,
        ),
        (AllElements, false),
        (Referent, false),
    ];
    for length in 0..=direct.len() {
        let prefix = &direct[..length];
        check(prefix, length, false, true);
        for (selector, retained) in &selectors {
            let mut path = prefix.to_vec();
            path.push(selector.clone());
            let bound = length + usize::from(*retained);
            let indirect = length > 0 && *selector == Referent;
            check(&path, bound, indirect, false);
            path.push(FixedIndex(5));
            check(&path, bound, indirect, false);
            path.push(Referent);
            check(&path, bound, true, false);
        }
    }

    fn check(path: &[StructuralPathSegment], bound: usize, indirect: bool, exact: bool) {
        let selected = Projection::new(path);
        assert_eq!(selected.path, path[..bound]);
        assert_eq!(selected.indirect, indirect);
        assert_eq!(selected.exact, exact);
        assert_eq!(selected.original_descriptor_path(), exact.then_some(path));
        let mut declared = Projection::declared_reference_region(path);
        assert_eq!(declared.path, path[..bound]);
        assert_eq!(declared.indirect, indirect);
        assert!(!declared.exact);
        assert!(declared.captured_storage_path().is_none());
        assert_eq!(
            declared.original_descriptor_path(),
            (bound == path.len() && !indirect).then_some(path)
        );
        declared.path.clear();
        assert_eq!(declared.declared_reference_path(), Some(path));
    }
}

#[test]
fn upgrading_a_view_preserves_its_captured_window_and_its_original_descriptor() {
    let position = (semantic_vocabulary::BlockId::new(1).unwrap(), 2);
    let start = ValueId::new(1).unwrap();
    let end = ValueId::new(2).unwrap();
    let field = terminal_psi::TerminalIdentityIndex(1);
    let window =
        Projection::new(&[StructuralPathSegment::Field(field)]).with_window(start, end, position);
    let mut expected = window.clone();
    expected.upgraded_mutability = true;
    assert_eq!(window.then(&Projection::upgraded()), expected);
}

#[test]
fn projection_composition_preserves_only_the_original_descriptor() {
    let first = StructuralPathSegment::FixedIndex(3);
    let second = StructuralPathSegment::FixedIndex(7);
    let prefix = Projection::new(std::slice::from_ref(&first));
    let suffix = Projection::new(std::slice::from_ref(&second));
    let exact = prefix.then(&suffix);
    assert_eq!(exact, Projection::new(&[first, second]));

    let mut closed = suffix.clone();
    closed.forget_address();
    let combined = prefix.then(&closed);
    assert_eq!(
        combined.original_descriptor_path(),
        Some(exact.path.as_slice())
    );
    assert_eq!(
        combined.declared_reference_path(),
        Some(exact.path.as_slice())
    );
    assert!(combined.address.is_none());
    assert_eq!(combined.then(&Projection::new(&[])), combined);
    let nested = combined.then(&suffix);
    assert_eq!(nested.path, combined.path);
    assert!(nested.original_descriptor_path().is_none());

    let mut changed = exact.clone();
    changed.path.pop();
    assert!(changed.then(&suffix).original_descriptor_path().is_none());
    changed.forget_address();
    assert!(changed.declared_reference_path().is_none());
    let mut indirect = suffix.clone();
    indirect.indirect = true;
    assert!(prefix.then(&indirect).original_descriptor_path().is_none());
    let native = prefix.into_native_enclosing_storage();
    assert_eq!(native.then(&suffix), native);
}

#[test]
fn composed_windows_keep_the_first_bound_and_drop_repeated_captures() {
    let block = semantic_vocabulary::BlockId::new(1).unwrap();
    let start = ValueId::new(1).unwrap();
    let end = ValueId::new(2).unwrap();
    let first = Projection::window(start, end, (block, 1));
    let second = Projection::window(start, end, (block, 2));
    let combined = first.then(&second);
    assert_eq!(combined.captured_at, first.captured_at);
    assert_eq!(combined.original_descriptor_path(), Some([].as_slice()));
    let repeated = combined.then(&first);
    assert_eq!(repeated.captured_at, None);
    assert!(matches!(
        repeated.address.as_deref(),
        Some([
            AddressStep::Window { repeated: true, .. },
            AddressStep::Window { repeated: true, .. }
        ])
    ));
    assert!(
        first
            .then(&Projection::window(end, start, (block, 1)))
            .address
            .is_none()
    );
}

#[test]
fn joined_address_paths_respect_the_capture_work_limit() {
    let prefix = Projection::new(&vec![StructuralPathSegment::FixedIndex(1); 4095]);
    let suffix = Projection::new(&[StructuralPathSegment::FixedIndex(2)]);
    let full = prefix.then(&suffix);
    assert!(
        matches!(full.address.as_deref(), Some([AddressStep::Path(path, None)]) if path.len() == 4096)
    );
    let overflow = full.then(&suffix);
    assert!(overflow.address.is_none());
    assert_eq!(overflow.path.len(), 4097);
}

#[cfg(test)]
#[test]
fn exact_storage_projection_keeps_the_view_between_its_prefix_and_suffix() {
    let prefix = StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(31));
    let view = StructuralPathSegment::RepresentationView {
        structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
        stored_scalar: None,
    };
    let suffix = StructuralPathSegment::FixedIndex(3);
    let projection = Projection::new(std::slice::from_ref(&prefix))
        .then(&Projection::new(std::slice::from_ref(&view)))
        .then(&Projection::new(std::slice::from_ref(&suffix)));
    assert!(projection.exact);
    assert!(!projection.indirect);
    assert_eq!(projection.path, [prefix, view, suffix]);
}

#[derive(Clone)]
pub struct Region {
    pub root: Option<PlaceId>, // `None` represents an unlocated/unknown storage root that overlaps everything.
    pub projection: Projection,
}

impl Region {
    /// A logical write names its captured storage when retained. Alias
    /// bounds may widen a case payload to its containing sum; that bound
    /// remains the safe write footprint when the address was forgotten.
    pub fn written_storage_path(&self) -> Vec<StructuralPathSegment> {
        self.projection
            .captured_storage_path()
            .unwrap_or_else(|| self.projection.path.clone())
    }

    pub fn overlaps(&self, other: &Self) -> bool {
        self.projection.indirect
            || other.projection.indirect
            || self.root.is_none()
            || other.root.is_none()
            || (self.root == other.root
                && crate::structural_paths_may_overlap(
                    &self.projection.path,
                    &other.projection.path,
                ))
    }
}

const ALIAS_EXPAND_INLINE_THRESHOLD: usize = 16;
const EMPTY_ALIAS_SLOT: u32 = u32::MAX;

/// Inline-16 -> open-addressed deduplication set for `(PlaceId, Projection)`
/// states in `resolve`, avoiding O(N^2) sorted-vector shifts on deep alias DAGs.
#[derive(Default)]
struct ExpandedAliases {
    entries: Vec<(PlaceId, Projection)>,
    hashes: Vec<u64>,
    slots: Vec<u32>,
}

impl ExpandedAliases {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_ALIAS_SLOT)
            .expect("ExpandedAliases entry index fits in u32 slot")
    }

    fn key_hash(place: PlaceId, projection: &Projection) -> u64 {
        use std::hash::BuildHasher;
        arena::BuildIndexHasher.hash_one((place, projection))
    }

    fn place_slot(slots: &mut [u32], hash: u64, entry_index: usize) {
        let slot_value = Self::encode_slot(entry_index);
        let mask = slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        while slots[slot_index] != EMPTY_ALIAS_SLOT {
            slot_index = (slot_index + 1) & mask;
        }
        slots[slot_index] = slot_value;
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_ALIAS_SLOT; capacity];
        for (entry_index, &hash) in self.hashes.iter().enumerate() {
            Self::place_slot(&mut slots, hash, entry_index);
        }
        self.slots = slots;
    }

    fn insert(&mut self, place: PlaceId, projection: &Projection) -> bool {
        if self.slots.is_empty() {
            if self.entries.iter().any(|(existing_place, existing_proj)| {
                *existing_place == place && existing_proj == projection
            }) {
                return false;
            }
            self.entries.push((place, projection.clone()));
            if self.entries.len() > ALIAS_EXPAND_INLINE_THRESHOLD {
                self.hashes.clear();
                self.hashes.reserve(self.entries.len());
                for (existing_place, existing_proj) in &self.entries {
                    self.hashes
                        .push(Self::key_hash(*existing_place, existing_proj));
                }
                let capacity = self
                    .entries
                    .len()
                    .saturating_mul(2)
                    .max(ALIAS_EXPAND_INLINE_THRESHOLD * 2)
                    .next_power_of_two();
                self.rebuild_slots(capacity);
            }
            return true;
        }
        let hash = Self::key_hash(place, projection);
        let mask = self.slots.len() - 1;
        let mut slot_index = (hash as usize) & mask;
        loop {
            let slot_value = self.slots[slot_index];
            if slot_value == EMPTY_ALIAS_SLOT {
                break;
            }
            let entry_index = slot_value as usize;
            if self.hashes[entry_index] == hash
                && self.entries[entry_index].0 == place
                && self.entries[entry_index].1 == *projection
            {
                return false;
            }
            slot_index = (slot_index + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((place, projection.clone()));
        self.hashes.push(hash);
        if self.entries.len().saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
        } else {
            self.slots[slot_index] = Self::encode_slot(entry_index);
        }
        true
    }
}

pub fn resolve(aliases: &AliasSources, root: PlaceId, projection: Projection) -> Vec<Region> {
    let mut result = Vec::new();
    let mut pending = vec![(root, projection, Vec::<PlaceId>::new())];
    let mut expanded = ExpandedAliases::default();
    while let Some((place, projection, mut visited)) = pending.pop() {
        if visited.contains(&place) {
            continue;
        }
        visited.push(place);
        if !expanded.insert(place, &projection) {
            continue;
        }
        match aliases.sources(place) {
            Some(sources) => {
                for (source, prefix) in sources {
                    pending.push((*source, prefix.then(&projection), visited.clone()));
                }
            }
            None => result.push(Region {
                root: Some(place),
                projection,
            }),
        }
    }
    if result.is_empty() {
        result.push(Region {
            root: None,
            projection: Projection::new(&[]),
        });
    }
    result
}
fn fixed_path_within_extents(
    bounds: Option<(
        &[terminal_psi::StructuralTypeDeclaration],
        semantic_vocabulary::StructuralTypeId,
    )>,
    path: &[StructuralPathSegment],
) -> bool {
    use terminal_psi::ReferenceOriginProjection;
    let Some((types, root)) = bounds else {
        return true;
    };
    let mut prefix = Vec::with_capacity(path.len());
    for segment in path {
        if let StructuralPathSegment::FixedIndex(index) = *segment
            && !index_within_fixed_extent(Some((types, root)), &prefix, index)
        {
            return false;
        }
        prefix.push(match segment {
            StructuralPathSegment::RuntimeIndex { .. } => ReferenceOriginProjection::Element,
            other => ReferenceOriginProjection::Exact(other.clone()),
        });
    }
    true
}

fn index_within_fixed_extent(
    bounds: Option<(
        &[terminal_psi::StructuralTypeDeclaration],
        semantic_vocabulary::StructuralTypeId,
    )>,
    prefix: &[terminal_psi::ReferenceOriginProjection],
    index: u64,
) -> bool {
    let Some((types, root)) = bounds else {
        return true;
    };
    if let Some(collection_id) = crate::reference_origin_type(types.iter(), root, prefix) {
        let mut current = collection_id;
        for _ in 0..=types.len() {
            let Some(collection) = crate::structural_declaration(types.iter(), current) else {
                return true;
            };
            match collection.shape {
                terminal_psi::StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } => return index < length,
                terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
                ) => return index < capacity,
                terminal_psi::StructuralTypeShape::Reference { referent, .. } => {
                    current = referent;
                }
                _ => return true,
            }
        }
        return true;
    }
    let exact: Option<Vec<StructuralPathSegment>> = prefix
        .iter()
        .map(|segment| match segment {
            terminal_psi::ReferenceOriginProjection::Exact(step) => Some(step.clone()),
            terminal_psi::ReferenceOriginProjection::Element => None,
        })
        .collect();
    if let Some(exact) = exact
        && let Some(field) = crate::runtime_structural_field(types.iter(), root, &exact)
        && let Some(
            terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. }
            | terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity },
        ) = field.field_type.byte_sequence_carrier()
    {
        return index < capacity;
    }
    true
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod expanded_aliases_tests {
    use super::*;

    #[test]
    fn expanded_aliases_promotes_past_inline_threshold_and_dedups() {
        let mut expanded = ExpandedAliases::default();
        let proj = Projection::new(&[]);
        for raw_id in (1u64..=16u64).rev() {
            let place = PlaceId::new(raw_id).expect("nonzero place");
            assert!(expanded.insert(place, &proj));
            assert!(!expanded.insert(place, &proj));
        }
        assert!(expanded.slots.is_empty());
        for raw_id in (17u64..=40u64).rev() {
            let place = PlaceId::new(raw_id).expect("nonzero place");
            assert!(expanded.insert(place, &proj));
            assert!(!expanded.insert(place, &proj));
        }
        assert!(!expanded.slots.is_empty());
        for raw_id in 1u64..=40u64 {
            let place = PlaceId::new(raw_id).expect("nonzero place");
            assert!(!expanded.insert(place, &proj));
        }
        assert_eq!(expanded.entries.len(), 40);
    }

    #[test]
    fn alias_sources_csr_resolves_chained_and_cyclic_aliases() {
        let place_a = PlaceId::new(1).expect("nonzero place");
        let place_b = PlaceId::new(2).expect("nonzero place");
        let place_c = PlaceId::new(3).expect("nonzero place");
        let empty = Projection::new(&[]);

        let mut aliases = AliasSources::default();
        aliases.push_alias(
            place_a,
            [(place_b, empty.clone()), (place_c, empty.clone())],
        );
        aliases.push_alias(
            place_b,
            [(place_a, empty.clone()), (place_c, empty.clone())],
        );

        let resolved = resolve(&aliases, place_a, empty);
        assert_eq!(resolved.len(), 1);
        assert_eq!(resolved[0].root, Some(place_c));
    }
}
