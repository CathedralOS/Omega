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

mod projection_address;
mod projection_composition;
mod write_frames;
pub use write_frames::{
    DirectWriteFrameDependency, DirectWriteFrameRequest, ForwardedWriteFrameSite, WriteFrameError,
    bottom_up_slot_waves, bottom_up_slot_waves_slab, direct_write_frame_dependencies,
    direct_write_frame_dependencies_slab, inferred_published_write_frames,
    inferred_published_write_frames_for_in, inferred_published_write_frames_for_in_slab,
    inferred_published_write_frames_in, inferred_published_write_frames_in_slab,
    inferred_published_write_frames_slab, inferred_write_frames, inferred_write_frames_slab,
    matches_helper_contract, portable_write_frame, portable_write_frame_dependency,
    portable_write_path, validate_write_frames, validate_write_frames_for_machines_with_analyses,
    validate_write_frames_for_machines_with_analyses_slab, validate_write_frames_slab,
    validate_write_frames_with_analyses, validate_write_frames_with_analyses_slab,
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
        .filter(|machine| machine.id == call.callee)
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
    words: std::sync::Arc<[SumWord]>,
    head: usize,
}

impl SumReachability {
    // Keep the first touched word inline even when the root is late in a
    // large catalog. Size the remaining storage only on crossing a word.
    fn word(&mut self, index: usize) -> &mut SumWord {
        if index == self.inline_index {
            &mut self.inline
        } else {
            &mut std::sync::Arc::get_mut(&mut self.words)
                .expect("SumReachability words uniquely owned")[index]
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
            self.words = std::sync::Arc::from(vec![SumWord::default(); types.len().div_ceil(64)]);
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
            let StructuralTypeShape::Record {
                fields: record_fields,
                ..
            } = &declaration.shape
            else {
                return true;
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
    precise_call_write_regions_with_body_check(module, caller, operation, analysis, |callee| {
        !callee.blocks.is_empty()
    })
}

/// Slab-backed twin of [`precise_call_write_regions`] checking callee body
/// presence from `(slab, spans)` instead of `callee.blocks`.
pub fn precise_call_write_regions_slab(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    _slab: &terminal_psi::machines::body_slab::WaveBodySlab,
    spans: &[terminal_psi::machines::body_slab::MachineBodySpan],
    analysis: &mut crate::descriptors::dataflow::DescriptorAnalysis<'_>,
) -> Result<Option<Vec<CallWriteRegion>>, String> {
    precise_call_write_regions_with_body_check(module, caller, operation, analysis, |callee| {
        usize::try_from(callee.id.get().wrapping_sub(1))
            .ok()
            .and_then(|slot| {
                module
                    .machines
                    .get(slot)
                    .filter(|machine| machine.id == callee.id)
                    .map(|_| slot)
            })
            .or_else(|| module.machine_position(callee.id))
            .and_then(|slot| spans.get(slot))
            .is_some_and(|span| span.blocks_len != 0)
    })
}

fn precise_call_write_regions_with_body_check(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    analysis: &mut crate::descriptors::dataflow::DescriptorAnalysis<'_>,
    callee_has_body: impl Fn(&terminal_psi::TerminalMachine) -> bool,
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
    if !callee
        .contract
        .published_writes
        .as_ref()
        .is_some_and(|value| !Vec::is_empty(value))
        || !callee_has_body(callee)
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
    entries: Vec<(u64, PlaceId, Projection)>,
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
        for (entry_index, &(hash, _, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, hash, entry_index);
        }
        self.slots = slots;
    }

    fn insert(&mut self, place: PlaceId, projection: &Projection) -> bool {
        if self.slots.is_empty() {
            if self
                .entries
                .iter()
                .any(|(_, existing_place, existing_proj)| {
                    *existing_place == place && existing_proj == projection
                })
            {
                return false;
            }
            self.entries.push((0, place, projection.clone()));
            if self.entries.len() > ALIAS_EXPAND_INLINE_THRESHOLD {
                for (hash, existing_place, existing_proj) in &mut self.entries {
                    *hash = Self::key_hash(*existing_place, existing_proj);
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
            let (existing_hash, existing_place, existing_proj) = &self.entries[entry_index];
            if *existing_hash == hash && *existing_place == place && existing_proj == projection {
                return false;
            }
            slot_index = (slot_index + 1) & mask;
        }
        let entry_index = self.entries.len();
        self.entries.push((hash, place, projection.clone()));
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
                return false;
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
                _ => return false,
            }
        }
        return false;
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
    false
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
