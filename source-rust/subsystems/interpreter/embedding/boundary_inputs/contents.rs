// Validates and stages complete canonical structural contents, immutable byte
// and sequence fields, and zero-initialized sequence overrides into `ConstructorStorage`.

use crate::boundary::errors::TerminalInterpretError;
use crate::engine::execution::TerminalExecution;
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::structural_storage::contents::{self, StorageLeaf, StorageLeafKind};
use crate::{TerminalBoundaryStorageValue, TerminalStorageContents};

// A nested sequence can stage another description while its parent is live.
// Take ownership for the entire validation, returning only empty capacity.
thread_local! {
    static ENTRY_LEAVES: std::cell::Cell<Vec<StorageLeaf>> = const { std::cell::Cell::new(Vec::new()) };
}

struct StagedBatches {
    scalars: Vec<(
        crate::boundary::values::StructuralScalarRuntimeField,
        crate::storage::scalar_storage::ScalarCell,
    )>,
    primitives: Vec<(
        crate::boundary::values::StructuralRuntimePlace,
        crate::storage::scalar_storage::ScalarCell,
    )>,
    cases: Vec<(
        crate::boundary::values::StructuralRuntimePlace,
        crate::boundary::structural_inputs::case_membership::StructuralCaseContents,
    )>,
    overlay_roots: Vec<crate::TerminalStructuralValue>,
    track_overlays: bool,
}

impl StagedBatches {
    fn new(track_overlays: bool) -> Self {
        Self {
            scalars: Vec::new(),
            primitives: Vec::new(),
            cases: Vec::new(),
            overlay_roots: Vec::new(),
            track_overlays,
        }
    }

    fn flush_and_bind_overlays(
        self,
        execution: &TerminalExecution,
        staged: &mut ConstructorStorage,
    ) -> Result<(), TerminalInterpretError> {
        if !self.scalars.is_empty() || !self.primitives.is_empty() || !self.cases.is_empty() {
            staged.stage_batched_contents(self.scalars, self.primitives, self.cases)?;
        }
        for overlay_root in self.overlay_roots {
            staged.bind_overlay_subtree(execution, &overlay_root)?;
        }
        Ok(())
    }
}

#[derive(Default)]
struct EntryDescription(contents::StorageDescription);

impl EntryDescription {
    fn new() -> Self {
        let mut description = Self::default();
        description.0.leaves = ENTRY_LEAVES
            .try_with(std::cell::Cell::take)
            .unwrap_or_default();
        description
    }
}

impl Drop for EntryDescription {
    fn drop(&mut self) {
        let leaves = &mut self.0.leaves;
        // Limit idle memory per worker without limiting admitted input size.
        if leaves.capacity() > (8 << 20) / size_of::<StorageLeaf>() {
            return;
        }
        leaves.clear();
        let _ = ENTRY_LEAVES.try_with(|slot| {
            let idle = slot.take();
            slot.set(if idle.capacity() > leaves.capacity() {
                idle
            } else {
                std::mem::take(leaves)
            });
        });
    }
}

fn partition_point_sorted<T>(entries: &[T], mut predicate: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = entries.first() else {
        return 0;
    };
    if !predicate(first) {
        return 0;
    }
    let last_index = entries.len() - 1;
    if predicate(&entries[last_index]) {
        return entries.len();
    }
    if last_index <= 1 {
        return 1;
    }
    1 + entries[1..last_index].partition_point(predicate)
}

// The validated paths are in index order. A missing index leaves the
// cursor in place. After the first match, the partition's first probe
// handles a singleton without searching the remaining sequence.
fn take_sequence_element<'a>(
    remaining: &mut &'a [TerminalBoundaryStorageValue],
    prefix: &[semantic_vocabulary::CanonicalStructuralPathSegment],
) -> &'a [TerminalBoundaryStorageValue] {
    let belongs = |value: &TerminalBoundaryStorageValue| value.path.starts_with(prefix);
    let count = match remaining.split_first() {
        Some((first, tail)) if belongs(first) => 1 + partition_point_sorted(tail, belongs),
        _ => 0,
    };
    let (group, tail) = remaining.split_at(count);
    *remaining = tail;
    group
}

// Keep declaration order for deferred staging. Materialize references only
// when a traversal needs a different order.
fn in_path_order<'a>(
    mut leaves: impl Iterator<Item = &'a StorageLeaf> + Clone,
    count: usize,
) -> impl Iterator<Item = &'a StorageLeaf> {
    let mut reordered = Vec::new();
    if !leaves
        .clone()
        .is_sorted_by(|left, right| left.path <= right.path)
    {
        reordered.reserve_exact(count);
        reordered.extend(leaves.by_ref());
        reordered.sort_unstable_by(|left, right| left.path.cmp(&right.path));
    }
    leaves.chain(reordered)
}

fn ordered_contents_leaves(
    leaves: &[StorageLeaf],
    visible_count: usize,
) -> impl Iterator<Item = &StorageLeaf> {
    let visible = leaves.iter().filter(|leaf| {
        !matches!(
            leaf.kind,
            StorageLeafKind::ByteArray { .. } | StorageLeafKind::EmptyScalarArray { .. }
        )
    });
    in_path_order(visible, visible_count)
}

// Scalar paths arrive in canonical order. Keep a matching prefix for its
// siblings and discard it once the traversal has left that subtree.
fn byte_array_prefix_cursor<'a>(
    deferred: &'a [&'a StorageLeaf],
    byte_array_count: usize,
) -> impl FnMut(&[semantic_vocabulary::CanonicalStructuralPathSegment]) -> bool + 'a {
    let byte_arrays = deferred
        .iter()
        .copied()
        .filter(|leaf| matches!(leaf.kind, StorageLeafKind::ByteArray { .. }));
    let mut arrays = in_path_order(byte_arrays, byte_array_count).peekable();
    move |path| {
        while let Some(array) = arrays.peek() {
            if path.starts_with(&array.path) {
                return true;
            }
            if array.path.as_slice() > path {
                return false;
            }
            arrays.next();
        }
        false
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalStructuralContents {
    pub argument_index: u32,
    pub values: Vec<TerminalBoundaryStorageValue>, // Strictly ascending canonical paths covering every active leaf exactly once.
}

#[derive(Clone, Copy)]
struct ContentsOrigin {
    argument_index: Option<u32>, // Some for entry arguments, None when staging a host-returned aggregate result.
    place: semantic_vocabulary::PlaceId,
}

impl ContentsOrigin {
    fn invalid(self, reason: &'static str) -> TerminalInterpretError {
        match self.argument_index {
            Some(argument_index) => TerminalInterpretError::StructuralContentsArgumentInvalid {
                argument_index,
                reason,
            },
            None => TerminalInterpretError::StructuralContentsResultInvalid { reason },
        }
    }
}

impl TerminalExecution<'_> {
    /// Only replace empty views issued by zero initialization. Keep the
    /// complete-contents checks for each element and the parent memberships.
    pub(super) fn bind_zeroed_sequences(
        &mut self,
        initialized: &[u32],
        overrides: &[TerminalStructuralContents],
    ) -> Result<(), TerminalInterpretError> {
        use crate::boundary::values::StructuralRuntimePlace;
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        use terminal_psi::{StructuralFieldType, StructuralPathSegment, StructuralTypeShape};

        if overrides.is_empty() {
            return Ok(());
        }
        let mut staged = ConstructorStorage::new(self.account.as_ref());
        let mut cursor = self.local_structural_identities.cursor();
        for argument in overrides {
            let argument_index = argument.argument_index;
            let invalid = |reason| TerminalInterpretError::StructuralContentsArgumentInvalid {
                argument_index,
                reason,
            };
            if !initialized.contains(&argument_index) {
                return Err(invalid(
                    "sequence override requires a zero-initialized argument",
                ));
            }
            let parameter = self
                .program
                .machine(self.current_machine)?
                .structural_parameters
                .get(argument_index as usize)
                .ok_or_else(|| invalid("missing sequence receiver"))?;
            let root = self.structural_value(parameter.place)?.clone();
            let StructuralTypeShape::Record { fields, .. } =
                &self.structural_declaration(root.structural_type)?.shape
            else {
                return Err(invalid("sequence override requires a record"));
            };
            for value in &argument.values {
                let ([Path::Field(id)], TerminalStorageContents::Elements { length, values }) =
                    (value.path.as_slice(), &value.contents)
                else {
                    return Err(invalid("expected complete sequence field contents"));
                };
                let field = fields
                    .iter()
                    .find(|field| field.id == *id && !field.relevance.is_erased())
                    .ok_or_else(|| invalid("missing sequence field"))?;
                let StructuralFieldType::Structural(declaration) = field.field_type else {
                    return Err(invalid("expected a sequence field"));
                };
                let mut home = self.immutable_contents_root(&root, &value.path)?;
                home.structural_type = declaration;
                home.path.push(StructuralPathSegment::Field(field.identity));
                let destination = StructuralRuntimePlace::from(&home);
                if !self
                    .structural_element_view_fields
                    .get(&destination)
                    .is_some_and(|view| view.len() == 0)
                {
                    return Err(invalid("missing empty sequence backing"));
                }
                let track_overlays = self
                    .program
                    .target_layouts
                    .as_ref()
                    .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
                let mut batches = StagedBatches::new(track_overlays);
                self.stage_immutable_sequence_contents(
                    ContentsOrigin {
                        argument_index: Some(argument_index),
                        place: parameter.place,
                    },
                    &home,
                    *length,
                    values,
                    &mut staged,
                    &mut batches,
                    &mut cursor,
                )?;
                batches.flush_and_bind_overlays(self, &mut staged)?;
            }
        }
        staged.publish(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    /// Apply sparse canonical scalar and sum-case overrides on top of
    /// zero-initialized entry arguments without materializing untouched
    /// zero-padded fixed-array tail elements.
    pub(super) fn bind_zeroed_leaf_overrides(
        &mut self,
        initialized: &[u32],
        overrides: &[TerminalStructuralContents],
    ) -> Result<(), TerminalInterpretError> {
        use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
        use crate::boundary::values::{StructuralRuntimePlace, StructuralScalarRuntimeField};
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        use terminal_psi::{StructuralFieldType, StructuralPathSegment, StructuralTypeShape};

        if overrides.is_empty() {
            return Ok(());
        }
        let types = self.program.structural_types();
        for argument in overrides {
            let argument_index = argument.argument_index;
            let invalid = |reason| TerminalInterpretError::StructuralContentsArgumentInvalid {
                argument_index,
                reason,
            };
            if !initialized.contains(&argument_index) {
                return Err(invalid(
                    "leaf override requires a zero-initialized argument",
                ));
            }
            if argument
                .values
                .windows(2)
                .any(|pair| pair[0].path >= pair[1].path)
            {
                return Err(invalid(
                    "leaf overrides must have unique paths in canonical order",
                ));
            }
            let parameter = self
                .program
                .machine(self.current_machine)?
                .structural_parameters
                .get(argument_index as usize)
                .ok_or_else(|| invalid("missing leaf-override receiver"))?;
            let root = self.structural_value(parameter.place)?.clone();
            for entry in &argument.values {
                if entry.path.is_empty() {
                    return Err(invalid("leaf override requires a non-empty path"));
                }
                let mut runtime_place = StructuralRuntimePlace::from(&root);
                let mut current_type = root.structural_type;
                let mut index = 0usize;
                let segments = entry.path.as_slice();
                while index < segments.len() {
                    let is_last = index + 1 == segments.len();
                    let declaration = types.declaration(&current_type)?;
                    match (&declaration.shape, &segments[index]) {
                        (StructuralTypeShape::Record { fields, .. }, Path::Field(field_id)) => {
                            let field = fields
                                .iter()
                                .find(|candidate| {
                                    candidate.id == *field_id && !candidate.relevance.is_erased()
                                })
                                .ok_or_else(|| {
                                    invalid("leaf override names absent record field")
                                })?;
                            if is_last {
                                match (&field.field_type, &entry.contents) {
                                    (
                                        StructuralFieldType::Structural(child_type),
                                        TerminalStorageContents::Case(case_id),
                                    ) => {
                                        let child_declaration = types.declaration(child_type)?;
                                        let StructuralTypeShape::Sum { cases } =
                                            &child_declaration.shape
                                        else {
                                            return Err(invalid(
                                                "case leaf override requires a sum field",
                                            ));
                                        };
                                        if !cases.iter().any(|case| case.id == *case_id) {
                                            return Err(invalid(
                                                "case leaf override names absent sum case",
                                            ));
                                        }
                                        runtime_place
                                            .path
                                            .push(StructuralPathSegment::Field(field.identity));
                                        self.structural_cases.insert(
                                            runtime_place,
                                            StructuralCaseContents {
                                                structural_type: *child_type,
                                                case: *case_id,
                                            },
                                        )?;
                                        break;
                                    }
                                    (
                                        field_type,
                                        TerminalStorageContents::Scalar {
                                            value,
                                            stored_scalar,
                                        },
                                    ) => {
                                        let expected_scalar =
                                            field_type.scalar_type().ok_or_else(|| {
                                                invalid(
                                                    "scalar leaf override requires a scalar field",
                                                )
                                            })?;
                                        let expected_stored = field
                                            .storage
                                            .as_ref()
                                            .and_then(|storage| storage.stored_scalar())
                                            .unwrap_or(expected_scalar);
                                        if *stored_scalar != expected_stored
                                            || !value.satisfies_field(field_type)
                                        {
                                            return Err(invalid(
                                                "scalar leaf override differs from field type",
                                            ));
                                        }
                                        let key = StructuralScalarRuntimeField::member(
                                            runtime_place,
                                            field.id,
                                        );
                                        self.structural_scalar_fields.insert(key, value.clone())?;
                                        break;
                                    }
                                    (
                                        _,
                                        TerminalStorageContents::Case(_)
                                        | TerminalStorageContents::Bytes(_)
                                        | TerminalStorageContents::Elements { .. },
                                    ) => {
                                        return Err(invalid(
                                            "unsupported leaf override payload for record field",
                                        ));
                                    }
                                }
                            } else {
                                let StructuralFieldType::Structural(child_type) = field.field_type
                                else {
                                    return Err(invalid(
                                        "non-terminal leaf override segment requires a structural field",
                                    ));
                                };
                                runtime_place
                                    .path
                                    .push(StructuralPathSegment::Field(field.identity));
                                current_type = child_type;
                                index += 1;
                            }
                        }
                        (
                            StructuralTypeShape::FixedArray { element, length },
                            Path::FixedIndex(element_index),
                        ) => {
                            let literal_len = length.literal().ok_or_else(|| {
                                invalid("leaf override array extent is not closed")
                            })?;
                            if *element_index >= literal_len {
                                return Err(invalid("leaf override array index out of bounds"));
                            }
                            runtime_place
                                .path
                                .push(StructuralPathSegment::FixedIndex(*element_index));
                            current_type = *element;
                            if is_last {
                                let element_declaration = types.declaration(element)?;
                                match (&element_declaration.shape, &entry.contents) {
                                    (
                                        StructuralTypeShape::PrimitiveScalar(scalar),
                                        TerminalStorageContents::Scalar {
                                            value,
                                            stored_scalar,
                                        },
                                    ) => {
                                        if *stored_scalar != *scalar
                                            || !value.satisfies_field(&StructuralFieldType::Scalar(
                                                *scalar,
                                            ))
                                        {
                                            return Err(invalid(
                                                "array scalar leaf override differs from element type",
                                            ));
                                        }
                                        self.structural_primitive_storage
                                            .insert(runtime_place, value.clone())?;
                                        break;
                                    }
                                    (
                                        StructuralTypeShape::Sum { cases },
                                        TerminalStorageContents::Case(case_id),
                                    ) => {
                                        if !cases.iter().any(|case| case.id == *case_id) {
                                            return Err(invalid(
                                                "array case leaf override names absent sum case",
                                            ));
                                        }
                                        self.structural_cases.insert(
                                            runtime_place,
                                            StructuralCaseContents {
                                                structural_type: *element,
                                                case: *case_id,
                                            },
                                        )?;
                                        break;
                                    }
                                    (
                                        StructuralTypeShape::PrimitiveScalar(_)
                                        | StructuralTypeShape::Sum { .. }
                                        | StructuralTypeShape::Record { .. }
                                        | StructuralTypeShape::FixedArray { .. }
                                        | StructuralTypeShape::ElementView { .. }
                                        | StructuralTypeShape::ByteSequence(_)
                                        | StructuralTypeShape::Reference { .. }
                                        | StructuralTypeShape::Opaque
                                        | StructuralTypeShape::BorrowingOpaque { .. }
                                        | StructuralTypeShape::Mixed { .. }
                                        | StructuralTypeShape::TargetSum { .. }
                                        | StructuralTypeShape::AtomicCell(_)
                                        | StructuralTypeShape::TypeParameter,
                                        TerminalStorageContents::Scalar { .. }
                                        | TerminalStorageContents::Case(_)
                                        | TerminalStorageContents::Bytes(_)
                                        | TerminalStorageContents::Elements { .. },
                                    ) => {
                                        return Err(invalid(
                                            "unsupported terminal leaf override on array element",
                                        ));
                                    }
                                }
                            }
                            index += 1;
                        }
                        (StructuralTypeShape::Sum { cases }, Path::Case(case_id)) => {
                            let case = cases
                                .iter()
                                .find(|candidate| candidate.id == *case_id)
                                .ok_or_else(|| invalid("leaf override names absent sum case"))?;
                            let active_case = self
                                .structural_cases
                                .get(&runtime_place)
                                .map(|contents| contents.case)
                                .or_else(|| declaration.shape.zero_case().map(|(zero, _)| zero.id));
                            if active_case != Some(*case_id) {
                                return Err(invalid(
                                    "case payload leaf override does not match active sum case",
                                ));
                            }
                            let Some(Path::Field(field_id)) = segments.get(index + 1) else {
                                return Err(invalid(
                                    "case leaf override must name a payload field",
                                ));
                            };
                            let field = case
                                .fields
                                .iter()
                                .find(|candidate| {
                                    candidate.id == *field_id && !candidate.relevance.is_erased()
                                })
                                .ok_or_else(|| {
                                    invalid("leaf override names absent sum payload field")
                                })?;
                            let payload_is_last = index + 2 == segments.len();
                            if payload_is_last {
                                match (&field.field_type, &entry.contents) {
                                    (
                                        StructuralFieldType::Structural(child_type),
                                        TerminalStorageContents::Case(inner_case_id),
                                    ) => {
                                        let child_declaration = types.declaration(child_type)?;
                                        let StructuralTypeShape::Sum { cases: inner_cases } =
                                            &child_declaration.shape
                                        else {
                                            return Err(invalid(
                                                "case leaf override requires a sum payload field",
                                            ));
                                        };
                                        if !inner_cases
                                            .iter()
                                            .any(|candidate| candidate.id == *inner_case_id)
                                        {
                                            return Err(invalid(
                                                "case leaf override names absent nested sum case",
                                            ));
                                        }
                                        runtime_place
                                            .path
                                            .push(StructuralPathSegment::Case(*case_id));
                                        runtime_place
                                            .path
                                            .push(StructuralPathSegment::Field(field.identity));
                                        self.structural_cases.insert(
                                            runtime_place,
                                            StructuralCaseContents {
                                                structural_type: *child_type,
                                                case: *inner_case_id,
                                            },
                                        )?;
                                        break;
                                    }
                                    (
                                        field_type,
                                        TerminalStorageContents::Scalar {
                                            value,
                                            stored_scalar,
                                        },
                                    ) => {
                                        let expected_scalar = field_type.scalar_type().ok_or_else(
                                            || {
                                                invalid(
                                                    "scalar payload override requires a scalar field",
                                                )
                                            },
                                        )?;
                                        let expected_stored = field
                                            .storage
                                            .as_ref()
                                            .and_then(|storage| storage.stored_scalar())
                                            .unwrap_or(expected_scalar);
                                        if *stored_scalar != expected_stored
                                            || !value.satisfies_field(field_type)
                                        {
                                            return Err(invalid(
                                                "scalar payload override differs from field type",
                                            ));
                                        }
                                        let key = StructuralScalarRuntimeField::case_payload(
                                            runtime_place,
                                            field.id,
                                        );
                                        self.structural_scalar_fields.insert(key, value.clone())?;
                                        break;
                                    }
                                    (
                                        _,
                                        TerminalStorageContents::Case(_)
                                        | TerminalStorageContents::Bytes(_)
                                        | TerminalStorageContents::Elements { .. },
                                    ) => {
                                        return Err(invalid(
                                            "unsupported leaf override payload for sum field",
                                        ));
                                    }
                                }
                            } else {
                                let StructuralFieldType::Structural(child_type) = field.field_type
                                else {
                                    return Err(invalid(
                                        "non-terminal payload override requires a structural field",
                                    ));
                                };
                                runtime_place
                                    .path
                                    .push(StructuralPathSegment::Case(*case_id));
                                runtime_place
                                    .path
                                    .push(StructuralPathSegment::Field(field.identity));
                                current_type = child_type;
                                index += 2;
                            }
                        }
                        (
                            StructuralTypeShape::Record { .. }
                            | StructuralTypeShape::FixedArray { .. }
                            | StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::ElementView { .. }
                            | StructuralTypeShape::PrimitiveScalar(_)
                            | StructuralTypeShape::ByteSequence(_)
                            | StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::Opaque
                            | StructuralTypeShape::BorrowingOpaque { .. }
                            | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. }
                            | StructuralTypeShape::AtomicCell(_)
                            | StructuralTypeShape::TypeParameter,
                            Path::Field(_) | Path::FixedIndex(_) | Path::Case(_) | Path::Referent,
                        ) => {
                            return Err(invalid(
                                "leaf override path segment does not match structural type",
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn bind_structural_contents(
        &mut self,
        arguments: &[TerminalStructuralContents],
    ) -> Result<(), TerminalInterpretError> {
        if arguments.is_empty() {
            return Ok(());
        }
        let mut staged = ConstructorStorage::new(self.account.as_ref());
        let mut cursor = self.local_structural_identities.cursor();
        let track_overlays = self
            .program
            .target_layouts
            .as_ref()
            .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
        let mut batches = StagedBatches::new(track_overlays);
        for argument in arguments {
            let invalid = |reason| TerminalInterpretError::StructuralContentsArgumentInvalid {
                argument_index: argument.argument_index,
                reason,
            };
            let parameter = self
                .program
                .machine(self.current_machine)?
                .structural_parameters
                .get(argument.argument_index as usize)
                .ok_or_else(|| invalid("contents name no structural argument"))?;
            let root = self.structural_value(parameter.place)?.clone();
            self.stage_structural_contents(
                ContentsOrigin {
                    argument_index: Some(argument.argument_index),
                    place: parameter.place,
                },
                &root,
                &argument.values,
                &[],
                &mut staged,
                &mut batches,
                &mut cursor,
            )?;
        }
        batches.flush_and_bind_overlays(self, &mut staged)?;
        staged.publish(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    pub(crate) fn stage_structural_result_contents(
        &self,
        place: semantic_vocabulary::PlaceId,
        root: &crate::TerminalStructuralValue,
        values: &[TerminalBoundaryStorageValue],
        staged: &mut ConstructorStorage,
        cursor: &mut Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        let track_overlays = self
            .program
            .target_layouts
            .as_ref()
            .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
        let mut batches = StagedBatches::new(track_overlays);
        self.stage_structural_contents(
            ContentsOrigin {
                argument_index: None,
                place,
            },
            root,
            values,
            &[],
            staged,
            &mut batches,
            cursor,
        )?;
        batches.flush_and_bind_overlays(self, staged)
    }

    fn stage_structural_contents(
        &self,
        origin: ContentsOrigin,
        root: &crate::TerminalStructuralValue,
        values: &[TerminalBoundaryStorageValue],
        prefix: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        staged: &mut ConstructorStorage,
        batches: &mut StagedBatches,
        cursor: &mut Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        let invalid = |reason| origin.invalid(reason);
        if values.windows(2).any(|pair| pair[0].path >= pair[1].path) {
            return Err(invalid(
                "contents must have unique paths in canonical order",
            ));
        }
        let has_backing = values.iter().any(|value| {
            matches!(
                &value.contents,
                TerminalStorageContents::Bytes(_) | TerminalStorageContents::Elements { .. }
            )
        });
        if !has_backing
            && let Ok(plan) = crate::boundary::values::AggregatePlan::new(
                self.structural_declaration(root.structural_type)?,
                |identity| self.structural_types().get(&identity),
            )
            && plan.count()? != values.len()
        {
            return Err(invalid(
                "contents differ from the complete declared leaf count",
            ));
        }
        let mut entry = EntryDescription::new();
        let description = &mut entry.0;
        description
            .collect(
                self,
                root,
                terminal_psi::StructuralAccess::MutableBorrow,
                Some(values),
                prefix,
            )
            .map_err(|error| error.in_argument_preparation("describe complete entry contents"))?;
        if description.requires_erased_establishment {
            return Err(invalid(
                "scalar/case contents cannot establish erased bindings",
            ));
        }
        let leaves = description.leaves.as_slice();
        // Byte-array and empty-scalar-array leaves are container markers rather
        // than standalone values in `values`; we exclude them from `visible_count`
        // and pack their contiguous scalar spans in a second pass below.
        let mut byte_array_count = 0;
        let mut deferred_arrays = Vec::new();
        let mut has_opaque_or_byte_field = false;
        for leaf in leaves {
            match &leaf.kind {
                StorageLeafKind::Scalar { .. } | StorageLeafKind::Case { .. } => {}
                StorageLeafKind::ByteField { .. } | StorageLeafKind::Opaque { .. } => {
                    has_opaque_or_byte_field = true;
                }
                StorageLeafKind::ByteArray { .. } => {
                    byte_array_count += 1;
                    deferred_arrays.push(leaf);
                }
                StorageLeafKind::EmptyScalarArray { .. } => {
                    deferred_arrays.push(leaf);
                }
            }
        }
        if !has_backing && has_opaque_or_byte_field {
            return Err(invalid(
                "scalar/case contents cannot establish opaque or reference backing",
            ));
        }
        let visible_count = leaves.len() - deferred_arrays.len();
        if visible_count != values.len() {
            return Err(invalid(
                "contents must supply every active scalar and case exactly once",
            ));
        }
        let mut in_byte_array = byte_array_prefix_cursor(&deferred_arrays, byte_array_count);
        for (leaf, value) in ordered_contents_leaves(leaves, visible_count).zip(values) {
            let plain_root;
            let root = if matches!(
                value.contents,
                TerminalStorageContents::Bytes(_) | TerminalStorageContents::Elements { .. }
            ) {
                let path = leaf
                    .path
                    .strip_prefix(prefix)
                    .ok_or_else(|| invalid("immutable contents lost their containing path"))?;
                plain_root = self.immutable_contents_root(root, path)?;
                &plain_root
            } else {
                root
            };
            if let TerminalStorageContents::Elements { length, values } = &value.contents {
                if leaf.path != value.path {
                    return Err(invalid(
                        "sequence contents do not name the complete active path",
                    ));
                }
                let StorageLeafKind::Opaque {
                    destination,
                    declaration,
                } = &leaf.kind
                else {
                    return Err(invalid("sequence contents name no descriptor"));
                };
                let mut home = root.clone();
                home.path = destination.path.clone();
                home.structural_type = *declaration;
                self.stage_immutable_sequence_contents(
                    origin, &home, *length, values, staged, batches, cursor,
                )?;
                continue;
            }
            if let TerminalStorageContents::Bytes(bytes) = &value.contents {
                if leaf.path != value.path {
                    return Err(invalid(
                        "byte contents do not name the complete active path",
                    ));
                }
                self.stage_immutable_contents(origin, root, leaf, bytes, staged)
                    .map_err(|error| {
                        error.in_argument_preparation("bind immutable byte contents")
                    })?;
                continue;
            }
            leaf.validate_value(value).map_err(invalid)?;
            match (&leaf.kind, &value.contents) {
                (
                    StorageLeafKind::Scalar { destination, .. },
                    TerminalStorageContents::Scalar { value, .. },
                ) => {
                    if !in_byte_array(&leaf.path) {
                        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
                        match destination {
                            PrimitiveStorageEndpoint::Scalar(home) => {
                                batches.primitives.push((
                                    home.clone(),
                                    crate::storage::scalar_storage::ScalarCell::Local(
                                        value.clone(),
                                    ),
                                ));
                            }
                            PrimitiveStorageEndpoint::ScalarField(field) => {
                                batches.scalars.push((
                                    field.clone(),
                                    crate::storage::scalar_storage::ScalarCell::Local(
                                        value.clone(),
                                    ),
                                ));
                            }
                            PrimitiveStorageEndpoint::CaseTagByte { .. }
                            | PrimitiveStorageEndpoint::RepresentationByte(_)
                            | PrimitiveStorageEndpoint::Projection { .. }
                            | PrimitiveStorageEndpoint::ArrayElement { .. }
                            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                            | PrimitiveStorageEndpoint::ViewByte { .. } => {
                                return Err(crate::boundary::errors::malformed());
                            }
                        }
                    }
                }
                (
                    StorageLeafKind::Case {
                        destination,
                        structural_type,
                        case,
                    },
                    TerminalStorageContents::Case(_),
                ) => {
                    batches.cases.push((
                        destination.clone(),
                        crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
                            structural_type: *structural_type,
                            case: *case,
                        },
                    ));
                }
                _ => return Err(invalid("contents do not select a scalar or case")),
            }
        }
        for &leaf in &deferred_arrays {
            match &leaf.kind {
                StorageLeafKind::ByteArray {
                    destination,
                    structural_type,
                    ..
                } => {
                    let start = partition_point_sorted(values, |value| value.path < leaf.path);
                    // The validated paths are canonical, so all elements of
                    // this array occupy one contiguous span after the lower bound.
                    let tail = &values[start..];
                    let length =
                        partition_point_sorted(tail, |value| value.path.starts_with(&leaf.path));
                    staged.stage_array_from(
                        self,
                        *structural_type,
                        &tail[..length],
                        destination,
                        |element| match &element.contents {
                            TerminalStorageContents::Scalar { value, .. } => Ok(value),
                            TerminalStorageContents::Case(_)
                            | TerminalStorageContents::Bytes(_)
                            | TerminalStorageContents::Elements { .. } => {
                                Err(invalid("byte array element is not a scalar"))
                            }
                        },
                    )?;
                }
                StorageLeafKind::EmptyScalarArray {
                    destination,
                    structural_type,
                } => {
                    staged.stage_array(self, *structural_type, &[], destination)?;
                }
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Case { .. }
                | StorageLeafKind::Opaque { .. }
                | StorageLeafKind::ByteField { .. } => {}
            }
        }
        if batches.track_overlays {
            batches.overlay_roots.push(root.clone());
        }
        Ok(())
    }

    /// Plain backing may initialize a sibling of a qualified member, but
    /// cannot establish a membership on the selected storage. Translate the
    /// stored field IDs through their declaration before checking overlap;
    /// keep the parent's memberships and project only this leaf's carrier.
    fn immutable_contents_root(
        &self,
        root: &crate::TerminalStructuralValue,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    ) -> Result<crate::TerminalStructuralValue, TerminalInterpretError> {
        use crate::boundary::errors::malformed;
        // The contents walk already validated the leaf. With no memberships
        // there is nothing to project; inline byte fields need no extra
        // standalone descriptor declaration merely to retain plain backing.
        if root.qualifications.is_empty() && root.projected_qualifications.is_empty() {
            return Ok(root.clone());
        }
        let path = terminal_semantics::canonical_structural_storage_path(
            self.structural_types(),
            root.structural_type,
            path,
        )
        .ok_or_else(|| {
            malformed().in_argument_preparation("immutable contents need their exact declared path")
        })?;
        if !terminal_semantics::structural_memberships_disjoint_from_write(
            &root.qualifications,
            &root.projected_qualifications,
            &path,
        ) {
            return Err(malformed().in_argument_preparation(
                "immutable contents cannot establish overlapping qualifications",
            ));
        }
        let mut selected = root.clone();
        (selected.qualifications, selected.projected_qualifications) =
            terminal_psi::StructuralPathQualification::select(
                &root.qualifications,
                &root.projected_qualifications,
                &path,
            );
        Ok(selected)
    }

    fn stage_immutable_sequence_contents(
        &self,
        origin: ContentsOrigin,
        root: &crate::TerminalStructuralValue,
        length: usize,
        values: &[TerminalBoundaryStorageValue],
        staged: &mut ConstructorStorage,
        batches: &mut StagedBatches,
        cursor: &mut Option<u64>,
    ) -> Result<(), TerminalInterpretError> {
        use crate::boundary::errors::malformed;
        use crate::storage::element_views::{
            ElementView, immutable_sequence::ImmutableStructuralSequence,
        };
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        use terminal_psi::{StructuralAccess, StructuralTypeShape};
        let declaration = self.structural_declaration(root.structural_type)?;
        let StructuralTypeShape::ElementView {
            element,
            access: None | Some(StructuralAccess::SharedBorrow),
        } = declaration.shape
        else {
            return Err(
                malformed().in_argument_preparation("sequence contents require immutable backing")
            );
        };
        let element_declaration = self.structural_declaration(element)?;
        if !root.qualifications.is_empty()
            || !root.projected_qualifications.is_empty()
            || declaration.owns_linear_claim
            || element_declaration.owns_linear_claim
            || !element_declaration.no_code_affine_cleanup
            || !element_declaration.descriptor_cleanup
            || values.windows(2).any(|pair| pair[0].path >= pair[1].path)
            || values.iter().any(|value| {
                !matches!(value.path.first(), Some(Path::FixedIndex(index))
                if usize::try_from(*index).is_ok_and(|index| index < length))
            })
        {
            return Err(malformed()
                .in_argument_preparation("sequence contents have no complete immutable roster"));
        }
        let mut remaining = values;
        let elements = ImmutableStructuralSequence::from_values(
            length,
            (0..length).map(|index| {
                let index = u64::try_from(index).map_err(|_| malformed())?;
                let prefix = [Path::FixedIndex(index)];
                let group = take_sequence_element(&mut remaining, &prefix);
                let child = crate::TerminalStructuralValue::minted(
                    self.local_structural_identities.allocate_staged(cursor)?,
                    element,
                    Vec::new(),
                );
                self.stage_structural_contents(
                    origin, &child, group, &prefix, staged, batches, cursor,
                )?;
                Ok(child)
            }),
            self.account.as_ref(),
        )?;
        staged.stage_element_view(
            crate::boundary::values::StructuralRuntimePlace::from(root),
            ElementView::immutable_sequence(elements, root.clone(), origin.place),
        )
    }

    fn stage_immutable_contents(
        &self,
        origin: ContentsOrigin,
        root: &crate::TerminalStructuralValue,
        leaf: &crate::storage::structural_storage::contents::StorageLeaf,
        bytes: &[u8],
        staged: &mut ConstructorStorage,
    ) -> Result<(), TerminalInterpretError> {
        use crate::boundary::errors::malformed;
        use crate::boundary::values::{
            StructuralByteSequenceRuntimeField, StructuralFieldNamespace,
        };
        use crate::storage::byte_sequences::{
            ByteSequenceView,
            binding::{ByteOwnerHome, ByteSequenceBinding},
            storage::ByteSequenceStorage,
        };
        if !root.qualifications.is_empty() || !root.projected_qualifications.is_empty() {
            return Err(malformed()
                .in_argument_preparation("byte contents cannot establish qualifications"));
        }
        match &leaf.kind {
            StorageLeafKind::Opaque {
                destination,
                declaration,
            } => {
                let declaration = self.structural_declaration(*declaration)?;
                if declaration.owns_linear_claim {
                    return Err(malformed().in_argument_preparation(
                        "byte contents require an immutable byte declaration",
                    ));
                }
                let entry_parameter_access = match origin.argument_index {
                    Some(argument_index) if destination.path.is_empty() => Some(
                        self.program
                            .machine(self.current_machine)?
                            .structural_parameters
                            .get(argument_index as usize)
                            .ok_or_else(malformed)?
                            .access,
                    ),
                    _ => None,
                };
                if entry_parameter_access == Some(terminal_psi::StructuralAccess::MutableBorrow)
                    && matches!(
                        declaration.shape,
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: None | Some(terminal_psi::StructuralAccess::MutableBorrow),
                            }
                        )
                    )
                {
                    let capacity = u64::try_from(bytes.len()).map_err(|_| malformed())?;
                    let mut home = root.clone();
                    home.path = destination.path.clone();
                    home.structural_type = declaration.id;
                    let storage = ByteSequenceStorage::copy(bytes, self.account.as_ref())?;
                    staged.stage_byte_array(destination.clone(), declaration.id, storage)?;
                    return staged.stage_byte_descriptor(
                        destination.clone(),
                        ByteSequenceBinding::MutableOwner {
                            home: ByteOwnerHome::Storage(destination.clone()),
                            capacity,
                            referent: home.clone(),
                            descriptor_home: Some(home),
                        },
                    );
                }
                if !declaration.shape.is_shared_readable_byte_view() {
                    return Err(malformed().in_argument_preparation(
                        "byte contents require an immutable byte declaration",
                    ));
                }
                let mut home = root.clone();
                home.path = destination.path.clone();
                home.structural_type = declaration.id;
                let view =
                    ByteSequenceView::new(ByteSequenceStorage::copy(bytes, self.account.as_ref())?)
                        .with_descriptor_home(home);
                staged.stage_byte_descriptor(
                    destination.clone(),
                    ByteSequenceBinding::Immutable(view),
                )
            }
            StorageLeafKind::ByteField {
                parent,
                field,
                declaration,
            } => {
                if !declaration
                    .byte_sequence_carrier()
                    .is_some_and(|carrier| carrier.is_shared_readable_view())
                    || !declaration.byte_predicates().holds_for(bytes)
                {
                    return Err(malformed().in_argument_preparation(
                        "byte field contents differ from their access or predicates",
                    ));
                }
                let namespace = if matches!(
                    leaf.path.iter().rev().nth(1),
                    Some(semantic_vocabulary::CanonicalStructuralPathSegment::Case(_))
                ) {
                    StructuralFieldNamespace::CasePayload
                } else {
                    StructuralFieldNamespace::Member
                };
                staged.stage_byte_field(
                    StructuralByteSequenceRuntimeField {
                        parent: parent.clone(),
                        namespace,
                        field: *field,
                    },
                    ByteSequenceBinding::Immutable(ByteSequenceView::new(
                        ByteSequenceStorage::copy(bytes, self.account.as_ref())?,
                    )),
                )
            }
            StorageLeafKind::Scalar { .. }
            | StorageLeafKind::Case { .. }
            | StorageLeafKind::ByteArray { .. }
            | StorageLeafKind::EmptyScalarArray { .. } => Err(malformed()
                .in_argument_preparation("byte contents name scalar or non-byte storage")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::values::{
        StructuralByteSequenceRuntimeField, StructuralFieldNamespace, StructuralRuntimePlace,
    };
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment as Path, PlaceId, StructuralDomainId, StructuralFieldId,
        StructuralTypeId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration,
        StructuralFieldType, StructuralPathQualification, StructuralPathSegment,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    #[test]
    fn entry_scratch_retains_capacity_without_leaves_or_establishments() {
        let mut outer = EntryDescription::new();
        outer.0.requires_erased_establishment = true;
        outer.0.requires_atomic_storage = true;
        outer.0.leaves.push(StorageLeaf {
            path: vec![Path::FixedIndex(1)],
            kind: StorageLeafKind::Opaque {
                destination: StructuralRuntimePlace {
                    opaque_identity: 7,
                    path: Vec::new(),
                },
                declaration: StructuralTypeId::new(1).unwrap(),
            },
        });
        let pointer = outer.0.leaves.as_ptr();
        let nested = EntryDescription::new();
        assert!(nested.0.leaves.is_empty());
        assert_eq!(outer.0.leaves.len(), 1);
        drop(nested);
        drop(outer);
        let next = EntryDescription::new();
        assert_eq!(next.0.leaves.as_ptr(), pointer);
        assert!(next.0.leaves.is_empty());
        assert!(!next.0.requires_erased_establishment);
        assert!(!next.0.requires_atomic_storage);
    }

    #[test]
    fn sequence_element_groups_preserve_gaps_and_nested_paths() {
        let widths = [0, 1, 0, 2, 3, 4, 7, 8, 9, 33, 0];
        let mut values = Vec::new();
        for (index, width) in widths.into_iter().enumerate() {
            for field in 0..width {
                values.push(TerminalBoundaryStorageValue {
                    path: vec![
                        Path::FixedIndex(index as u64),
                        Path::FixedIndex(field as u64),
                    ],
                    contents: TerminalStorageContents::Scalar {
                        value: crate::TerminalScalarValue::BooleanBits(
                            true,
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        stored_scalar: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    },
                });
            }
        }
        let mut remaining = values.as_slice();
        for (index, width) in widths.into_iter().enumerate() {
            let prefix = [Path::FixedIndex(index as u64)];
            let group = take_sequence_element(&mut remaining, &prefix);
            assert_eq!(group.len(), width);
            assert!(group.iter().all(|value| value.path.starts_with(&prefix)));
        }
        assert!(remaining.is_empty());
    }

    #[test]
    fn ordered_contents_leaves_skip_array_descriptors_and_sort_only_visible_paths() {
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let home = || StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };
        let opaque = |index| StorageLeaf {
            path: vec![Path::FixedIndex(index)],
            kind: StorageLeafKind::Opaque {
                destination: home(),
                declaration: structural_type_id,
            },
        };
        let mut leaves = [
            opaque(1),
            StorageLeaf {
                path: vec![Path::FixedIndex(9)],
                kind: StorageLeafKind::ByteArray {
                    destination: home(),
                    structural_type: structural_type_id,
                    length: 1,
                    compact: false,
                },
            },
            StorageLeaf {
                path: vec![Path::FixedIndex(0)],
                kind: StorageLeafKind::EmptyScalarArray {
                    destination: home(),
                    structural_type: structural_type_id,
                },
            },
            opaque(2),
        ];
        assert!(ordered_contents_leaves(&leaves[1..3], 0).next().is_none());
        let check = |leaves: &[StorageLeaf]| {
            assert!(
                ordered_contents_leaves(leaves, 2)
                    .map(|leaf| leaf.path[0])
                    .eq([Path::FixedIndex(1), Path::FixedIndex(2)])
            );
        };
        check(&leaves);
        leaves.swap(0, 3);
        check(&leaves);
    }

    fn declaration(id: StructuralTypeId, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    #[test]
    fn byte_array_prefix_cursor_handles_gaps_siblings_and_declaration_order() {
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let home = || StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };
        let array = |path| StorageLeaf {
            path,
            kind: StorageLeafKind::ByteArray {
                destination: home(),
                structural_type: structural_type_id,
                length: 2,
                compact: false,
            },
        };
        let first = array(vec![Path::FixedIndex(1)]);
        let last = array(vec![Path::FixedIndex(3)]);
        let empty = StorageLeaf {
            path: vec![Path::FixedIndex(2)],
            kind: StorageLeafKind::EmptyScalarArray {
                destination: home(),
                structural_type: structural_type_id,
            },
        };
        let deferred = [&last, &empty, &first];
        let mut contains = byte_array_prefix_cursor(&deferred, 2);
        for row in 0..5 {
            for column in 0..2 {
                assert_eq!(
                    contains(&[Path::FixedIndex(row), Path::FixedIndex(column)]),
                    row == 1 || row == 3
                );
            }
        }
        let root = array(Vec::new());
        let roots = [&root];
        let mut contains = byte_array_prefix_cursor(&roots, 1);
        assert!(contains(&[Path::FixedIndex(0)]));
        assert!(contains(&[Path::FixedIndex(1)]));
    }

    #[test]
    fn entry_byte_array_spans_keep_adjacent_rows_separate() {
        use crate::storage::primitive_storage::encoding::{
            byte_integer_type, unsigned_byte_scalar,
        };
        let byte = StructuralTypeId::new(1).unwrap();
        let row = StructuralTypeId::new(2).unwrap();
        let matrix = StructuralTypeId::new(3).unwrap();
        let scalar = semantic_vocabulary::ScalarType::Integer(byte_integer_type().unwrap());
        let array = |element, length| StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        };
        let mut program = empty_program();
        Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types
            .extend([
                declaration(byte, StructuralTypeShape::PrimitiveScalar(scalar)),
                declaration(row, array(byte, 3)),
                declaration(matrix, array(row, 2)),
            ]);
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let root = crate::TerminalStructuralValue::minted(44, matrix, Vec::new());
        let mut values = [0, 1, 255, 128, 7, 9]
            .into_iter()
            .enumerate()
            .map(|(index, byte)| {
                let index = index as u64;
                TerminalBoundaryStorageValue {
                    path: vec![Path::FixedIndex(index / 3), Path::FixedIndex(index % 3)],
                    contents: TerminalStorageContents::Scalar {
                        value: unsigned_byte_scalar(byte).unwrap(),
                        stored_scalar: scalar,
                    },
                }
            })
            .collect::<Vec<_>>();
        let stage = |values: &[TerminalBoundaryStorageValue]| {
            let mut staged = ConstructorStorage::new(None);
            execution.stage_structural_result_contents(
                PlaceId::new(1).unwrap(),
                &root,
                values,
                &mut staged,
                &mut None,
            )?;
            Ok::<_, TerminalInterpretError>(staged)
        };
        assert!(stage(&values[..5]).is_err());
        let staged = stage(&values).unwrap();
        values[3].contents = TerminalStorageContents::Scalar {
            value: crate::TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            stored_scalar: scalar,
        };
        assert!(stage(&values).is_err());
        staged.publish(&mut execution).unwrap();
        for (index, expected) in [(0, [0, 1, 255]), (1, [128, 7, 9])] {
            let mut place = StructuralRuntimePlace::from(&root);
            place.path.push(StructuralPathSegment::FixedIndex(index));
            let stored = execution.structural_byte_storage.get(&place).unwrap();
            assert_eq!(stored.local_view().unwrap().bytes(), expected);
        }
    }

    #[test]
    fn immutable_contents_keep_qualified_siblings_and_refuse_overlapping_memberships() {
        let record = StructuralTypeId::new(1).unwrap();
        let bytes = StructuralTypeId::new(2).unwrap();
        let marker = StructuralTypeId::new(3).unwrap();
        let field = StructuralFieldId::new(2).unwrap();
        let domain = StructuralDomainId::new(1).unwrap();
        for control in 0..5 {
            let carrier = ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            };
            let mut program = empty_program();
            Arc::get_mut(&mut program)
                .unwrap()
                .fixture_module_mut()
                .types
                .structural_types
                .extend([
                    declaration(
                        record,
                        StructuralTypeShape::Record {
                            fields: vec![
                                StructuralFieldDeclaration {
                                    declaration_identity: Default::default(),
                                    inline_carrier: None,
                                    id: StructuralFieldId::new(1).unwrap(),
                                    identity: TerminalIdentityIndex(100),
                                    relevance: BindingRelevance::Relevant,
                                    field_type: StructuralFieldType::Structural(marker),
                                    storage: None,
                                },
                                StructuralFieldDeclaration {
                                    declaration_identity: Default::default(),
                                    inline_carrier: Some(bytes),
                                    id: field,
                                    identity: TerminalIdentityIndex(200),
                                    relevance: BindingRelevance::Relevant,
                                    field_type: StructuralFieldType::ByteSequence(carrier),
                                    storage: None,
                                },
                            ],
                            storage: StructuralRecordStorage::Packed,
                        },
                    ),
                    declaration(bytes, StructuralTypeShape::ByteSequence(carrier)),
                    declaration(
                        marker,
                        StructuralTypeShape::Record {
                            fields: Vec::new(),
                            storage: StructuralRecordStorage::Packed,
                        },
                    ),
                ]);
            let mut execution = TerminalExecution::start_with_program(
                program,
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            // The parent is an already admitted carrier. Its qualified
            // empty marker is a sibling, not permission established by bytes.
            let mut root = crate::TerminalStructuralValue::minted(44, record, Vec::new());
            root.projected_qualifications
                .push(StructuralPathQualification {
                    path: [StructuralPathSegment::Field(TerminalIdentityIndex(
                        if control == 1 { 200 } else { 100 },
                    ))]
                    .into(),
                    domain,
                });
            if control == 2 {
                root.projected_qualifications[0].path = [].into();
            }
            if control == 3 {
                root.qualifications.push(domain);
            }
            let before = root.clone();
            let mut original: Arc<[u8]> = Arc::from(b"scope".as_slice());
            let values = vec![TerminalBoundaryStorageValue {
                path: vec![Path::Field(if control == 4 {
                    StructuralFieldId::new(999).unwrap()
                } else {
                    field
                })],
                contents: TerminalStorageContents::Bytes(Arc::clone(&original)),
            }];
            let mut staged = ConstructorStorage::new(None);
            let mut cursor = None;
            let result = execution.stage_structural_result_contents(
                PlaceId::new(1).unwrap(),
                &root,
                &values,
                &mut staged,
                &mut cursor,
            );
            assert_eq!(
                result.is_ok(),
                control == 0,
                "control {control}: {result:?}"
            );
            assert_eq!(root, before, "parent memberships are retained");
            if result.is_ok() {
                staged.publish(&mut execution).unwrap();
                Arc::make_mut(&mut original)[0] = b'X';
                let stored = execution
                    .structural_byte_sequence_fields
                    .get(&StructuralByteSequenceRuntimeField {
                        parent: StructuralRuntimePlace::from(&root),
                        namespace: StructuralFieldNamespace::Member,
                        field,
                    })
                    .unwrap();
                assert_eq!(stored.immutable().unwrap().bytes(), b"scope");
            } else {
                assert!(
                    execution
                        .structural_byte_sequence_fields
                        .keys()
                        .next()
                        .is_none()
                );
            }
        }
    }
}
