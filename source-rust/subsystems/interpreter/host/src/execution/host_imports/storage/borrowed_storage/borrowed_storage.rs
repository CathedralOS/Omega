// We join semantic boundary loans to native byte placement (`CapturedStorage`,
// `PointerOutputPlan`) without inventing backing bytes.
//
// `StorageTransfer::Observe` encodes captured values into a byte image and
// verifies that the requested prefix is fully covered by coalesced `[start, end)`
// intervals (no padding, overlap, or unmodeled holes). `StorageTransfer::ReplacePrefix`
// stages writes into private zeroed memory and `stage` decodes each active cell
// only when every byte in its span was either written by the operation or validly
// retained from entry contents, allowing complete case replacement (including
// initially inactive payloads) without publishing unread padding. Homogeneous
// fixed scalar arrays bypass full `NativeCell` expansion through
// `CompactScalarArray`.

// `PointerOutputPlan` is scoped to root-aligned native pointer outputs (either a
// single pointer word or a `(address, codec)` scalar-reference descriptor at
// byte offset 0) and refuses any call where writing that root pointer would
// overlap another active field in the output buffer.

pub(in crate::execution::host_imports) mod geometry;

pub(in crate::execution::host_imports) use super::super::scalar_codec::scalar_extent;
use super::super::scalar_codec::{decode, encode};

use geometry::{NativeCell, NativeCellKind};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, ScalarType};

use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalBoundaryStorageValue, TerminalEffectRejection,
    TerminalStorageContents,
};
use terminal_psi::StructuralAccess;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::execution::host_imports) enum StorageTransfer {
    Observe,
    ReplacePrefix,
}

#[derive(Clone, Copy)]
struct CompactScalarArray {
    length: usize,
    elem_bytes: usize,
    logical_scalar: ScalarType,
    stored_scalar: ScalarType,
}

impl CompactScalarArray {
    fn from_layout(layout: &NativeBorrowedStorageLayout) -> Option<Self> {
        if layout.discriminators().next().is_some() || !layout.opaque_regions().is_empty() {
            return None;
        }
        let [recipe] = layout.fields() else {
            return None;
        };
        if recipe.byte_offset != 0 {
            return None;
        }
        let mut path = layout.field_path(recipe);
        if path.len() != 1 || path.next() != Some(Path::FixedIndex(0)) {
            return None;
        }
        let [rep] = layout.field_repetitions(recipe) else {
            return None;
        };
        if rep.path_position != 0 {
            return None;
        }
        let elem_bytes = scalar_extent(recipe.stored_scalar).ok()?;
        if rep.byte_stride as usize != elem_bytes {
            return None;
        }
        let length = usize::try_from(rep.length).ok()?;
        let extent = length.checked_mul(elem_bytes)?;
        if layout.byte_size as usize != extent {
            return None;
        }
        Some(Self {
            length,
            elem_bytes,
            logical_scalar: recipe.logical_scalar,
            stored_scalar: recipe.stored_scalar,
        })
    }
}

#[derive(Default)]
struct FlatCoordSpans {
    segments: Vec<Path>,
    spans: Vec<(u32, u32)>,
}

impl FlatCoordSpans {
    fn push(&mut self, path: &[Path]) {
        let start =
            u32::try_from(self.segments.len()).expect("FlatCoordSpans segment offset fits in u32");
        let len = u32::try_from(path.len()).expect("FlatCoordSpans segment length fits in u32");
        self.segments.extend_from_slice(path);
        self.spans.push((start, len));
    }

    fn slice(&self, span: (u32, u32)) -> &[Path] {
        let start = span.0 as usize;
        &self.segments[start..start + span.1 as usize]
    }

    fn iter(&self) -> impl Iterator<Item = &[Path]> {
        self.spans.iter().map(|&span| self.slice(span))
    }

    fn sort_spans(&mut self) {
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
            .is_sorted_by(|left, right| span_slice(left) <= span_slice(right))
        {
            self.spans
                .sort_unstable_by(|left, right| span_slice(left).cmp(span_slice(right)));
        }
    }

    fn contains_sorted(&self, target: &[Path]) -> bool {
        let Some(&first) = self.spans.first() else {
            return false;
        };
        match self.slice(first).cmp(target) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Greater => return false,
            std::cmp::Ordering::Less => {}
        }
        let last_index = self.spans.len() - 1;
        if last_index == 0 {
            return false;
        }
        match self.slice(self.spans[last_index]).cmp(target) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Greater => {}
        }
        if last_index <= 1 {
            return false;
        }
        self.spans[1..last_index]
            .binary_search_by(|&span| self.slice(span).cmp(target))
            .is_ok()
    }
}

pub(in crate::execution::host_imports) struct CapturedStorage<'layout> {
    pub bytes: Vec<u8>,
    covered: Vec<(usize, usize)>, // Sorted, coalesced [start, end) byte intervals populated at capture time.
    cells: Vec<NativeCell<'layout>>,
    layout: Option<&'layout NativeBorrowedStorageLayout>,
    compact_array: Option<CompactScalarArray>, // Fast-path descriptor for homogeneous scalar arrays; skips NativeCell expansion.
    captured_paths: FlatCoordSpans, // Sorted CSR path spans present at capture, checked by byte_path_at.
    primitive_byte_root: bool,
}

pub(in crate::execution::host_imports) struct PointerOutputPlan {
    selected: Vec<Path>, // Canonical path of the offset-0 reference field that must be active on call.
    overlaps: FlatCoordSpans, // Fields/opaque regions intersecting [0, pointer_bytes) that must stay inactive.
}

impl PointerOutputPlan {
    pub fn prepare(
        program: &terminal_interpreter::TerminalProgram,
        layout: &NativeBorrowedStorageLayout,
        declared_path: &[terminal_psi::StructuralPathSegment],
        pointer_bytes: usize,
    ) -> Result<Self, TerminalEffectRejection> {
        if !pointer_bytes.is_power_of_two()
            || !layout.alignment.is_power_of_two()
            || usize::from(layout.alignment) < pointer_bytes
            || usize::try_from(layout.byte_size).map_err(|_| invalid_operands())? < pointer_bytes
        {
            return Err(TerminalEffectRejection::new(
                "native pointer output root has incompatible extent or alignment",
            ));
        }
        let sorted_types = crate::execution::host_imports::SortedStructuralTypes(
            &program.module().types.structural_types,
        );
        let tip = terminal_semantics::runtime_structural_path_tip(
            sorted_types,
            layout.structural_type,
            declared_path,
        )
        .ok_or_else(invalid_operands)?;
        let terminal_psi::StructuralTypeShape::Reference { referent, .. } = tip.shape else {
            return Err(invalid_operands());
        };
        let descriptor_bytes = match program.structural_type(referent).map(|row| &row.shape) {
            Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar)) => {
                runtime_abi::ScalarStorageCodec::from_scalar(*scalar)
                    .ok_or_else(invalid_operands)?;
                let lanes = runtime_abi::ScalarReferenceLayout::NATIVE;
                if usize::try_from(lanes.address_byte_size).ok() != Some(pointer_bytes)
                    || lanes.address_byte_offset != 0
                    || lanes.codec_byte_offset != lanes.address_byte_size
                    || lanes.codec_byte_offset.checked_add(lanes.codec_byte_size)
                        != Some(lanes.byte_size)
                    || layout.alignment < lanes.alignment
                {
                    return Err(invalid_operands());
                }
                usize::try_from(lanes.byte_size).map_err(|_| invalid_operands())?
            }
            Some(_) => pointer_bytes,
            None => return Err(invalid_operands()),
        };
        if usize::try_from(layout.byte_size).map_err(|_| invalid_operands())? < descriptor_bytes {
            return Err(TerminalEffectRejection::new(
                "native pointer output root has incompatible extent or alignment",
            ));
        }
        let mut selected = None;
        let mut overlaps = FlatCoordSpans::default();
        for cell in geometry::expand(layout)? {
            if cell.byte_offset < descriptor_bytes && cell.byte_size()? != 0 {
                overlaps.push(&cell.path);
            }
        }
        for region in layout.opaque_regions() {
            geometry::expand_coordinates(
                layout.opaque_region_path(region).collect(),
                usize::try_from(region.byte_offset).map_err(|_| invalid_operands())?,
                layout.opaque_region_repetitions(region),
                &mut |path, byte_offset| {
                    let storage = terminal_semantics::canonical_structural_storage_path(
                        sorted_types,
                        layout.structural_type,
                        &path,
                    )
                    .ok_or_else(invalid_operands)?;
                    if storage == declared_path {
                        if byte_offset != 0
                            || usize::try_from(region.byte_size).map_err(|_| invalid_operands())?
                                != descriptor_bytes
                            || selected.replace(path).is_some()
                        {
                            return Err(TerminalEffectRejection::new(
                                "declared reference output has incompatible native address/codec lanes",
                            ));
                        }
                    } else if byte_offset < descriptor_bytes && region.byte_size != 0 {
                        overlaps.push(&path);
                    }
                    Ok(())
                },
            )?;
        }
        let selected = selected.ok_or_else(|| {
            TerminalEffectRejection::new(
                "declared reference output has no exact native pointer region",
            )
        })?;
        Ok(Self { selected, overlaps })
    }

    pub fn validate(
        &self,
        buffer: &terminal_interpreter::TerminalBoundaryStructuralBuffer,
    ) -> Result<(), TerminalEffectRejection> {
        if !geometry::is_active(&self.selected, buffer.values())? {
            return Err(TerminalEffectRejection::new(
                "native pointer output selects an inactive reference field",
            ));
        }
        for path in self.overlaps.iter() {
            if geometry::is_active(path, buffer.values())? {
                return Err(TerminalEffectRejection::new(
                    "native root pointer write overlaps other active output storage",
                ));
            }
        }
        Ok(())
    }
}

fn invalid_operands() -> TerminalEffectRejection {
    TerminalEffectRejection::new(
        "borrowed native storage differs from its captured semantic layout",
    )
}

impl<'layout> CapturedStorage<'layout> {
    pub fn capture(
        expected_argument_index: usize,
        buffers: &[TerminalBoundaryStorageBuffer],
        access: StructuralAccess,
        layout: Option<&'layout NativeBorrowedStorageLayout>,
        byte_count: usize,
        transfer: StorageTransfer,
    ) -> Result<Self, TerminalEffectRejection> {
        let [buffer] = buffers else {
            return Err(invalid_operands());
        };
        let compact_array = layout.and_then(CompactScalarArray::from_layout);
        if let Some(array_spec) = compact_array {
            let TerminalBoundaryStorageBuffer::Structural(buffer) = buffer else {
                return Err(invalid_operands());
            };
            let Some(layout_ref) = layout else {
                return Err(invalid_operands());
            };
            if layout_ref.structural_type != buffer.structural_type()
                || buffer.argument_index() != expected_argument_index
                || buffer.access() != access
                || (transfer == StorageTransfer::ReplacePrefix
                    && access != StructuralAccess::MutableBorrow)
            {
                return Err(invalid_operands());
            }
            let native_extent = layout_ref.byte_size as usize;
            if byte_count > native_extent {
                return Err(TerminalEffectRejection::new(
                    "descriptor byte count exceeds the exact borrowed storage extent",
                ));
            }
            let values = buffer.values();
            let mut bytes = vec![0u8; native_extent.max(byte_count)];
            let mut covered: Vec<(usize, usize)> = Vec::with_capacity(values.len());
            for value in values {
                let [Path::FixedIndex(raw_index)] = value.path.as_slice() else {
                    return Err(invalid_operands());
                };
                let index = usize::try_from(*raw_index).map_err(|_| invalid_operands())?;
                if index >= array_spec.length {
                    return Err(invalid_operands());
                }
                let TerminalStorageContents::Scalar {
                    value: ref scalar,
                    stored_scalar,
                } = value.contents
                else {
                    return Err(invalid_operands());
                };
                if stored_scalar != array_spec.stored_scalar
                    || scalar.scalar_type() != array_spec.logical_scalar
                {
                    return Err(invalid_operands());
                }
                let offset = index * array_spec.elem_bytes;
                let end = offset + array_spec.elem_bytes;
                let raw = encode(scalar.clone(), stored_scalar)?;
                bytes[offset..end].copy_from_slice(&raw[..array_spec.elem_bytes]);
                covered.push((offset, end));
            }
            if !covered.is_sorted() {
                covered.sort_unstable();
            }
            if covered.windows(2).any(|pair| pair[1].0 < pair[0].1) {
                return Err(invalid_operands());
            }
            coalesce_intervals(&mut covered);
            if transfer == StorageTransfer::Observe
                && !covered_range_coalesced(&covered, 0, byte_count)
            {
                return Err(TerminalEffectRejection::new(
                    "borrowed storage has padding, overlap or unmodeled bytes",
                ));
            }
            return Ok(Self {
                bytes,
                covered,
                cells: Vec::new(),
                layout,
                compact_array: Some(array_spec),
                captured_paths: FlatCoordSpans::default(),
                primitive_byte_root: false,
            });
        }
        let mut cells = match layout {
            Some(layout) => geometry::expand(layout)?,
            None => Vec::new(),
        };
        if cells.len() > 1 && !cells.is_sorted_by(|left, right| left.path <= right.path) {
            cells.sort_unstable_by(|left, right| left.path.cmp(&right.path));
        }
        if cells.windows(2).any(|pair| pair[0].path == pair[1].path) {
            return Err(invalid_operands());
        }
        let single_scalar_value;
        let (argument_index, actual_access, values): (
            usize,
            StructuralAccess,
            &[TerminalBoundaryStorageValue],
        ) = match buffer {
            TerminalBoundaryStorageBuffer::Scalar(buffer) if layout.is_none() => {
                single_scalar_value = [TerminalBoundaryStorageValue {
                    path: buffer.field_path().to_vec(),
                    contents: TerminalStorageContents::Scalar {
                        value: buffer.value(),
                        stored_scalar: buffer.storage_scalar_type(),
                    },
                }];
                (
                    buffer.argument_index(),
                    buffer.access(),
                    &single_scalar_value,
                )
            }
            TerminalBoundaryStorageBuffer::Structural(buffer)
                if layout
                    .is_some_and(|layout| layout.structural_type == buffer.structural_type()) =>
            {
                (buffer.argument_index(), buffer.access(), buffer.values())
            }
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => return Err(invalid_operands()),
        };
        if argument_index != expected_argument_index
            || actual_access != access
            || (transfer == StorageTransfer::ReplacePrefix
                && access != StructuralAccess::MutableBorrow)
        {
            return Err(invalid_operands());
        }
        let primitive_byte_root = layout.is_none()
            && values.len() == 1
            && values[0].path.is_empty()
            && matches!(
                &values[0].contents,
                TerminalStorageContents::Scalar {
                    value,
                    stored_scalar: ScalarType::Integer(word),
                } if value.scalar_type() == ScalarType::Integer(*word)
                    && word.bits() == Some(8)
                    && !word.is_address()
            );
        let values_sorted = values.windows(2).all(|pair| pair[0].path < pair[1].path);
        let mut remaining_cells = cells.as_slice();
        let mut encoded = Vec::with_capacity(values.len());
        for value in values {
            let (offset, bytes) = if let Some(layout) = layout {
                let cell = if values_sorted {
                    advance_sorted_cell_by_path(&mut remaining_cells, &value.path)
                        .ok_or_else(invalid_operands)?
                } else {
                    find_sorted_cell_by_path(&cells, &value.path).ok_or_else(invalid_operands)?
                };
                (
                    cell.byte_offset,
                    cell.encode(layout, value.contents.clone())?,
                )
            } else {
                if values.len() != 1 || !value.path.is_empty() {
                    return Err(invalid_operands());
                }
                let TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                } = value.contents.clone()
                else {
                    return Err(invalid_operands());
                };
                (
                    0,
                    encode(value, stored_scalar)?[..scalar_extent(stored_scalar)?].to_vec(),
                )
            };
            encoded.push((offset, bytes));
        }
        if !encoded.is_sorted_by_key(|(offset, _)| *offset) {
            encoded.sort_unstable_by_key(|(offset, _)| *offset);
        }
        let mut covered = Vec::with_capacity(encoded.len());
        let mut previous_end = 0;
        for (offset, bytes) in &encoded {
            let end = offset
                .checked_add(bytes.len())
                .ok_or_else(invalid_operands)?;
            if *offset < previous_end
                || layout.is_some_and(|layout| end > layout.byte_size as usize)
            {
                return Err(invalid_operands());
            }
            covered.push((*offset, end));
            previous_end = end;
        }
        coalesce_intervals(&mut covered);
        let native_extent = layout.map_or(previous_end, |layout| layout.byte_size as usize);
        if byte_count > native_extent {
            return Err(TerminalEffectRejection::new(
                "descriptor byte count exceeds the exact borrowed storage extent",
            ));
        }
        if transfer == StorageTransfer::Observe && !covered_range_coalesced(&covered, 0, byte_count)
        {
            return Err(TerminalEffectRejection::new(
                "borrowed storage has padding, overlap or unmodeled bytes",
            ));
        }
        if transfer == StorageTransfer::ReplacePrefix {
            let mut possible = match layout {
                Some(layout) => geometry::input_coverage(layout, values, &cells, byte_count)?,
                None => covered.clone(),
            };
            if !possible.is_sorted() {
                possible.sort_unstable();
            }
            if !covered_range(&possible, 0, byte_count) {
                return Err(TerminalEffectRejection::new(
                    "input accesses padding or bytes without a scalar or discriminator recipe",
                ));
            }
        }
        let mut bytes = vec![0; previous_end.max(byte_count)];
        for (offset, encoded) in encoded {
            bytes[offset..offset + encoded.len()].copy_from_slice(&encoded);
        }
        Ok(Self {
            bytes,
            covered,
            cells,
            layout,
            compact_array: None,
            primitive_byte_root,
            captured_paths: {
                let mut paths = FlatCoordSpans::default();
                for value in values {
                    paths.push(&value.path);
                }
                if !values_sorted {
                    paths.sort_spans();
                }
                paths
            },
        })
    }

    pub fn terminated_prefix(&self) -> Result<&[u8], TerminalEffectRejection> {
        let end = self
            .bytes
            .iter()
            .position(|byte| *byte == 0)
            .ok_or_else(|| {
                TerminalEffectRejection::new("native text input has no captured NUL terminator")
            })?
            .checked_add(1)
            .ok_or_else(invalid_operands)?;
        if !covered_range_coalesced(&self.covered, 0, end) {
            return Err(TerminalEffectRejection::new(
                "native text input crosses unmodeled or uninitialized bytes",
            ));
        }
        Ok(&self.bytes[..end])
    }

    pub fn byte_path_at(&self, offset: usize) -> Result<Vec<Path>, TerminalEffectRejection> {
        if self.primitive_byte_root && offset == 0 {
            return Ok(Vec::new());
        }
        if let Some(array_spec) = self.compact_array {
            if array_spec.elem_bytes == 1
                && array_spec.logical_scalar == array_spec.stored_scalar
                && matches!(array_spec.logical_scalar, ScalarType::Integer(word) if word.bits() == Some(8) && !word.is_address())
                && offset < array_spec.length
                && covered_range_coalesced(&self.covered, offset, offset + 1)
            {
                return Ok(vec![Path::FixedIndex(offset as u64)]);
            }
            return Err(invalid_operands());
        }
        let mut matches = self.cells.iter().filter(|cell| {
            cell.byte_offset == offset
                && self.captured_paths.contains_sorted(&cell.path)
                && matches!(cell.kind, NativeCellKind::Scalar(field)
                    if matches!(field.logical_scalar, ScalarType::Integer(word) if word.bits() == Some(8) && !word.is_address())
                    && field.stored_scalar == field.logical_scalar)
        });
        let path = matches.next().ok_or_else(invalid_operands)?.path.clone();
        if matches.next().is_some() {
            return Err(invalid_operands());
        }
        Ok(path)
    }

    pub fn stage(
        &self,
        buffers: &mut [TerminalBoundaryStorageBuffer],
        written: usize,
    ) -> Result<(), TerminalEffectRejection> {
        if written > self.bytes.len() {
            return Err(invalid_operands());
        }
        let [buffer] = buffers else {
            return Err(invalid_operands());
        };
        if let TerminalBoundaryStorageBuffer::Scalar(buffer) = buffer {
            let size = scalar_extent(buffer.storage_scalar_type())?;
            if !covered_range_coalesced_with_prefix(&self.covered, written, 0, size) {
                return Err(invalid_operands());
            }
            return buffer.replace(decode(
                &self.bytes[..size],
                buffer.storage_scalar_type(),
                buffer.value().scalar_type(),
            )?);
        }
        let TerminalBoundaryStorageBuffer::Structural(buffer) = buffer else {
            return Err(invalid_operands());
        };
        if let Some(array_spec) = self.compact_array {
            let total_bytes = array_spec.length * array_spec.elem_bytes;
            if !covered_range_coalesced_with_prefix(&self.covered, written, 0, total_bytes) {
                return Err(TerminalEffectRejection::new(
                    "new active case has bytes neither supplied nor validly retained",
                ));
            }
            let mut values = Vec::with_capacity(array_spec.length);
            for index in 0..array_spec.length {
                let offset = index * array_spec.elem_bytes;
                let end = offset + array_spec.elem_bytes;
                values.push(TerminalBoundaryStorageValue {
                    path: vec![Path::FixedIndex(index as u64)],
                    contents: TerminalStorageContents::Scalar {
                        value: decode(
                            self.bytes.get(offset..end).ok_or_else(invalid_operands)?,
                            array_spec.stored_scalar,
                            array_spec.logical_scalar,
                        )?,
                        stored_scalar: array_spec.stored_scalar,
                    },
                });
            }
            return buffer.replace(values);
        }
        let layout = self.layout.ok_or_else(invalid_operands)?;
        let mut values: Vec<TerminalBoundaryStorageValue> = Vec::with_capacity(self.cells.len());
        for cell in &self.cells {
            if !geometry::is_active(&cell.path, &values)? {
                continue;
            }
            let size = cell.byte_size()?;
            let end = cell
                .byte_offset
                .checked_add(size)
                .ok_or_else(invalid_operands)?;
            if !covered_range_coalesced_with_prefix(&self.covered, written, cell.byte_offset, end) {
                return Err(TerminalEffectRejection::new(
                    "new active case has bytes neither supplied nor validly retained",
                ));
            }
            let contents = match cell.kind {
                NativeCellKind::Scalar(field) => TerminalStorageContents::Scalar {
                    value: decode(
                        self.bytes
                            .get(cell.byte_offset..end)
                            .ok_or_else(invalid_operands)?,
                        field.stored_scalar,
                        field.logical_scalar,
                    )?,
                    stored_scalar: field.stored_scalar,
                },
                NativeCellKind::Case(discriminator) => {
                    let mut encoded = [0; 8];
                    encoded[..size].copy_from_slice(
                        self.bytes
                            .get(cell.byte_offset..end)
                            .ok_or_else(invalid_operands)?,
                    );
                    let tag = u64::from_le_bytes(encoded);
                    let mut matches = layout
                        .discriminator_cases(discriminator)
                        .filter(|mapping| mapping.native_tag == tag);
                    let (Some(case), None) = (matches.next(), matches.next()) else {
                        return Err(TerminalEffectRejection::new(
                            "native discriminator does not uniquely name a declared case",
                        ));
                    };
                    TerminalStorageContents::Case(case.case)
                }
            };
            values.push(TerminalBoundaryStorageValue {
                path: cell.path.clone(),
                contents,
            });
        }
        buffer.replace(values)
    }
}

fn coalesce_intervals(intervals: &mut Vec<(usize, usize)>) {
    if intervals.len() <= 1 {
        return;
    }
    let mut write = 0;
    for read in 1..intervals.len() {
        let (start, end) = intervals[read];
        if start <= intervals[write].1 {
            intervals[write].1 = intervals[write].1.max(end);
        } else {
            write += 1;
            intervals[write] = (start, end);
        }
    }
    intervals.truncate(write + 1);
}

fn find_sorted_cell_by_path<'cell, 'layout>(
    cells: &'cell [NativeCell<'layout>],
    target_path: &[Path],
) -> Option<&'cell NativeCell<'layout>> {
    let first = cells.first()?;
    match first.path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => return Some(first),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = cells.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &cells[last_index];
    match last.path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => return Some(last),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    cells[1..last_index]
        .binary_search_by(|cell| cell.path.as_slice().cmp(target_path))
        .ok()
        .map(|offset| &cells[offset + 1])
}

fn advance_sorted_cell_by_path<'cell, 'layout>(
    remaining: &mut &'cell [NativeCell<'layout>],
    target_path: &[Path],
) -> Option<&'cell NativeCell<'layout>> {
    let (first, tail) = remaining.split_first()?;
    match first.path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => {
            *remaining = tail;
            return Some(first);
        }
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = tail.len().checked_sub(1)?;
    let last = &tail[last_index];
    match last.path.as_slice().cmp(target_path) {
        std::cmp::Ordering::Equal => {
            *remaining = &[];
            return Some(last);
        }
        std::cmp::Ordering::Less => {
            *remaining = &[];
            return None;
        }
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        *remaining = tail;
        return None;
    }
    let skip_count = tail[..last_index].partition_point(|cell| cell.path.as_slice() < target_path);
    *remaining = &tail[skip_count..];
    if let Some((hit, rest)) = remaining.split_first()
        && hit.path.as_slice() == target_path
    {
        *remaining = rest;
        Some(hit)
    } else {
        None
    }
}

fn covered_range_coalesced(covered: &[(usize, usize)], start: usize, end: usize) -> bool {
    if start >= end {
        return true;
    }
    let Some(&(first_begin, first_limit)) = covered.first() else {
        return false;
    };
    if start < first_limit {
        return first_begin <= start && end <= first_limit;
    }
    let last_index = covered.len() - 1;
    if last_index == 0 {
        return false;
    }
    let (last_begin, last_limit) = covered[last_index];
    if start >= last_limit {
        return false;
    }
    if start >= last_begin {
        return end <= last_limit;
    }
    if last_index <= 1 {
        return false;
    }
    let candidate_index = 1 + covered[1..last_index].partition_point(|&(_, limit)| limit <= start);
    covered
        .get(candidate_index)
        .is_some_and(|&(begin, limit)| begin <= start && end <= limit)
}

fn covered_range_coalesced_with_prefix(
    covered: &[(usize, usize)],
    written_prefix: usize,
    start: usize,
    end: usize,
) -> bool {
    let uncovered_start = start.max(written_prefix);
    uncovered_start >= end || covered_range_coalesced(covered, uncovered_start, end)
}

fn covered_range(covered: &[(usize, usize)], start: usize, end: usize) -> bool {
    let mut frontier = start;
    for &(begin, limit) in covered {
        if begin > frontier {
            break;
        }
        frontier = frontier.max(limit);
        if frontier >= end {
            return true;
        }
    }
    frontier >= end
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coalesced_range_coverage_matches_linear_scan_across_gaps_and_boundaries() {
        let mut intervals = vec![(0, 4), (4, 8), (6, 12), (16, 24), (24, 32)];
        coalesce_intervals(&mut intervals);
        assert_eq!(intervals, vec![(0, 12), (16, 32)]);
        for start in 0..=36 {
            for end in start..=36 {
                assert_eq!(
                    covered_range_coalesced(&intervals, start, end),
                    covered_range(&intervals, start, end),
                    "mismatch for [{start}, {end})"
                );
            }
        }
    }
}
