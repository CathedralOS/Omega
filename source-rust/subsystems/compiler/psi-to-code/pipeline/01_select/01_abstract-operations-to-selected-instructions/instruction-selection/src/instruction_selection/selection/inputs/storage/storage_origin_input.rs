// Traces descriptor copies, subslices, field stores, calls, and block-parameter
// joins backward to resolve backing storage origins for scalar foreign exports
// and returned-view memory accesses.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::reference_input::{establishment, root_type};
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    descriptor_source_geometry, primitive_read_geometry, projected_scalar_codec,
    reference_formation_geometry, reference_formation_geometry_at, reference_source_geometry,
    runtime_indices_match, storage_address_geometry, storage_address_geometry_at,
};
use legalized_operations::{LegalizedScalarInstructionKind as I, LegalizedScalarTerminator as T};
use selected_instructions::{
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole as R,
};
use semantic_vocabulary::{OperationId, PlaceId, StructuralPlaceKind};

struct SourceGeometry<'a, 'b> {
    function: &'a crate::instruction_selection::native_geometry::NativeFunction<'b>,
    selected_types: Vec<(
        (
            semantic_vocabulary::StructuralTypeId,
            Vec<terminal_psi::StructuralPathSegment>,
        ),
        semantic_vocabulary::StructuralTypeId,
    )>, // Sorted cache of `(root, prefix) -> selected` to avoid repeating prefix projections.
    instructions_by_op: Vec<(
        OperationId,
        &'a legalized_operations::LegalizedScalarInstruction,
    )>, // Sorted by `OperationId` for O(log N) producer lookup.
    stores_by_place: Vec<(
        PlaceId,
        &'a legalized_operations::LegalizedScalarInstruction,
    )>, // Sorted by destination `PlaceId` for contiguous partition-point scans in `stored_sources`.
}

impl<'a, 'b> SourceGeometry<'a, 'b> {
    fn new(
        function: &'a crate::instruction_selection::native_geometry::NativeFunction<'b>,
    ) -> Self {
        let mut instructions_by_op = Vec::new();
        let mut stores_by_place = Vec::new();
        for row in function.instructions() {
            instructions_by_op.push((row.operation, row));
            match &row.kind {
                I::StoreStructuralField { destination, .. } => {
                    stores_by_place.push((destination.place(), row));
                }
                I::StructuralByteViewFieldStore { destination, .. } => {
                    stores_by_place.push((destination.place, row));
                }
                I::InstallStaticInterrupt { .. }
                | I::StaticInterrupt { .. }
                | I::AccessLifecycle { .. }
                | I::EstablishActivationClaim { .. }
                | I::ReleaseActivationClaim { .. }
                | I::SplitActivationClaim { .. }
                | I::MergeActivationClaim { .. }
                | I::CoreResidentStore { .. }
                | I::CoreResidentLoad { .. }
                | I::CoreResidentProject { .. }
                | I::EstablishNativeCodeLayout { .. }
                | I::ProgramImageAddress { .. }
                | I::MachineAddress { .. }
                | I::ObserveStorageLocation { .. }
                | I::ActivateTaskRegister { .. }
                | I::ReloadSegmentDescriptors { .. }
                | I::ReadSegmentSelector { .. }
                | I::ReadTaskRegister { .. }
                | I::GlobalDescriptorTable { .. }
                | I::FxState { .. }
                | I::RegisterAccess { .. }
                | I::PortWrite { .. }
                | I::AccessorScalarAccess { .. }
                | I::AtomicFence { .. }
                | I::SelectMachine { .. }
                | I::FloatResultPolicy { .. }
                | I::AtomicAccess { .. }
                | I::IeeeFloatCompare { .. }
                | I::IeeeFloatClassify { .. }
                | I::NearestIeeeFloatArithmetic { .. }
                | I::EstablishByteSequenceConcatenation { .. }
                | I::PackedIntegerUnary { .. }
                | I::PackedIntegerBinary { .. }
                | I::PackedFloatUnary { .. }
                | I::PackedFloatBinary { .. }
                | I::PackedIntegerTernary { .. }
                | I::PackedFloatTernary { .. }
                | I::EstablishStructuralArray { .. }
                | I::EstablishScalarArray { .. }
                | I::EstablishRecord { .. }
                | I::EstablishZeroedStructural { .. }
                | I::EstablishStructuralLocal { .. }
                | I::EstablishCase { .. }
                | I::EstablishAccessReference { .. }
                | I::ElementViewFixedArray { .. }
                | I::BorrowAt { .. }
                | I::UpgradeMutability { .. }
                | I::EstablishReference { .. }
                | I::ReleaseReference { .. }
                | I::EstablishPrimitiveLocal { .. }
                | I::PrimitiveLocalStore { .. }
                | I::PrimitiveScalarRead { .. }
                | I::StructuralScalarFieldRead { .. }
                | I::StructuralByteSequenceFieldRead { .. }
                | I::StructuralByteSequenceFieldLength { .. }
                | I::ByteSequenceStore { .. }
                | I::StructuralByteSequenceFieldStore { .. }
                | I::StructuralByteSequenceFieldByteStore { .. }
                | I::StructuralCaseMembership { .. }
                | I::StructuralLeafCopy { .. }
                | I::DecomposeStructuralValue { .. }
                | I::EstablishTrivialAffineLocal { .. }
                | I::WriteOnlyPrimitiveStore { .. }
                | I::HostedWriteByteI32 { .. }
                | I::AlphaConsoleReadByte { .. }
                | I::AlphaConsoleWriteByte { .. }
                | I::StructuralScalarFieldStore { .. }
                | I::EstablishByteSequenceLiteral { .. }
                | I::ByteSequenceSubslice { .. }
                | I::ByteSequenceWrite { .. }
                | I::ByteSequenceRead { .. }
                | I::ByteSequenceLength { .. }
                | I::ByteSequencePredicate { .. }
                | I::ByteSequenceEqual { .. }
                | I::EstablishElementView { .. }
                | I::ElementViewWrite { .. }
                | I::ElementViewSubslice { .. }
                | I::ElementViewRead { .. }
                | I::ElementViewLength { .. }
                | I::Constant(_)
                | I::BooleanNot { .. }
                | I::IntegerWiden { .. }
                | I::ScalarRepresentationView { .. }
                | I::IntegerExactCast { .. }
                | I::Call(_)
                | I::BoundarySettlement(_)
                | I::NormalizedForeignCall(_)
                | I::SaturatingBinary { .. }
                | I::TrappingBinary { .. }
                | I::TrappingConvert { .. }
                | I::WrappingRemainder { .. }
                | I::WrappingDivide { .. }
                | I::WrappingAdd { .. }
                | I::WrappingSubtract { .. }
                | I::WrappingMultiply { .. }
                | I::WrappingShiftLeft { .. }
                | I::WrappingShiftRight { .. }
                | I::ExactShiftLeft { .. }
                | I::ExactShiftRight { .. }
                | I::ExactBinary { .. }
                | I::BitwiseAnd { .. }
                | I::BitwiseOr { .. }
                | I::BitwiseXor { .. }
                | I::BitwiseNot { .. }
                | I::BitOp { .. }
                | I::Compare { .. } => {}
            }
        }
        if !instructions_by_op.is_sorted_by_key(|(operation, _)| *operation) {
            instructions_by_op.sort_unstable_by_key(|(operation, _)| *operation);
        }
        if !stores_by_place.is_sorted_by_key(|(place, _)| *place) {
            stores_by_place.sort_by_key(|(place, _)| *place);
        }
        Self {
            function,
            selected_types: Vec::new(),
            instructions_by_op,
            stores_by_place,
        }
    }

    #[inline]
    fn instruction(
        &self,
        operation: OperationId,
    ) -> Option<&'a legalized_operations::LegalizedScalarInstruction> {
        let slot = self
            .instructions_by_op
            .binary_search_by_key(&operation, |(operation_id, _)| *operation_id)
            .ok()?;
        Some(self.instructions_by_op[slot].1)
    }
}

const ORIGIN_FLAG_REACHED: u8 = 1 << 0;
const ORIGIN_FLAG_STORAGE: u8 = 1 << 1;
const ORIGIN_FLAG_UNKNOWN_STORAGE: u8 = 1 << 2;
const ORIGIN_FLAG_SEEN: u8 = 1 << 3;

struct OriginNode {
    coordinate: terminal_psi::StructuralArgument,
    flags: u8,
    scalar_width: Option<u32>,
}

#[derive(Default)]
struct OriginInventory {
    nodes: Vec<OriginNode>, // Deduplicated by `same_descriptor_coordinate`; index is the dense node ID.
    dependencies: Vec<(u32, u32, bool)>, // `(parent, child, is_scalar_width_edge)`; width edges terminate scalar-origin DFS.
    active: Vec<u32>,                    // DFS recursion stack of currently open node IDs.
}

impl OriginInventory {
    fn enter(
        &mut self,
        coordinate: &terminal_psi::StructuralArgument,
    ) -> Result<bool, SelectedInstructionError> {
        let previous = self.nodes.iter().position(|previous| {
            terminal_semantics::same_descriptor_coordinate(&previous.coordinate, coordinate)
        });
        let index = u32::try_from(previous.unwrap_or(self.nodes.len()))
            .map_err(|_| SelectedInstructionError::custody())?;
        if let Some(&parent) = self.active.last() {
            self.dependencies.push((parent, index, false));
        }
        if previous.is_some() {
            return Ok(false);
        }
        self.nodes.push(OriginNode {
            coordinate: coordinate.clone(),
            flags: 0,
            scalar_width: None,
        });
        self.active.push(index);
        Ok(true)
    }

    fn origin(&mut self) {
        if let Some(&index) = self.active.last() {
            self.nodes[index as usize].flags |= ORIGIN_FLAG_REACHED | ORIGIN_FLAG_STORAGE;
        }
    }

    fn returned_origin(&mut self, complete: bool) {
        if let Some(&index) = self.active.last() {
            let node = &mut self.nodes[index as usize];
            node.flags |= ORIGIN_FLAG_REACHED;
            if !complete {
                node.flags |= ORIGIN_FLAG_UNKNOWN_STORAGE;
            }
        }
    }

    fn record_scalar_width(&mut self, node: u32, width: u32) {
        let slot = &mut self.nodes[node as usize].scalar_width;
        if slot.is_none() {
            *slot = Some(width);
        }
    }

    fn leave(&mut self) {
        self.active.pop();
    }

    fn validate(&self) -> Result<(), SelectedInstructionError> {
        let node_count = self.nodes.len();
        if node_count == 0 {
            return Ok(());
        }
        if node_count == 1 {
            return if (self.nodes[0].flags & ORIGIN_FLAG_REACHED) != 0 {
                Ok(())
            } else {
                Err(SelectedInstructionError::custody())
            };
        }
        let mut reached = vec![false; node_count];
        let mut worklist: Vec<u32> = Vec::with_capacity(node_count);
        for (slot, node) in self.nodes.iter().enumerate() {
            if (node.flags & ORIGIN_FLAG_REACHED) != 0 {
                reached[slot] = true;
                worklist.push(slot as u32);
            }
        }
        if !self.dependencies.is_empty() && !worklist.is_empty() {
            // Reverse CSR (`child -> parents`) for O(V + E) backward reachability.
            let mut rev_cursors = vec![0u32; node_count];
            for &(_, child, _) in &self.dependencies {
                let slot = &mut rev_cursors[child as usize];
                *slot = slot
                    .checked_add(1)
                    .ok_or_else(SelectedInstructionError::custody)?;
            }
            let mut rev_offsets = Vec::with_capacity(node_count + 1);
            let mut running = 0u32;
            rev_offsets.push(0);
            for slot in &mut rev_cursors {
                let count = *slot;
                *slot = running;
                running = running
                    .checked_add(count)
                    .ok_or_else(SelectedInstructionError::custody)?;
                rev_offsets.push(running);
            }
            let mut rev_parents = vec![0u32; running as usize];
            for &(parent, child, _) in &self.dependencies {
                let write_pos = rev_cursors[child as usize];
                rev_parents[write_pos as usize] = parent;
                rev_cursors[child as usize] = write_pos + 1;
            }
            while let Some(child) = worklist.pop() {
                let child_index = child as usize;
                let range =
                    rev_offsets[child_index] as usize..rev_offsets[child_index + 1] as usize;
                for &parent in &rev_parents[range] {
                    let parent_index = parent as usize;
                    if !reached[parent_index] {
                        reached[parent_index] = true;
                        worklist.push(parent);
                    }
                }
            }
        }
        if reached.iter().all(|reached| *reached) {
            Ok(())
        } else {
            Err(SelectedInstructionError::custody())
        }
    }
}

pub(crate) enum ScalarStorageOrigin {
    Width(u32), // Statically known backing byte width from a canonical scalar codec.
    Source(terminal_psi::StructuralArgument), // Concrete backing storage coordinate to inspect further.
}

pub(crate) fn scalar_storage_origins(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    coordinate: &terminal_psi::StructuralArgument,
) -> Result<Option<Vec<ScalarStorageOrigin>>, SelectedInstructionError> {
    let mut geometry = SourceGeometry::new(function);
    let mut inventory = OriginInventory::default();
    collect_calls(&mut geometry, coordinate, &mut inventory, &mut Vec::new())?;
    inventory.validate()?;
    let node_count = inventory.nodes.len();
    if node_count == 0 {
        return Ok(None);
    }

    // Forward non-width dependency CSR for O(V + E) DFS over packed node metadata.
    let mut fwd_cursors = vec![0u32; node_count];
    for &(parent, _, is_scalar_width_edge) in &inventory.dependencies {
        if is_scalar_width_edge {
            continue;
        }
        let slot = &mut fwd_cursors[parent as usize];
        *slot = slot
            .checked_add(1)
            .ok_or_else(SelectedInstructionError::custody)?;
    }
    let mut fwd_offsets = Vec::with_capacity(node_count + 1);
    let mut running = 0u32;
    fwd_offsets.push(0);
    for slot in &mut fwd_cursors {
        let count = *slot;
        *slot = running;
        running = running
            .checked_add(count)
            .ok_or_else(SelectedInstructionError::custody)?;
        fwd_offsets.push(running);
    }
    let mut fwd_children = vec![0u32; running as usize];
    for &(parent, child, is_scalar_width_edge) in &inventory.dependencies {
        if is_scalar_width_edge {
            continue;
        }
        let write_pos = fwd_cursors[parent as usize];
        fwd_children[write_pos as usize] = child;
        fwd_cursors[parent as usize] = write_pos + 1;
    }

    let mut pending = vec![0u32];
    let mut origins = Vec::new();
    while let Some(node) = pending.pop() {
        let index = node as usize;
        let entry = &mut inventory.nodes[index];
        if (entry.flags & ORIGIN_FLAG_SEEN) != 0 {
            continue;
        }
        entry.flags |= ORIGIN_FLAG_SEEN;
        if let Some(width) = entry.scalar_width {
            origins.push(ScalarStorageOrigin::Width(width));
        }
        if (entry.flags & ORIGIN_FLAG_UNKNOWN_STORAGE) != 0 {
            return Ok(None);
        }
        if (entry.flags & ORIGIN_FLAG_STORAGE) != 0 {
            origins.push(ScalarStorageOrigin::Source(entry.coordinate.clone()));
        }
        let range = fwd_offsets[index] as usize..fwd_offsets[index + 1] as usize;
        pending.extend_from_slice(&fwd_children[range]);
    }
    if origins.is_empty() {
        Ok(None)
    } else {
        Ok(Some(origins))
    }
}

pub(crate) fn resolve_memory_origins(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    accesses: &mut Vec<SelectedMemoryAccess>,
) -> Result<(), SelectedInstructionError> {
    let needs_resolution = accesses.iter().any(|access| {
        matches!(
            access.role,
            R::ReadByteSequence { .. }
                | R::ReadByteSpan { .. }
                | R::ReadElementView { .. }
                | R::ReadIndexedPrimitive { .. }
        )
    });
    if !needs_resolution {
        return Ok(());
    }
    let mut geometry = SourceGeometry::new(source);
    let mut producers = Vec::new();
    let mut additional_reads = Vec::new();
    for (index, access) in accesses.iter_mut().enumerate() {
        if !matches!(
            access.role,
            R::ReadByteSequence { .. }
                | R::ReadByteSpan { .. }
                | R::ReadElementView { .. }
                | R::ReadIndexedPrimitive { .. }
        ) {
            continue;
        }
        producers.clear();
        let mut visited = OriginInventory::default();
        for coordinate in access_coordinates(&mut geometry, access)? {
            collect_calls(&mut geometry, &coordinate, &mut visited, &mut producers)?;
        }
        visited.validate()?;
        if producers.len() > 1 && !producers.windows(2).all(|pair| pair[0] < pair[1]) {
            producers.sort_unstable();
            producers.dedup();
        }
        resolve_returned_views(access, index, &producers, &mut additional_reads);
    }
    insert_additional_reads(accesses, additional_reads);
    Ok(())
}

fn resolve_returned_views(
    access: &mut SelectedMemoryAccess,
    index: usize,
    producers: &[(OperationId, PlaceId)],
    additional_reads: &mut Vec<(usize, SelectedMemoryAccess)>,
) {
    let Some((&(producer, place), remaining)) = producers.split_first() else {
        return;
    };
    access.place = place;
    access.byte_offset = 0;
    access.byte_count = 0;
    access.role = R::ReadReturnedView { producer };
    for &(producer, place) in remaining {
        additional_reads.push((
            index,
            SelectedMemoryAccess {
                place,
                role: R::ReadReturnedView { producer },
                ..*access
            },
        ));
    }
}

/// Only reads with multiple producers grow the table. Merge them in source
/// order in one pass so a series of expansions never shifts a suffix twice.
fn insert_additional_reads(
    accesses: &mut Vec<SelectedMemoryAccess>,
    additional_reads: Vec<(usize, SelectedMemoryAccess)>,
) {
    if additional_reads.is_empty() {
        return;
    }
    let mut expanded = Vec::with_capacity(accesses.len() + additional_reads.len());
    let mut original = accesses.drain(..);
    let mut consumed = 0;
    for (index, read) in additional_reads {
        expanded.extend(original.by_ref().take(index + 1 - consumed));
        consumed = index + 1;
        expanded.push(read);
    }
    expanded.extend(original);
    *accesses = expanded;
}

fn borrowed_argument_sources(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
    arguments: &[&terminal_psi::StructuralArgument],
) -> Result<Vec<terminal_psi::StructuralArgument>, SelectedInstructionError> {
    function.structural.as_ref().ok_or_else(|| {
        SelectedInstructionError::custody_because(
            "borrowed descriptor operation lost its structural signature",
        )
    })?;
    let mut coordinates = Vec::new();
    for argument in arguments
        .iter()
        .copied()
        .filter(|argument| argument.place == place)
    {
        let root = root_type(function, argument.place).ok_or_else(|| {
            SelectedInstructionError::custody_because(
                "borrowed descriptor operand lost its root type",
            )
        })?;
        let selected = storage_address_geometry(root, &argument.path, function.geometry())
            .ok_or_else(|| {
                SelectedInstructionError::custody_because(
                    "borrowed descriptor operand lost its selected storage geometry",
                )
            })?;
        if selected.uses_borrowed_backing {
            coordinates.push(argument.clone());
        }
    }
    Ok(coordinates)
}

fn access_coordinates(
    geometry: &mut SourceGeometry<'_, '_>,
    access: &SelectedMemoryAccess,
) -> Result<Vec<terminal_psi::StructuralArgument>, SelectedInstructionError> {
    let function = geometry.function;
    use terminal_psi::{StructuralAccess, StructuralArgument};
    let whole = |place| StructuralArgument::whole(place, StructuralAccess::SharedBorrow);
    let SelectedMemoryAccessOrigin::Operation(operation) = access.origin else {
        return Ok(vec![whole(access.place)]);
    };
    let row = geometry
        .instruction(operation)
        .ok_or(SelectedInstructionError::custody())?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let coordinates = match &row.kind {
        I::ByteSequenceRead { source, .. } => vec![source.clone()],
        I::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => borrowed_argument_sources(function, access.place, &[gdt, task_state, scratch])?,
        I::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            borrowed_argument_sources(function, access.place, &[gdt, scratch])?
        }
        I::ObserveStorageLocation { source, path, .. }
        | I::GlobalDescriptorTable { source, path, .. }
        | I::FxState { source, path, .. } => {
            function
                .structural
                .as_ref()
                .ok_or(SelectedInstructionError::custody())?;
            let root = root_type(function, *source).ok_or(SelectedInstructionError::custody())?;
            let formal =
                crate::instruction_selection::selection::arrival_parameter_input::parameter(
                    function, *source,
                );
            let selected = storage_address_geometry_at(root, formal, path, function.geometry())
                .ok_or(SelectedInstructionError::custody())?;
            if selected.uses_borrowed_backing {
                vec![StructuralArgument {
                    place: *source,
                    path: path.as_ref().into(),
                    access: StructuralAccess::SharedBorrow,
                }]
            } else {
                Vec::new()
            }
        }
        I::PrimitiveScalarRead { source, path, .. } => {
            function
                .structural
                .as_ref()
                .ok_or(SelectedInstructionError::custody())?;
            let root = root_type(function, *source).ok_or(SelectedInstructionError::custody())?;
            let geometry = primitive_read_geometry(
                root,
                path,
                row.result
                    .ok_or(SelectedInstructionError::custody())?
                    .scalar_type
                    .as_checking(),
                function.geometry(),
            )
            .ok_or(SelectedInstructionError::custody())?;
            if !geometry.uses_borrowed_backing {
                Vec::new()
            } else {
                vec![StructuralArgument {
                    place: *source,
                    path: path.as_ref().into(),
                    access: StructuralAccess::SharedBorrow,
                }]
            }
        }
        I::ElementViewRead { source, .. } => vec![source.clone()],
        I::StructuralByteSequenceFieldRead { source, field, .. } => {
            vec![field_coordinate(geometry, source, Some(*field))?]
        }
        I::ByteSequenceLength { source, .. } | I::ElementViewLength { source, .. } => {
            vec![source.clone()]
        }
        I::ByteSequencePredicate { operand, .. } => vec![byte_coordinate(geometry, operand)?],
        I::ByteSequenceEqual { left, right }
        | I::EstablishByteSequenceConcatenation { left, right, .. } => {
            vec![
                byte_coordinate(geometry, left)?,
                byte_coordinate(geometry, right)?,
            ]
        }
        _ => vec![whole(access.place)],
    };
    Ok(coordinates)
}

fn byte_coordinate(
    geometry: &mut SourceGeometry<'_, '_>,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
) -> Result<terminal_psi::StructuralArgument, SelectedInstructionError> {
    match operand {
        terminal_psi::control_flow::ByteSequenceOperand::Whole { source, .. } => Ok(source.clone()),
        terminal_psi::control_flow::ByteSequenceOperand::Field { source, field, .. } => {
            field_coordinate(geometry, source, Some(*field))
        }
    }
}

fn field_coordinate(
    geometry: &mut SourceGeometry<'_, '_>,
    source: &terminal_psi::StructuralArgument,
    field: Option<semantic_vocabulary::StructuralFieldId>,
) -> Result<terminal_psi::StructuralArgument, SelectedInstructionError> {
    let function = geometry.function;
    let Some(field) = field else {
        return Ok(source.clone());
    };
    let signature = function
        .structural
        .as_ref()
        .ok_or(SelectedInstructionError::custody())?;
    let root = root_type(function, source.place).ok_or(SelectedInstructionError::custody())?;
    let (prefix, case) = match source.path.split_last() {
        Some((terminal_psi::StructuralPathSegment::Case(case), prefix)) => (prefix, Some(*case)),
        _ => (source.path.as_slice(), None),
    };
    let selected_type = match geometry.selected_types.last().map(|(last, _)| {
        last.0
            .cmp(&root)
            .then_with(|| last.1.as_slice().cmp(prefix))
    }) {
        Some(std::cmp::Ordering::Equal) => geometry.selected_types.last().unwrap().1,
        None | Some(std::cmp::Ordering::Less) => {
            let selected = reference_source_geometry(root, prefix, function.geometry())
                .ok_or(SelectedInstructionError::custody())?
                .selected;
            geometry
                .selected_types
                .push(((root, prefix.to_vec()), selected));
            selected
        }
        Some(std::cmp::Ordering::Greater) => {
            match geometry.selected_types.binary_search_by(|(existing, _)| {
                existing
                    .0
                    .cmp(&root)
                    .then_with(|| existing.1.as_slice().cmp(prefix))
            }) {
                Ok(existing_index) => geometry.selected_types[existing_index].1,
                Err(insert_index) => {
                    let selected = reference_source_geometry(root, prefix, function.geometry())
                        .ok_or(SelectedInstructionError::custody())?
                        .selected;
                    geometry
                        .selected_types
                        .insert(insert_index, ((root, prefix.to_vec()), selected));
                    selected
                }
            }
        }
    };
    let shape = &signature
        .structural_type(selected_type)
        .ok_or(SelectedInstructionError::custody())?
        .shape;
    let fields = match case {
        Some(case) => shape
            .sum_cases()
            .and_then(|cases| cases.iter().find(|row| row.id == case))
            .map(|case| case.fields.as_slice()),
        None => shape.direct_fields(),
    }
    .ok_or(SelectedInstructionError::custody())?;
    let selected =
        terminal_psi::live_field_by_id(fields, field).ok_or(SelectedInstructionError::custody())?;
    let mut coordinate = source.clone();
    coordinate
        .path
        .push(terminal_psi::StructuralPathSegment::Field(
            selected.identity,
        ));
    Ok(coordinate)
}

fn collect_calls(
    geometry: &mut SourceGeometry<'_, '_>,
    coordinate: &terminal_psi::StructuralArgument,
    visited: &mut OriginInventory,
    calls: &mut Vec<(OperationId, PlaceId)>,
) -> Result<(), SelectedInstructionError> {
    let function = geometry.function;
    if !visited.enter(coordinate)? {
        return Ok(());
    }
    let place = coordinate.place;
    let signature = function
        .structural
        .as_ref()
        .ok_or(SelectedInstructionError::custody())?;
    let declaration = signature
        .structural_place(place)
        .ok_or(SelectedInstructionError::custody())?;
    let stored = stored_sources(geometry, coordinate, visited, calls)?;
    match declaration.kind {
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            let row = geometry
                .instruction(producer)
                .ok_or(SelectedInstructionError::custody())?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            match &row.kind {
                I::NormalizedForeignCall(call)
                    if matches!(
                        call.result,
                        target_vocabulary::TargetBoundaryResult::ScalarReference { .. }
                    ) =>
                {
                    let target_vocabulary::TargetBoundaryResult::ScalarReference { home, codec } =
                        &call.result
                    else {
                        unreachable!();
                    };
                    let (operation, result) = home
                        .operation_result()
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
                    let placement = call
                        .binding
                        .boundary_entry_plan
                        .call
                        .result
                        .as_ref()
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let canonical =
                        target_vocabulary::TargetBoundaryResult::declared_reference_codec(
                            structural_type,
                            |id| function.geometry().declaration(id).ok(),
                        );
                    if row.result.is_some()
                        || operation != producer
                        || result.place != place
                        || result.structural_type != structural_type
                        || canonical != Some(*codec)
                        || home.layout
                            != target_vocabulary::TargetStructuralHomeLayout::Aggregate(
                                calling_conventions::ValueShape::integer(
                                    descriptor.byte_size,
                                    descriptor.alignment,
                                ),
                            )
                        || placement.shape
                            != calling_conventions::ValueShape::integer(
                                descriptor.address_byte_size,
                                descriptor.alignment,
                            )
                        || !placement.is_complete_scalar_result()
                        || !(coordinate.path.is_empty()
                            || coordinate.path == [terminal_psi::StructuralPathSegment::Referent])
                    {
                        return Err(SelectedInstructionError::custody());
                    }
                    let codec = runtime_abi::ScalarStorageCodec::decode(*codec)
                        .ok_or_else(SelectedInstructionError::custody)?;
                    // The retained result describes its real backing width.
                    // It supplies neither an input origin nor new permission.
                    visited.returned_origin(true);
                    let owner = *visited
                        .active
                        .last()
                        .ok_or_else(SelectedInstructionError::custody)?;
                    visited.record_scalar_width(owner, u32::from(codec.byte_size()));
                }
                I::Call(call) => {
                    let (result, _) =
                        crate::instruction_selection::selection::aggregate_result_input::call_result(function, call)
                            .ok_or(SelectedInstructionError::custody())?;
                    if result.place != place || result.structural_type != structural_type {
                        return Err(SelectedInstructionError::custody());
                    }
                    let inline_scalar = reference_formation_geometry(
                        structural_type,
                        &coordinate.path,
                        function.geometry(),
                    )
                    .is_some_and(|geometry| !geometry.uses_borrowed_backing)
                        && projected_scalar_codec(
                            structural_type,
                            &coordinate.path,
                            function.geometry(),
                        )
                        .is_some();
                    if inline_scalar {
                        visited.origin();
                    } else {
                        if call.descriptor_origins.is_empty() {
                            require_unborrowed_result(
                                function.geometry(),
                                structural_type,
                                &coordinate.path,
                            )?;
                        } else {
                            calls.push((producer, place));
                            if !coordinate.path.is_empty() {
                                for origin in call.descriptor_origins.iter() {
                                    if let legalized_operations::LegalizedDescriptorOrigin::Argument {
                                        source,
                                        ..
                                    } = origin
                                    {
                                        collect_calls(geometry, source, visited, calls)?;
                                    }
                                }
                            }
                        }
                        visited.returned_origin(
                            !coordinate.path.is_empty()
                                && !call.descriptor_origins.is_empty()
                                && call.descriptor_origins.iter().all(|origin| {
                                    matches!(
                                        origin,
                                        legalized_operations::LegalizedDescriptorOrigin::Argument {
                                            exact: true,
                                            ..
                                        }
                                    )
                                }),
                        );
                    }
                }
                I::ByteSequenceSubslice {
                    source: parent,
                    indices,
                    ..
                }
                | I::ElementViewSubslice {
                    source: parent,
                    indices,
                    ..
                }
                | I::ElementViewFixedArray {
                    source: parent,
                    indices,
                    ..
                } => {
                    let root = root_type(function, parent.place)
                        .ok_or(SelectedInstructionError::custody())?;
                    let descriptor_geometry =
                        descriptor_source_geometry(root, &parent.path, function.geometry())
                            .ok_or(SelectedInstructionError::custody())?;
                    if !descriptor_geometry.readable
                        || !runtime_indices_match(indices, &descriptor_geometry.elements)
                    {
                        return Err(SelectedInstructionError::custody());
                    }
                    collect_calls(geometry, parent, visited, calls)?;
                }
                I::StructuralLeafCopy {
                    source: parent,
                    path,
                    ..
                } => {
                    let prefix = match path {
                        operation_operands::structural_stores::StructuralCopyPath::Ordinary(
                            path,
                        ) => path.clone(),
                        operation_operands::structural_stores::StructuralCopyPath::Case(path) => {
                            let root = root_type(function, *parent)
                                .ok_or(SelectedInstructionError::custody())?;
                            let selected = terminal_semantics::descriptor_lifetimes::canonical_descriptor_location(
                                function.geometry(), *parent, root, path,
                            ).ok_or(SelectedInstructionError::custody())?;
                            terminal_semantics::descriptor_lifetimes::descriptor_path(
                                function.geometry(),
                                root,
                                &selected.path,
                            )
                            .ok_or(SelectedInstructionError::custody())?
                        }
                    };
                    let parent = terminal_psi::StructuralArgument {
                        place: *parent,
                        path: prefix.into(),
                        access: coordinate.access,
                    };
                    collect_calls(
                        geometry,
                        &rebased(&parent, &coordinate.path),
                        visited,
                        calls,
                    )?;
                }
                // Both views borrow their backing from the selected source.
                // Follow the complete argument, including any inline fields.
                I::EstablishElementView { source: parent, .. }
                | I::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::PinnedField {
                            source: parent, ..
                        }
                        | target_vocabulary::CoreResidentAddressSource::PlaceAddress {
                            source: parent,
                            ..
                        },
                    ..
                } => {
                    collect_calls(geometry, parent, visited, calls)?;
                }
                I::UpgradeMutability { source, result, .. }
                    if function
                        .geometry()
                        .declaration(result.structural_type)
                        .is_ok_and(|ty| ty.shape.is_view_descriptor()) =>
                {
                    collect_calls(geometry, &rebased(source, &coordinate.path), visited, calls)?;
                }
                I::CoreResidentProject {
                    address_source:
                        target_vocabulary::CoreResidentAddressSource::ScalarAddress(_)
                        | target_vocabulary::CoreResidentAddressSource::Slice { .. },
                    scalar_codec,
                    ..
                } => {
                    let width = scalar_codec
                        .and_then(runtime_abi::ScalarStorageCodec::decode)
                        .filter(|_| {
                            coordinate.path.is_empty()
                                || coordinate.path
                                    == [terminal_psi::StructuralPathSegment::Referent]
                        });
                    visited.returned_origin(width.is_some());
                    if let Some(codec) = width {
                        let owner = *visited
                            .active
                            .last()
                            .ok_or_else(SelectedInstructionError::custody)?;
                        visited.record_scalar_width(owner, u32::from(codec.byte_size()));
                    }
                }
                I::BorrowAt { .. } => {
                    let (result, _, _, codec) =
                        super::super::reference_input::native_address(function, row)
                            .ok_or_else(SelectedInstructionError::custody)?;
                    if result.place != place || result.structural_type != structural_type {
                        return Err(SelectedInstructionError::custody());
                    }
                    let width = codec.filter(|_| {
                        coordinate.path.is_empty()
                            || coordinate.path == [terminal_psi::StructuralPathSegment::Referent]
                    });
                    visited.returned_origin(width.is_some());
                    if let Some(codec) = width {
                        let owner = *visited
                            .active
                            .last()
                            .ok_or_else(SelectedInstructionError::custody)?;
                        visited.record_scalar_width(owner, u32::from(codec.byte_size()));
                    }
                }
                I::EstablishReference {
                    source: parent,
                    result,
                    ..
                }
                | I::UpgradeMutability {
                    source: parent,
                    result,
                    ..
                }
                | I::EstablishAccessReference {
                    source: parent,
                    result,
                    ..
                } => {
                    let known_width = if coordinate.path.is_empty()
                        || coordinate.path == [terminal_psi::StructuralPathSegment::Referent]
                    {
                        establishment(function, row)
                            .filter(|address| !address.load_codec)
                            .and_then(|address| address.codec)
                            .map(|codec| u32::from(codec.byte_size()))
                    } else {
                        None
                    };
                    let suffix = match coordinate.path.split_first() {
                        Some((terminal_psi::StructuralPathSegment::Referent, suffix)) => suffix,
                        None => &[],
                        _ => return Err(SelectedInstructionError::custody()),
                    };
                    let backing_edge = visited.dependencies.len();
                    let owner = *visited
                        .active
                        .last()
                        .ok_or_else(SelectedInstructionError::custody)?;
                    let backing = reference_backing_coordinate(
                        function,
                        result.structural_type,
                        parent,
                        suffix,
                    )?;
                    collect_calls(geometry, &backing, visited, calls)?;
                    if let Some(width) = known_width {
                        let Some(edge) = visited.dependencies.get_mut(backing_edge) else {
                            return Err(SelectedInstructionError::custody());
                        };
                        if edge.0 != owner {
                            return Err(SelectedInstructionError::custody());
                        }
                        edge.2 = true;
                        visited.record_scalar_width(owner, width);
                    }
                }
                I::EstablishRecord { fields, .. } => {
                    constructed_fields(
                        geometry,
                        structural_type,
                        None,
                        fields,
                        coordinate,
                        visited,
                        calls,
                    )?;
                }
                I::EstablishCase {
                    result_case,
                    fields,
                    ..
                } => {
                    constructed_fields(
                        geometry,
                        structural_type,
                        Some(*result_case),
                        fields,
                        coordinate,
                        visited,
                        calls,
                    )?;
                }
                I::EstablishStructuralArray { elements, .. } => {
                    if elements.is_empty() {
                        visited.origin();
                    }
                    match coordinate.path.split_first() {
                        None => {
                            for element in elements.iter() {
                                collect_calls(geometry, element, visited, calls)?;
                            }
                        }
                        Some((terminal_psi::StructuralPathSegment::FixedIndex(index), suffix)) => {
                            let element = elements
                                .get(
                                    usize::try_from(*index)
                                        .map_err(|_| SelectedInstructionError::custody())?,
                                )
                                .ok_or(SelectedInstructionError::custody())?;
                            collect_calls(geometry, &rebased(element, suffix), visited, calls)?;
                        }
                        Some((
                            terminal_psi::StructuralPathSegment::RuntimeIndex { .. },
                            suffix,
                        )) => {
                            for element in elements.iter() {
                                collect_calls(geometry, &rebased(element, suffix), visited, calls)?;
                            }
                        }
                        _ => return Err(SelectedInstructionError::custody()),
                    }
                }
                I::EstablishZeroedStructural { .. }
                | I::EstablishActivationClaim { .. }
                | I::EstablishNativeCodeLayout { .. } => visited.origin(),
                I::SplitActivationClaim { source: parent, .. } => {
                    collect_calls(geometry, parent, visited, calls)?;
                }
                I::MergeActivationClaim { lower, upper, .. } => {
                    collect_calls(geometry, lower, visited, calls)?;
                    collect_calls(geometry, upper, visited, calls)?;
                }
                I::EstablishStructuralLocal { .. } => {
                    let has_borrowed = contains_borrowed_storage(
                        function.geometry(),
                        structural_type,
                        &mut Vec::new(),
                    );
                    if !stored && has_borrowed {
                        return Err(SelectedInstructionError::custody());
                    }
                    if !has_borrowed {
                        visited.origin();
                    }
                }
                _ => {
                    if contains_borrowed_storage(
                        function.geometry(),
                        structural_type,
                        &mut Vec::new(),
                    ) {
                        return Err(SelectedInstructionError::custody());
                    }
                    visited.origin();
                }
            }
        }
        StructuralPlaceKind::BlockParameter { block, .. } => {
            let mut arrivals = 0;
            for owner in &function.blocks {
                let mut follow = |successor: &legalized_operations::LegalizedScalarSuccessor| -> Result<(), SelectedInstructionError> {
                    if successor.target == block {
                        let binding = successor.structural_binding(place)
                            .ok_or(SelectedInstructionError::custody())?;
                        arrivals += 1;
                        collect_calls(geometry, &rebased(&binding.argument, &coordinate.path), visited, calls)?;
                    }
                    Ok(())
                };
                match &owner.terminator {
                    T::Jump { successor, .. } => follow(successor)?,
                    T::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        follow(when_true)?;
                        follow(when_false)?;
                    }
                    T::StructuralCase { cases, .. }
                        if cases.iter().any(|case| case.target == block) =>
                    {
                        return Err(SelectedInstructionError::custody());
                    }
                    T::EliminateEmpty { .. }
                    | T::InvokeNoNormal { .. }
                    | T::ExternalCompletion { .. }
                    | T::Crash { .. }
                    | T::PrivilegeExit { .. }
                    | T::StructuralCase { .. }
                    | T::Return(_)
                    | T::ReturnCleanup { .. } => {}
                }
            }
            if arrivals == 0 {
                return Err(SelectedInstructionError::custody());
            }
        }
        StructuralPlaceKind::Parameter { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => visited.origin(),
        StructuralPlaceKind::Result | StructuralPlaceKind::ProviderAttachment { .. } => {
            return Err(SelectedInstructionError::custody());
        }
    }
    visited.leave();
    Ok(())
}

fn reference_backing_coordinate(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    reference: semantic_vocabulary::StructuralTypeId,
    parent: &terminal_psi::StructuralArgument,
    suffix: &[terminal_psi::StructuralPathSegment],
) -> Result<terminal_psi::StructuralArgument, SelectedInstructionError> {
    if suffix.is_empty() {
        return Ok(parent.clone());
    }
    function
        .structural
        .as_ref()
        .ok_or_else(SelectedInstructionError::custody)?;
    let declarations = function.geometry();
    let terminal_psi::StructuralTypeShape::Reference { referent, .. } = declarations
        .declaration(reference)
        .ok()
        .ok_or_else(SelectedInstructionError::custody)?
        .shape
    else {
        return Err(SelectedInstructionError::custody());
    };
    let root = root_type(function, parent.place).ok_or_else(SelectedInstructionError::custody)?;
    let formal = crate::instruction_selection::selection::arrival_parameter_input::parameter(
        function,
        parent.place,
    );
    let source = reference_formation_geometry_at(root, formal, &parent.path, declarations)
        .ok_or_else(SelectedInstructionError::custody)?;
    if matches!(source.selected.as_ref(), terminal_psi::StructuralFieldType::Structural(actual) if *actual == referent)
    {
        return Ok(rebased(parent, suffix));
    }
    let projection = reference_formation_geometry(referent, suffix, declarations)
        .ok_or_else(SelectedInstructionError::custody)?;
    if projection.uses_borrowed_backing {
        return Err(SelectedInstructionError::custody_because(
            "representation-view pointer crossing lacks an exact source descriptor coordinate",
        ));
    }
    Ok(parent.clone())
}

fn rebased(
    parent: &terminal_psi::StructuralArgument,
    suffix: &[terminal_psi::StructuralPathSegment],
) -> terminal_psi::StructuralArgument {
    let mut result = parent.clone();
    result.path.extend_from_slice(suffix);
    result
}

fn constructed_fields(
    geometry: &mut SourceGeometry<'_, '_>,
    identity: semantic_vocabulary::StructuralTypeId,
    case: Option<semantic_vocabulary::StructuralCaseId>,
    fields: &[terminal_psi::RecordFieldInitializer],
    coordinate: &terminal_psi::StructuralArgument,
    visited: &mut OriginInventory,
    calls: &mut Vec<(OperationId, PlaceId)>,
) -> Result<(), SelectedInstructionError> {
    let function = geometry.function;
    if coordinate.path.is_empty() {
        if fields.is_empty() {
            visited.origin();
        }
        for field in fields {
            if let Some(child) = field.value.as_structural() {
                collect_calls(geometry, child, visited, calls)?;
            } else {
                visited.origin();
            }
        }
        return Ok(());
    }
    let (selected_case, path) = match coordinate.path.split_first() {
        Some((terminal_psi::StructuralPathSegment::Case(selected), suffix)) => {
            (Some(*selected), suffix)
        }
        _ => (None, coordinate.path.as_slice()),
    };
    if selected_case.is_some() && selected_case != case {
        visited.origin();
        return Ok(());
    }
    let (terminal_psi::StructuralPathSegment::Field(name), suffix) = path
        .split_first()
        .ok_or(SelectedInstructionError::custody())?
    else {
        return Err(SelectedInstructionError::custody());
    };
    let shape = &function
        .structural
        .as_ref()
        .ok_or(SelectedInstructionError::custody())?
        .structural_type(identity)
        .ok_or(SelectedInstructionError::custody())?
        .shape;
    let declared = match selected_case {
        Some(case) => shape
            .sum_cases()
            .and_then(|cases| cases.iter().find(|row| row.id == case))
            .map(|case| case.fields.as_slice()),
        None => shape.direct_fields(),
    }
    .ok_or(SelectedInstructionError::custody())?;
    let field = terminal_psi::live_field_by_identity(declared, *name)
        .ok_or(SelectedInstructionError::custody())?;
    let mut initializers = fields
        .iter()
        .filter(|initializer| initializer.field == field.id);
    let initializer = initializers
        .next()
        .ok_or(SelectedInstructionError::custody())?;
    if initializers.next().is_some() {
        return Err(SelectedInstructionError::custody());
    }
    if let Some(child) = initializer.value.as_structural() {
        collect_calls(geometry, &rebased(child, suffix), visited, calls)?;
    } else {
        visited.origin();
    }
    Ok(())
}

// Only a fully resolved inline field can exclude borrowed siblings
// when no descriptor origins accompany a call result.
fn require_unborrowed_result(
    geometry: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<(), SelectedInstructionError> {
    let selected = if !path.is_empty()
        && path
            .iter()
            .all(|step| matches!(step, terminal_psi::StructuralPathSegment::Field(_)))
    {
        reference_source_geometry(root, path, geometry)
            .filter(|projection| !projection.uses_borrowed_backing)
            .map_or(root, |projection| projection.selected)
    } else {
        root
    };
    if contains_borrowed_storage(geometry, selected, &mut Vec::new()) {
        return Err(SelectedInstructionError::custody());
    }
    Ok(())
}

fn contains_borrowed_storage(
    types: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
    identity: semantic_vocabulary::StructuralTypeId,
    visited: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) -> bool {
    if visited.contains(&identity) {
        return false;
    }
    visited.push(identity);
    let Some(declaration) = types.declaration(identity).ok() else {
        return true;
    };
    match &declaration.shape {
        terminal_psi::StructuralTypeShape::ElementView { .. }
        | terminal_psi::StructuralTypeShape::Reference { .. } => true,
        terminal_psi::StructuralTypeShape::ByteSequence(carrier) => !matches!(
            carrier,
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
        ),
        terminal_psi::StructuralTypeShape::FixedArray { element, .. } => {
            contains_borrowed_storage(types, *element, visited)
        }
        shape @ terminal_psi::StructuralTypeShape::Opaque
        | shape @ terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
        | shape @ terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
        | shape @ terminal_psi::StructuralTypeShape::Record { .. }
        | shape @ terminal_psi::StructuralTypeShape::Sum { .. }
        | shape @ terminal_psi::StructuralTypeShape::Mixed { .. }
        | shape @ terminal_psi::StructuralTypeShape::TargetSum { .. }
        | shape @ terminal_psi::StructuralTypeShape::AtomicCell(_)
        | shape @ terminal_psi::StructuralTypeShape::TypeParameter => shape
            .direct_fields()
            .into_iter()
            .flatten()
            .chain(
                shape
                    .sum_cases()
                    .into_iter()
                    .flatten()
                    .flat_map(|case| &case.fields),
            )
            .any(|field| {
                field
                    .field_type
                    .as_structural()
                    .is_some_and(|identity| contains_borrowed_storage(types, identity, visited))
                    || field
                        .field_type
                        .byte_sequence_carrier()
                        .is_some_and(|carrier| {
                            !matches!(
                                carrier,
                                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                            )
                        })
            }),
    }
}

fn stored_sources(
    geometry: &mut SourceGeometry<'_, '_>,
    coordinate: &terminal_psi::StructuralArgument,
    visited: &mut OriginInventory,
    calls: &mut Vec<(OperationId, PlaceId)>,
) -> Result<bool, SelectedInstructionError> {
    if geometry.stores_by_place.is_empty() {
        return Ok(false);
    }
    let mut store_index = geometry
        .stores_by_place
        .partition_point(|(place, _)| *place < coordinate.place);
    let mut found = false;
    while store_index < geometry.stores_by_place.len()
        && geometry.stores_by_place[store_index].0 == coordinate.place
    {
        let row = geometry.stores_by_place[store_index].1;
        store_index += 1;
        let (destination, field, value) = match &row.kind {
            I::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => (
                terminal_psi::StructuralArgument {
                    place: destination.place(),
                    path: path.as_ref().into(),
                    access: coordinate.access,
                },
                *field,
                *value,
            ),
            I::StructuralByteViewFieldStore {
                destination,
                field,
                source,
                ..
            } => (destination.clone(), *field, *source),
            I::InstallStaticInterrupt { .. }
            | I::StaticInterrupt { .. }
            | I::AccessLifecycle { .. }
            | I::EstablishActivationClaim { .. }
            | I::ReleaseActivationClaim { .. }
            | I::SplitActivationClaim { .. }
            | I::MergeActivationClaim { .. }
            | I::CoreResidentStore { .. }
            | I::CoreResidentLoad { .. }
            | I::CoreResidentProject { .. }
            | I::EstablishNativeCodeLayout { .. }
            | I::ProgramImageAddress { .. }
            | I::MachineAddress { .. }
            | I::ObserveStorageLocation { .. }
            | I::ActivateTaskRegister { .. }
            | I::ReloadSegmentDescriptors { .. }
            | I::ReadSegmentSelector { .. }
            | I::ReadTaskRegister { .. }
            | I::GlobalDescriptorTable { .. }
            | I::FxState { .. }
            | I::RegisterAccess { .. }
            | I::PortWrite { .. }
            | I::AccessorScalarAccess { .. }
            | I::AtomicFence { .. }
            | I::SelectMachine { .. }
            | I::FloatResultPolicy { .. }
            | I::AtomicAccess { .. }
            | I::IeeeFloatCompare { .. }
            | I::IeeeFloatClassify { .. }
            | I::NearestIeeeFloatArithmetic { .. }
            | I::EstablishByteSequenceConcatenation { .. }
            | I::PackedIntegerUnary { .. }
            | I::PackedIntegerBinary { .. }
            | I::PackedFloatUnary { .. }
            | I::PackedFloatBinary { .. }
            | I::PackedIntegerTernary { .. }
            | I::PackedFloatTernary { .. }
            | I::EstablishStructuralArray { .. }
            | I::EstablishScalarArray { .. }
            | I::EstablishRecord { .. }
            | I::EstablishZeroedStructural { .. }
            | I::EstablishStructuralLocal { .. }
            | I::EstablishCase { .. }
            | I::EstablishAccessReference { .. }
            | I::ElementViewFixedArray { .. }
            | I::BorrowAt { .. }
            | I::UpgradeMutability { .. }
            | I::EstablishReference { .. }
            | I::ReleaseReference { .. }
            | I::EstablishPrimitiveLocal { .. }
            | I::PrimitiveLocalStore { .. }
            | I::PrimitiveScalarRead { .. }
            | I::StructuralScalarFieldRead { .. }
            | I::StructuralByteSequenceFieldRead { .. }
            | I::StructuralByteSequenceFieldLength { .. }
            | I::ByteSequenceStore { .. }
            | I::StructuralByteSequenceFieldStore { .. }
            | I::StructuralByteSequenceFieldByteStore { .. }
            | I::StructuralCaseMembership { .. }
            | I::StructuralLeafCopy { .. }
            | I::DecomposeStructuralValue { .. }
            | I::EstablishTrivialAffineLocal { .. }
            | I::WriteOnlyPrimitiveStore { .. }
            | I::HostedWriteByteI32 { .. }
            | I::AlphaConsoleReadByte { .. }
            | I::AlphaConsoleWriteByte { .. }
            | I::StructuralScalarFieldStore { .. }
            | I::EstablishByteSequenceLiteral { .. }
            | I::ByteSequenceSubslice { .. }
            | I::ByteSequenceWrite { .. }
            | I::ByteSequenceRead { .. }
            | I::ByteSequenceLength { .. }
            | I::ByteSequencePredicate { .. }
            | I::ByteSequenceEqual { .. }
            | I::EstablishElementView { .. }
            | I::ElementViewWrite { .. }
            | I::ElementViewSubslice { .. }
            | I::ElementViewRead { .. }
            | I::ElementViewLength { .. }
            | I::Constant(_)
            | I::BooleanNot { .. }
            | I::IntegerWiden { .. }
            | I::ScalarRepresentationView { .. }
            | I::IntegerExactCast { .. }
            | I::Call(_)
            | I::BoundarySettlement(_)
            | I::NormalizedForeignCall(_)
            | I::SaturatingBinary { .. }
            | I::TrappingBinary { .. }
            | I::TrappingConvert { .. }
            | I::WrappingRemainder { .. }
            | I::WrappingDivide { .. }
            | I::WrappingAdd { .. }
            | I::WrappingSubtract { .. }
            | I::WrappingMultiply { .. }
            | I::WrappingShiftLeft { .. }
            | I::WrappingShiftRight { .. }
            | I::ExactShiftLeft { .. }
            | I::ExactShiftRight { .. }
            | I::ExactBinary { .. }
            | I::BitwiseAnd { .. }
            | I::BitwiseOr { .. }
            | I::BitwiseXor { .. }
            | I::BitwiseNot { .. }
            | I::BitOp { .. }
            | I::Compare { .. } => continue,
        };
        let target = field_coordinate(geometry, &destination, field)?.path;
        if !terminal_semantics::structural_paths_may_overlap(&target, &coordinate.path) {
            continue;
        }
        found = true;
        let suffix = if target.len() <= coordinate.path.len() {
            &coordinate.path[target.len()..]
        } else {
            &[]
        };
        let parent = terminal_psi::StructuralArgument::whole(value, coordinate.access);
        collect_calls(geometry, &rebased(&parent, suffix), visited, calls)?;
    }
    Ok(found)
}

#[cfg(test)]
mod tests;
