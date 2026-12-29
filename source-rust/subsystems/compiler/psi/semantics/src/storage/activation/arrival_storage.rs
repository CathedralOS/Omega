// Classifies arriving structural parameters (view descriptors vs. borrowed storage), computes projection access authority across references and indices, and traces storage root names backward across block-parameter edges.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{BlockId, PlaceId, StructuralPlaceKind};
use terminal_psi::StructuralTypeShape;
use terminal_psi::{Block, StructuralParameterDeclaration, TerminalMachine};

pub fn view_descriptor_projected_qualifications<'types>(
    declarations: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    projected: &[terminal_psi::StructuralPathQualification],
) -> bool {
    if projected.is_empty() {
        return true;
    }
    let Some(declaration) = declarations.unique(root) else {
        return false;
    };
    matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
        && projected.iter().all(|row| row.is_element_membership())
}

pub fn view_descriptor_parameter<'types>(
    parameter: &StructuralParameterDeclaration,
    declarations: impl crate::StructuralDeclarations<'types>,
) -> bool {
    if !matches!(
        parameter.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) || !matches!(
        parameter.multiplicity,
        terminal_psi::StructuralMultiplicity::Unrestricted
            | terminal_psi::StructuralMultiplicity::Affine
    ) {
        return false;
    }
    let Some(declaration) = declarations.unique(parameter.structural_type) else {
        return false;
    };
    view_descriptor_parameter_for_declaration(parameter, declaration)
}

pub fn borrowed_storage_parameter<'types>(
    parameter: &StructuralParameterDeclaration,
    declarations: impl crate::StructuralDeclarations<'types>,
) -> bool {
    if parameter.access == terminal_psi::StructuralAccess::Owned
        || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
    {
        return false;
    }
    let Some(declaration) = declarations.unique(parameter.structural_type) else {
        return false;
    };
    !declaration.shape.is_canonical_view_descriptor()
}

/// A loan of a writable descriptor slot keeps the slot's parent
/// occurrence. A direct view lends the original payload instead.
pub fn borrowed_view_payload_parameter<'types>(
    parameter: &StructuralParameterDeclaration,
    declarations: impl crate::StructuralDeclarations<'types>,
) -> bool {
    let Some(declaration) = declarations.unique(parameter.structural_type) else {
        return false;
    };
    let is_borrowed_storage = parameter.access != terminal_psi::StructuralAccess::Owned
        && parameter.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted
        && !declaration.shape.is_canonical_view_descriptor();
    declaration.shape.is_view_descriptor()
        && (crate::stored_reference_access(&declaration.shape)
            != Some(terminal_psi::StructuralAccess::MutableBorrow)
            || !is_borrowed_storage)
}

fn view_descriptor_parameter_for_declaration(
    parameter: &StructuralParameterDeclaration,
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> bool {
    matches!(
        parameter.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) && matches!(
        parameter.multiplicity,
        terminal_psi::StructuralMultiplicity::Unrestricted
            | terminal_psi::StructuralMultiplicity::Affine
    ) && (parameter.projected_qualifications.is_empty()
        || matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            && parameter
                .projected_qualifications
                .iter()
                .all(|row| row.is_element_membership()))
        && (declaration.shape.is_canonical_view_descriptor()
            || crate::descriptors::descriptor_results::descriptor_value_access(
                std::iter::once(declaration),
                parameter.structural_type,
                parameter.multiplicity,
            )
            .is_some_and(|ceiling| parameter.access.admits_referent(ceiling)))
}

fn borrowed_storage_reference_ceiling_for_declaration(
    parameter: &StructuralParameterDeclaration,
    declaration: &terminal_psi::StructuralTypeDeclaration,
) -> Option<terminal_psi::StructuralAccess> {
    use terminal_psi::StructuralAccess;
    if parameter.access == StructuralAccess::Owned
        || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        || declaration.shape.is_canonical_view_descriptor()
    {
        return None;
    }
    let inner = crate::stored_reference_access(&declaration.shape)?;
    match parameter.access {
        StructuralAccess::SharedBorrow if inner != StructuralAccess::WriteOnlyBorrow => {
            Some(StructuralAccess::SharedBorrow)
        }
        StructuralAccess::MutableBorrow => Some(inner),
        _ => None,
    }
}

pub fn borrowed_storage_reference_ceiling<'types>(
    parameter: &StructuralParameterDeclaration,
    declarations: impl crate::StructuralDeclarations<'types>,
) -> Option<terminal_psi::StructuralAccess> {
    if parameter.access == terminal_psi::StructuralAccess::Owned
        || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
    {
        return None;
    }
    let declaration = declarations.unique(parameter.structural_type)?;
    borrowed_storage_reference_ceiling_for_declaration(parameter, declaration)
}

pub fn descriptor_parameter_access<'types>(
    parameter: &StructuralParameterDeclaration,
    declarations: impl crate::StructuralDeclarations<'types>,
) -> Option<terminal_psi::StructuralAccess> {
    if parameter.access == terminal_psi::StructuralAccess::Owned {
        if !view_descriptor_projected_qualifications(
            declarations.clone(),
            parameter.structural_type,
            &parameter.projected_qualifications,
        ) {
            return None;
        }
        return crate::descriptors::descriptor_results::descriptor_value_access_in(
            declarations,
            parameter.structural_type,
            parameter.multiplicity,
        );
    }
    let declaration = declarations.unique(parameter.structural_type)?;
    if view_descriptor_parameter_for_declaration(parameter, declaration) {
        Some(parameter.access)
    } else if crate::references::reference_views::descriptor_declared_access(&declaration.shape)
        .is_some()
    {
        borrowed_storage_reference_ceiling_for_declaration(parameter, declaration)
    } else {
        None
    }
}

pub fn arrival_parameter(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&StructuralParameterDeclaration> {
    let place_declaration = exactly_one(machine.structural_places.iter(), |declaration| {
        declaration.id == place
    })?;

    match place_declaration.kind {
        StructuralPlaceKind::Parameter { position } => {
            let parameter = machine.structural_parameters.get(position as usize)?;
            (parameter.place == place
                && parameter.position == position
                && !machine.structural_parameters.iter().enumerate().any(
                    |(parameter_index, candidate)| {
                        parameter_index != position as usize && candidate.place == place
                    },
                )
                && machine.blocks.iter().all(|block| {
                    block
                        .structural_parameters
                        .iter()
                        .all(|candidate| candidate.place != place)
                }))
            .then_some(parameter)
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            if block == machine.entry
                || machine
                    .structural_parameters
                    .iter()
                    .any(|candidate| candidate.place == place)
            {
                return None;
            }
            let owner = exactly_one(machine.blocks.iter(), |candidate| candidate.id == block)?;
            let parameter = owner.structural_parameters.get(position as usize)?;
            (parameter.place == place
                && parameter.position == position
                && machine
                    .blocks
                    .iter()
                    .flat_map(|candidate| &candidate.structural_parameters)
                    .filter(|candidate| candidate.place == place)
                    .count()
                    == 1)
                .then_some(parameter)
        }
        _ => None,
    }
}

/// Fast path of [`arrival_parameter`] for machines whose `structural_places`
/// and `blocks` are strictly sorted by identity and whose parameter places are
/// verified unique.
pub fn arrival_parameter_canonical(
    machine: &TerminalMachine,
    place: PlaceId,
) -> Option<&StructuralParameterDeclaration> {
    let place_declaration = machine.structural_place(place)?;
    match place_declaration.kind {
        StructuralPlaceKind::Parameter { position } => {
            let parameter = machine.structural_parameters.get(position as usize)?;
            (parameter.place == place && parameter.position == position).then_some(parameter)
        }
        StructuralPlaceKind::BlockParameter { block, position } => {
            if block == machine.entry {
                return None;
            }
            let parameter = machine
                .block(&block)?
                .structural_parameters
                .get(position as usize)?;
            (parameter.place == place && parameter.position == position).then_some(parameter)
        }
        StructuralPlaceKind::Result
        | StructuralPlaceKind::OperationResult { .. }
        | StructuralPlaceKind::ByteSequenceLiteral { .. }
        | StructuralPlaceKind::ProviderAttachment { .. }
        | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
    }
}

/// Read the existing root's type, access and qualifications for argument
/// presentation. This grants no loan: resource claims and result
/// qualification establishments still require the consumer's own checks.
/// A non-parameter source has no parameter position, so its caller supplies
/// that label. Literal roots own an unrestricted descriptor value, never the
/// immutable image backing it denotes. Availability and live custody remain
/// separate obligations for every consumer of this metadata.
pub fn structural_argument_source(
    machine: &TerminalMachine,
    place: PlaceId,
    result_position: u32,
) -> Option<std::borrow::Cow<'_, StructuralParameterDeclaration>> {
    structural_argument_source_in(machine, place, result_position, false)
}

/// Fast path of [`structural_argument_source`] for machines whose
/// `structural_places` and cross-block `operations` are already verified to be
/// strictly sorted by identity and whose parameter/block-parameter places are
/// verified unique (such as after `validate_block_parameters`,
/// `validate_block_parameter_places`, and `validate_parameter_places`).
pub fn structural_argument_source_canonical(
    machine: &TerminalMachine,
    place: PlaceId,
    result_position: u32,
) -> Option<std::borrow::Cow<'_, StructuralParameterDeclaration>> {
    structural_argument_source_in(machine, place, result_position, true)
}

fn structural_argument_source_in(
    machine: &TerminalMachine,
    place: PlaceId,
    result_position: u32,
    canonical_ordered: bool,
) -> Option<std::borrow::Cow<'_, StructuralParameterDeclaration>> {
    let root = if canonical_ordered {
        let root = machine.structural_place(place)?;
        match root.kind {
            StructuralPlaceKind::Parameter { position } => {
                let parameter = machine.structural_parameters.get(position as usize)?;
                return (parameter.place == place && parameter.position == position)
                    .then_some(std::borrow::Cow::Borrowed(parameter));
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                if block == machine.entry {
                    return None;
                }
                let parameter = machine
                    .block(&block)?
                    .structural_parameters
                    .get(position as usize)?;
                return (parameter.place == place && parameter.position == position)
                    .then_some(std::borrow::Cow::Borrowed(parameter));
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => root,
        }
    } else {
        if let Some(parameter) = arrival_parameter(machine, place) {
            return Some(std::borrow::Cow::Borrowed(parameter));
        }
        exactly_one(machine.structural_places.iter(), |root| root.id == place)?
    };
    let (structural_type, multiplicity, qualifications, projected, additional) = match root.kind {
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            let operation = if canonical_ordered {
                machine.operation(producer)?
            } else {
                exactly_one(machine.operations(), |operation| operation.id == producer)?
            };
            let result = operation.result.as_structural().filter(|result| {
                result.place == place && result.structural_type == structural_type
            })?;
            (
                structural_type,
                result.multiplicity,
                result.qualifications.clone(),
                result.projected_qualifications.clone(),
                result.additional_input_qualifications.clone(),
            )
        }
        StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } => {
            let operation = exactly_one(
                machine.operations(),
                |operation| matches!(operation.kind, terminal_psi::OperationKind::EstablishByteSequenceLiteral { destination, .. } if destination == place),
            )?;
            let terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                qualifications, ..
            } = &operation.kind
            else {
                return None;
            };
            if operation.result != terminal_psi::OperationResult::Unit {
                return None;
            }
            (
                structural_type,
                terminal_psi::StructuralMultiplicity::Unrestricted,
                terminal_psi::ThinList::from(qualifications.clone()),
                terminal_psi::ThinList::new(),
                terminal_psi::ThinList::new(),
            )
        }
        StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } => {
            // Unlike a literal's single producer, a local may be
            // established again after disposal. Its live-state judgment
            // decides whether the current contents can be transferred.
            let mut established = false;
            for operation in machine.operations().filter(|operation| {
                matches!(operation.kind, terminal_psi::OperationKind::EstablishTrivialAffineLocal { destination } if destination == place)
            }) {
                if operation.result != terminal_psi::OperationResult::Unit {
                    return None;
                }
                established = true;
            }
            if !established {
                return None;
            }
            (
                structural_type,
                terminal_psi::StructuralMultiplicity::Affine,
                terminal_psi::ThinList::new(),
                terminal_psi::ThinList::new(),
                terminal_psi::ThinList::new(),
            )
        }
        _ => return None,
    };
    Some(std::borrow::Cow::Owned(StructuralParameterDeclaration {
        place,
        position: result_position,
        structural_type,
        multiplicity,
        access: terminal_psi::StructuralAccess::Owned,
        qualifications,
        projected_qualifications: projected,
        additional_input_qualifications: additional,
    }))
}

/// The permission whose storage a projection actually reaches. Crossing
/// a reference uses that reference's permission, not ownership of its home.
pub fn structural_projection_authority(
    machine: &TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    argument: &terminal_psi::StructuralArgument,
) -> Option<terminal_psi::StructuralAccess> {
    structural_projection_authority_in(machine, types.iter(), argument)
}

pub(crate) fn structural_projection_authority_in<'types>(
    machine: &TerminalMachine,
    types: impl crate::StructuralDeclarations<'types>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<terminal_psi::StructuralAccess> {
    let source = structural_argument_source(machine, argument.place, 0)?;
    let projected_access = |path: &[terminal_psi::StructuralPathSegment], mut access| {
        let selected =
            crate::runtime_structural_path_tip(types.clone(), source.structural_type, path);
        let Some(selected) = selected else {
            if matches!(
                crate::runtime_read_projection_tip(types.clone(), source.structural_type, path),
                Some(crate::Position::ByteElement)
            ) {
                return Some(access);
            }
            let carrier =
                crate::runtime_structural_field(types.clone(), source.structural_type, path)?
                    .field_type
                    .byte_sequence_carrier()?;
            return match carrier {
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(retained),
                }
                | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(retained),
                    ..
                } => Some(retained),
                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                | terminal_psi::ByteSequenceCarrier::BoundedView { access: None, .. } => None,
                _ => Some(access),
            };
        };
        // A canonical direct view leaves permission on its declared formal.
        // Its carrier alone has no access to use in place of that loan.
        if selected.shape.is_canonical_view_descriptor()
            && path.is_empty()
            && let std::borrow::Cow::Borrowed(parameter) = &source
            && parameter.access != terminal_psi::StructuralAccess::Owned
        {
            return descriptor_parameter_access(parameter, types.clone());
        }
        match &selected.shape {
            terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(retained),
                }
                | terminal_psi::ByteSequenceCarrier::BoundedView {
                    access: Some(retained),
                    ..
                },
            )
            | terminal_psi::StructuralTypeShape::ElementView {
                access: Some(retained),
                ..
            } => access = *retained,
            _ if selected.shape.is_view_descriptor() && types.unique(selected.id).is_some() => {
                access = crate::descriptors::descriptor_results::descriptor_value_access_in(
                    types.clone(),
                    selected.id,
                    source.multiplicity,
                )?;
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::ElementView { .. }
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::Mixed { .. }
            | terminal_psi::StructuralTypeShape::TargetSum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => {}
        }
        Some(access)
    };
    let mut access = source.access;
    for (position, step) in argument.path.iter().enumerate() {
        let prefix = &argument.path[..position];
        if *step == terminal_psi::StructuralPathSegment::Referent {
            let terminal_psi::StructuralTypeShape::Reference { access: parent, .. } =
                &crate::runtime_structural_path_tip(types.clone(), source.structural_type, prefix)?
                    .shape
            else {
                return None;
            };
            access = *parent;
        } else if matches!(
            step,
            terminal_psi::StructuralPathSegment::FixedIndex(_)
                | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
        ) {
            // Indexing reaches the descriptor's payload. Keep its real
            // access instead of the access to the descriptor's home.
            access = projected_access(prefix, access)?;
        }
    }
    projected_access(&argument.path, access)
}

pub(crate) fn root_before_edge(
    machine: &TerminalMachine,
    block: BlockId,
    predecessor: &Block,
    place: PlaceId,
) -> Option<PlaceId> {
    let projection = projection_before_edge(machine, block, predecessor, place)?;
    projection.path.is_empty().then_some(projection.root)
}

pub fn projection_before_edge<'edge>(
    machine: &TerminalMachine,
    block: BlockId,
    predecessor: &'edge Block,
    place: PlaceId,
) -> Option<terminal_psi::OperationProjection<'edge>> {
    let Some(position) = machine
        .structural_places
        .iter()
        .find_map(|row| match row.kind {
            StructuralPlaceKind::BlockParameter {
                block: owner,
                position,
            } if row.id == place && owner == block => Some(position),
            _ => None,
        })
    else {
        return Some(terminal_psi::OperationProjection {
            field: None,
            root: place,
            path: &[],
        });
    };
    let mut forwarded = None;
    for binding in crate::control_graph::forwarded_bindings(predecessor) {
        if binding.target != block {
            continue;
        }
        let argument = binding.structural_arguments.get(position as usize)?;
        let projection = terminal_psi::OperationProjection {
            field: None,
            root: argument.place,
            path: &argument.path,
        };
        if forwarded.is_some_and(|earlier| earlier != projection) {
            return None;
        }
        forwarded = Some(projection);
    }
    forwarded
}

pub(crate) struct StorageNames {
    behind: Vec<(BlockId, PlaceId)>,
}

impl StorageNames {
    pub(crate) fn captured_roots(&self) -> impl Iterator<Item = PlaceId> + '_ {
        self.behind.iter().map(|&(_, root)| root)
    }
}

/// The incoming blocks that can forward a storage name to each destination.
pub(crate) struct StoragePredecessors<'a> {
    machine: &'a TerminalMachine,
    incoming: Vec<(BlockId, usize)>, // Sorted, deduplicated `(target_block, source_block_index)` pairs for forwarded bindings.
}

impl<'a> StoragePredecessors<'a> {
    pub(crate) fn new(machine: &'a TerminalMachine) -> Self {
        let mut incoming: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(source, block)| {
                crate::control_graph::forwarded_bindings(block)
                    .map(move |binding| (binding.target, source))
            })
            .collect();
        if incoming.len() > 1 {
            if !incoming.is_sorted() {
                incoming.sort_unstable();
            }
            // Several arms of one branch may reach the same block.
            incoming.dedup();
        }
        Self { machine, incoming }
    }

    fn incoming_range(&self, block: BlockId) -> std::ops::Range<usize> {
        let Some(&(first, _)) = self.incoming.first() else {
            return 0..0;
        };
        if block < first {
            return 0..0;
        }
        let last_index = self.incoming.len() - 1;
        let last = self.incoming[last_index].0;
        if block > last {
            return self.incoming.len()..self.incoming.len();
        }
        if block == first {
            if block == last {
                return 0..self.incoming.len();
            }
            if self.incoming[1].0 != block {
                return 0..1;
            }
            let end =
                2 + self.incoming[2..last_index].partition_point(|&(target, _)| target == block);
            return 0..end;
        }
        if last_index <= 1 {
            return if block == last { 1..2 } else { 1..1 };
        }
        let start = 1 + self.incoming[1..last_index].partition_point(|&(target, _)| target < block);
        if block == last {
            return start..self.incoming.len();
        }
        if self.incoming[start].0 != block {
            return start..start;
        }
        if self.incoming[start + 1].0 != block {
            return start..(start + 1);
        }
        let end = start
            + 2
            + self.incoming[start + 2..last_index].partition_point(|&(target, _)| target == block);
        start..end
    }

    pub(crate) fn storage_names(&self, block: BlockId, root: PlaceId) -> StorageNames {
        if self.incoming_range(block).is_empty() {
            return StorageNames {
                behind: vec![(block, root)],
            };
        }
        let mut behind: Vec<(BlockId, PlaceId)> = Vec::new();
        let mut seen = SeenBlockRoots::default();
        let mut pending = vec![(block, root)];
        while let Some((block, root)) = pending.pop() {
            let entry = (block, root);
            if !seen.insert(entry) {
                continue;
            }
            behind.push(entry);
            for &(_, source) in &self.incoming[self.incoming_range(block)] {
                let predecessor = &self.machine.blocks[source];
                if let Some(before) = root_before_edge(self.machine, block, predecessor, root) {
                    pending.push((predecessor.id, before));
                }
            }
        }
        if behind.len() > 1 && !behind.is_sorted() {
            behind.sort_unstable();
        }
        StorageNames { behind }
    }
}

/// Inline-16 -> open-addressed deduplication set for `(BlockId, PlaceId)` pairs
/// visited during `StoragePredecessors::storage_names`.
#[derive(Default)]
struct SeenBlockRoots {
    inline: Vec<(BlockId, PlaceId)>, // Linear scan while `<= INLINE_LIMIT`; drained into `slots` on promotion.
    slots: Option<std::sync::Arc<[Option<(BlockId, PlaceId)>]>>, // Power-of-two open-addressed table, grown at 75% load.
    occupied: usize,
}

impl SeenBlockRoots {
    const INLINE_LIMIT: usize = 16;

    #[inline]
    fn mix_entry(entry: (BlockId, PlaceId)) -> usize {
        let mut mixed =
            entry.0.get().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ entry.1.get().rotate_left(17);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    #[cold]
    fn promote_or_grow(&mut self, next_slot_count: usize) {
        let mut next_slots = vec![None; next_slot_count];
        let mask = next_slot_count - 1;
        if let Some(previous) = self.slots.take() {
            for entry in previous.iter().flatten().copied() {
                let mut slot_index = Self::mix_entry(entry) & mask;
                while next_slots[slot_index].is_some() {
                    slot_index = (slot_index + 1) & mask;
                }
                next_slots[slot_index] = Some(entry);
            }
        } else {
            for entry in self.inline.drain(..) {
                let mut slot_index = Self::mix_entry(entry) & mask;
                while next_slots[slot_index].is_some() {
                    slot_index = (slot_index + 1) & mask;
                }
                next_slots[slot_index] = Some(entry);
            }
        }
        self.slots = Some(std::sync::Arc::from(next_slots));
    }

    fn insert(&mut self, entry: (BlockId, PlaceId)) -> bool {
        if self.slots.is_none() {
            if self.inline.contains(&entry) {
                return false;
            }
            self.inline.push(entry);
            self.occupied += 1;
            if self.inline.len() > Self::INLINE_LIMIT {
                self.promote_or_grow((Self::INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        if let Some(slots) = &self.slots
            && (self.occupied + 1) * 4 > slots.len() * 3
        {
            self.promote_or_grow(slots.len() * 2);
        }
        let slots = std::sync::Arc::get_mut(self.slots.as_mut().expect("promoted slots exist"))
            .expect("SeenBlockRoots slots uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_index = Self::mix_entry(entry) & mask;
        loop {
            match slots[slot_index] {
                Some(existing) if existing == entry => return false,
                Some(_) => slot_index = (slot_index + 1) & mask,
                None => {
                    slots[slot_index] = Some(entry);
                    self.occupied += 1;
                    return true;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::SeenBlockRoots;
    use semantic_vocabulary::{BlockId, PlaceId};

    #[test]
    fn seen_block_roots_promotes_past_inline_threshold() {
        let mut seen = SeenBlockRoots::default();
        for step in (1u64..=32u64).rev() {
            let entry = (BlockId::new(step).unwrap(), PlaceId::new(step * 3).unwrap());
            assert!(seen.insert(entry));
            assert!(!seen.insert(entry));
        }
        assert!(seen.slots.is_some());
        for step in 1u64..=32u64 {
            let entry = (BlockId::new(step).unwrap(), PlaceId::new(step * 3).unwrap());
            assert!(!seen.insert(entry));
        }
    }
}
