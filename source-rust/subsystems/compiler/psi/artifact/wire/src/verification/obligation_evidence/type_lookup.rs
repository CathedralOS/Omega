use semantic_vocabulary::{PlaceId, StructuralPlaceKind, StructuralTypeId};

pub(super) fn unique_by_id<T, Id: Ord>(rows: &[T], id: Id, key: impl Fn(&T) -> Id) -> Option<&T> {
    let first = rows.first()?;
    let first_key = key(first);
    if id < first_key {
        return None;
    }
    if id == first_key {
        return (!rows.get(1).is_some_and(|next| key(next) == id)).then_some(first);
    }
    let last_index = rows.len() - 1;
    let last = &rows[last_index];
    let last_key = key(last);
    if id > last_key {
        return None;
    }
    if id == last_key {
        return (key(&rows[last_index - 1]) != id).then_some(last);
    }
    if last_index <= 1 {
        return None;
    }
    let position = 1 + rows[1..last_index].partition_point(|row| key(row) < id);
    let row = &rows[position];
    (key(row) == id && !rows.get(position + 1).is_some_and(|next| key(next) == id)).then_some(row)
}

#[derive(Clone, Copy)]
pub(super) enum DenseTypeSlot<'a> {
    Empty,
    Unique(&'a terminal_psi::StructuralTypeDeclaration),
    Duplicate,
}

#[derive(Clone, Copy)]
pub(super) enum DenseCarrierSlot {
    Empty,
    Unique(Option<StructuralTypeId>),
    Duplicate,
}

#[derive(Clone, Copy)]
pub(super) struct EpochValueSlot {
    epoch: u32,
    scalar_type: Option<semantic_vocabulary::ScalarType>,
}

impl EpochValueSlot {
    const EMPTY: Self = Self {
        epoch: 0,
        scalar_type: None,
    };
}

#[derive(Clone, Copy)]
pub(super) struct EpochCarrierSlot {
    epoch: u32,
    slot: DenseCarrierSlot,
}

impl EpochCarrierSlot {
    const EMPTY: Self = Self {
        epoch: 0,
        slot: DenseCarrierSlot::Empty,
    };
}

/// Advances the per-machine lookup epoch, clearing both reusable dense buffers
/// only on the rare `u32` wraparound so `0` always stays the unoccupied sentinel.
pub(super) fn advance_lookup_epoch(
    epoch: &mut u32,
    dense_value_buf: &mut Vec<EpochValueSlot>,
    dense_place_buf: &mut Vec<EpochCarrierSlot>,
) -> u32 {
    let next = epoch.wrapping_add(1);
    if next == 0 {
        dense_value_buf.clear();
        dense_place_buf.clear();
        *epoch = 1;
        1
    } else {
        *epoch = next;
        next
    }
}

pub(super) enum MachineValueTypes<'a> {
    Dense {
        epoch: u32,
        slots: &'a [EpochValueSlot],
    },
    Sorted(terminal_semantics::SortedValueTypes),
}

impl terminal_semantics::ValueTypes for MachineValueTypes<'_> {
    #[inline]
    fn value_type(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<semantic_vocabulary::ScalarType> {
        match self {
            Self::Dense { epoch, slots } => slots
                .get(value.get() as usize)
                .filter(|slot| slot.epoch == *epoch)
                .and_then(|slot| slot.scalar_type),
            Self::Sorted(sorted) => sorted.value_type(value),
        }
    }
}

pub(super) enum MachineCarrierLookup<'a> {
    Dense {
        epoch: u32,
        slots: &'a [EpochCarrierSlot],
    },
    Sorted(&'a [(PlaceId, Option<StructuralTypeId>)]),
}

impl MachineCarrierLookup<'_> {
    #[inline]
    pub(super) fn lookup(&self, place: PlaceId) -> Option<StructuralTypeId> {
        match self {
            Self::Dense { epoch, slots } => match slots
                .get(place.get() as usize)
                .filter(|slot| slot.epoch == *epoch)
                .map(|slot| slot.slot)
            {
                Some(DenseCarrierSlot::Unique(ty)) => ty,
                Some(DenseCarrierSlot::Empty | DenseCarrierSlot::Duplicate) | None => None,
            },
            Self::Sorted(rows) => unique_by_id(rows, place, |(id, _)| *id).and_then(|(_, ty)| *ty),
        }
    }
}

const MAX_DENSE_VALUE_ID: u64 = 65_536;
const MAX_DENSE_PLACE_ID: u64 = 65_536;
const MAX_DENSE_TYPE_ID: u64 = 65_536;

pub(super) fn build_dense_structural_types<'a>(
    rows: &[&'a terminal_psi::StructuralTypeDeclaration],
) -> Vec<DenseTypeSlot<'a>> {
    let max_id = rows
        .iter()
        .map(|row| row.id.get())
        .filter(|&raw| raw <= MAX_DENSE_TYPE_ID)
        .max()
        .unwrap_or(0) as usize;
    if max_id == 0 {
        return Vec::new();
    }
    let mut dense = vec![DenseTypeSlot::Empty; max_id + 1];
    for &row in rows {
        let raw = row.id.get() as usize;
        if raw < dense.len() {
            dense[raw] = match dense[raw] {
                DenseTypeSlot::Empty => DenseTypeSlot::Unique(row),
                DenseTypeSlot::Unique(_) | DenseTypeSlot::Duplicate => DenseTypeSlot::Duplicate,
            };
        }
    }
    dense
}

pub(super) fn populate_machine_value_types<'a>(
    machine: &terminal_psi::TerminalMachine,
    body: Option<(
        &terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    )>,
    epoch: u32,
    dense_buf: &'a mut Vec<EpochValueSlot>,
) -> Option<MachineValueTypes<'a>> {
    let mut overflow = false;
    let mut insert = |id: semantic_vocabulary::ValueId,
                      scalar_type: semantic_vocabulary::ScalarType|
     -> Result<bool, ()> {
        let raw = id.get();
        if raw > MAX_DENSE_VALUE_ID {
            return Ok(true);
        }
        let slot = raw as usize;
        if slot >= dense_buf.len() {
            dense_buf.resize(slot + 1, EpochValueSlot::EMPTY);
        }
        if dense_buf[slot].epoch == epoch {
            return Err(());
        }
        dense_buf[slot] = EpochValueSlot {
            epoch,
            scalar_type: Some(scalar_type),
        };
        Ok(false)
    };
    if let Some((slab, span)) = body {
        'slab: {
            for value in machine
                .parameters
                .iter()
                .chain(&machine.contract.erased_scalar_formals)
            {
                if insert(value.id, value.scalar_type).ok()? {
                    overflow = true;
                    break 'slab;
                }
            }
            for (position, row) in slab.blocks(span).iter().enumerate() {
                let fields = slab.block_fields(span, position);
                for value in fields.parameters.iter().chain(fields.erased_scalar_formals) {
                    if insert(value.id, value.scalar_type).ok()? {
                        overflow = true;
                        break 'slab;
                    }
                }
                for operation in slab.block_ops(row) {
                    if let terminal_psi::machines::body_slab::ResultFields::Scalar(value) =
                        operation.header(slab).result
                        && insert(value.id, value.scalar_type).ok()?
                    {
                        overflow = true;
                        break 'slab;
                    }
                }
            }
        }
        if overflow {
            let mut all = Vec::new();
            all.extend(
                machine
                    .parameters
                    .iter()
                    .chain(&machine.contract.erased_scalar_formals)
                    .map(|value| (value.id, value.scalar_type)),
            );
            for (position, row) in slab.blocks(span).iter().enumerate() {
                let fields = slab.block_fields(span, position);
                all.extend(
                    fields
                        .parameters
                        .iter()
                        .chain(fields.erased_scalar_formals)
                        .map(|value| (value.id, value.scalar_type)),
                );
                for operation in slab.block_ops(row) {
                    if let terminal_psi::machines::body_slab::ResultFields::Scalar(value) =
                        operation.header(slab).result
                    {
                        all.push((value.id, value.scalar_type));
                    }
                }
            }
            return terminal_semantics::SortedValueTypes::new(all).map(MachineValueTypes::Sorted);
        }
    } else {
        for value in crate::foundation_validation::values(machine) {
            if insert(value.id, value.scalar_type).ok()? {
                overflow = true;
                break;
            }
        }
        if overflow {
            return terminal_semantics::SortedValueTypes::new(
                crate::foundation_validation::values(machine)
                    .map(|value| (value.id, value.scalar_type))
                    .collect(),
            )
            .map(MachineValueTypes::Sorted);
        }
    }
    Some(MachineValueTypes::Dense {
        epoch,
        slots: dense_buf.as_slice(),
    })
}

pub(super) fn populate_machine_places<'a>(
    machine: &terminal_psi::TerminalMachine,
    body: Option<(
        &terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    )>,
    epoch: u32,
    dense_buf: &'a mut Vec<EpochCarrierSlot>,
    sorted_buf: &'a mut Vec<(PlaceId, Option<StructuralTypeId>)>,
) -> MachineCarrierLookup<'a> {
    let max_place = machine
        .structural_places
        .iter()
        .map(|place| place.id.get())
        .max()
        .unwrap_or(0);
    if max_place == 0 || max_place > MAX_DENSE_PLACE_ID {
        *sorted_buf = machine_place_types(machine, body);
        return MachineCarrierLookup::Sorted(sorted_buf.as_slice());
    }
    let needs_parameters = machine.structural_places.iter().any(|place| {
        matches!(
            place.kind,
            StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. }
        )
    });
    let mut parameters = Vec::new();
    if needs_parameters {
        parameters.reserve(machine.structural_parameters.len());
        for parameter in &machine.structural_parameters {
            parameters.push((
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
                Some(parameter.structural_type),
            ));
        }
        if let Some((slab, span)) = body {
            for block_position in 0..slab.blocks(span).len() {
                let fields = slab.block_fields(span, block_position);
                for (position, parameter) in fields.structural_parameters.iter().enumerate() {
                    parameters.push((
                        parameter.place,
                        StructuralPlaceKind::BlockParameter {
                            block: fields.id,
                            position: parameter.position,
                        },
                        (usize::try_from(parameter.position).ok() == Some(position))
                            .then_some(parameter.structural_type),
                    ));
                }
            }
        } else {
            for block in &machine.blocks {
                for (position, parameter) in block.structural_parameters.iter().enumerate() {
                    parameters.push((
                        parameter.place,
                        StructuralPlaceKind::BlockParameter {
                            block: block.id,
                            position: parameter.position,
                        },
                        (usize::try_from(parameter.position).ok() == Some(position))
                            .then_some(parameter.structural_type),
                    ));
                }
            }
        }
        if parameters.len() > 1 && !parameters.is_sorted_by_key(|(place, _, _)| *place) {
            parameters.sort_unstable_by_key(|(place, _, _)| *place);
        }
    }
    let needed_len = max_place as usize + 1;
    if dense_buf.len() < needed_len {
        dense_buf.resize(needed_len, EpochCarrierSlot::EMPTY);
    }
    for place in &machine.structural_places {
        let declaration = match place.kind {
            StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. } => {
                unique_by_id(&parameters, place.id, |(id, _, _)| *id)
                    .filter(|(_, kind, _)| *kind == place.kind)
                    .and_then(|(_, _, ty)| *ty)
            }
            StructuralPlaceKind::Result => machine
                .result
                .structural()
                .filter(|result| result.place == place.id)
                .map(|result| result.structural_type),
            StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => {
                place.kind.produced_structural_type()
            }
        };
        let slot = place.id.get() as usize;
        if dense_buf[slot].epoch != epoch {
            dense_buf[slot] = EpochCarrierSlot {
                epoch,
                slot: DenseCarrierSlot::Unique(declaration),
            };
        } else {
            dense_buf[slot].slot = DenseCarrierSlot::Duplicate;
        }
    }
    MachineCarrierLookup::Dense {
        epoch,
        slots: dense_buf.as_slice(),
    }
}

// Evidence queries share one sorted declaration roster across machines. Each
// view resolves only its result and element before checking their relation.
pub(super) fn structural_types_by_id<'types, 'index>(
    types: &'types [terminal_psi::StructuralTypeDeclaration],
    index: &'index std::sync::OnceLock<Vec<&'types terminal_psi::StructuralTypeDeclaration>>,
) -> &'index [&'types terminal_psi::StructuralTypeDeclaration] {
    index.get_or_init(|| {
        let mut rows = types.iter().collect::<Vec<_>>();
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.id) {
            rows.sort_unstable_by_key(|row| row.id);
        }
        rows
    })
}

#[derive(Clone, Copy)]
pub(super) struct IndexedStructuralTypes<'a> {
    pub(super) rows: &'a [&'a terminal_psi::StructuralTypeDeclaration],
    pub(super) dense: &'a [DenseTypeSlot<'a>],
}

impl<'a> IndexedStructuralTypes<'a> {
    #[inline]
    pub(super) fn unique_row(
        self,
        id: StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        let raw = id.get() as usize;
        if let Some(&slot) = self.dense.get(raw) {
            return match slot {
                DenseTypeSlot::Unique(row) => Some(row),
                DenseTypeSlot::Empty | DenseTypeSlot::Duplicate => None,
            };
        }
        if let Ok(position) = usize::try_from(id.get() - 1)
            && let Some(&row) = self.rows.get(position)
            && row.id == id
        {
            let prev_dup = position > 0 && self.rows[position - 1].id == id;
            let next_dup = self
                .rows
                .get(position + 1)
                .is_some_and(|next| next.id == id);
            return (!prev_dup && !next_dup).then_some(row);
        }
        unique_by_id(self.rows, id, |row| row.id).copied()
    }
}

impl<'a> terminal_semantics::StructuralDeclarations<'a> for IndexedStructuralTypes<'a> {
    fn find_declaration(
        &self,
        id: StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if let Ok(position) = usize::try_from(id.get() - 1)
            && let Some(&row) = self.rows.get(position)
            && row.id == id
            && (position == 0 || self.rows[position - 1].id != id)
        {
            return Some(row);
        }
        let start = self.rows.partition_point(|row| row.id < id);
        self.rows.get(start).filter(|row| row.id == id).copied()
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&terminal_psi::StructuralTypeDeclaration) -> bool,
    ) -> bool {
        if let Ok(position) = usize::try_from(id.get() - 1)
            && let Some(&row) = self.rows.get(position)
            && row.id == id
            && (position == 0 || self.rows[position - 1].id != id)
            && !self
                .rows
                .get(position + 1)
                .is_some_and(|next| next.id == id)
        {
            return predicate(row);
        }
        let start = self.rows.partition_point(|row| row.id < id);
        self.rows[start..]
            .iter()
            .take_while(|row| row.id == id)
            .any(|row| predicate(row))
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        self.unique_row(id)
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        terminal_psi::types::representation_views::declaration(
            self.rows.iter().copied(),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &terminal_psi::StructuralFieldDeclaration,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        let carrier = field.inline_carrier?;
        let row = self.unique_row(carrier)?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(row), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &terminal_psi::StructuralFieldType,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration> {
        if let terminal_psi::StructuralFieldType::Structural(id) = field_type {
            let row = self.unique_row(*id)?;
            return field_type.leaf_declaration(std::iter::once(row));
        }
        field_type.leaf_declaration(self.rows.iter().copied())
    }
}

pub(super) fn machine_place_types(
    machine: &terminal_psi::TerminalMachine,
    body: Option<(
        &terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    )>,
) -> Vec<(PlaceId, Option<StructuralTypeId>)> {
    let mut parameters = machine
        .structural_parameters
        .iter()
        .map(|parameter| {
            (
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
                Some(parameter.structural_type),
            )
        })
        .collect::<Vec<_>>();
    if let Some((slab, span)) = body {
        for block_position in 0..slab.blocks(span).len() {
            let fields = slab.block_fields(span, block_position);
            parameters.extend(fields.structural_parameters.iter().enumerate().map(
                |(position, parameter)| {
                    (
                        parameter.place,
                        StructuralPlaceKind::BlockParameter {
                            block: fields.id,
                            position: parameter.position,
                        },
                        (usize::try_from(parameter.position).ok() == Some(position))
                            .then_some(parameter.structural_type),
                    )
                },
            ));
        }
    } else {
        for block in &machine.blocks {
            parameters.extend(block.structural_parameters.iter().enumerate().map(
                |(position, parameter)| {
                    (
                        parameter.place,
                        StructuralPlaceKind::BlockParameter {
                            block: block.id,
                            position: parameter.position,
                        },
                        (usize::try_from(parameter.position).ok() == Some(position))
                            .then_some(parameter.structural_type),
                    )
                },
            ));
        }
    }
    if parameters.len() > 1 && !parameters.is_sorted_by_key(|(place, _, _)| *place) {
        parameters.sort_unstable_by_key(|(place, _, _)| *place);
    }
    let mut places = machine
        .structural_places
        .iter()
        .map(|place| {
            let declaration = match place.kind {
                StructuralPlaceKind::Parameter { .. }
                | StructuralPlaceKind::BlockParameter { .. } => {
                    unique_by_id(&parameters, place.id, |(id, _, _)| *id)
                        .filter(|(_, kind, _)| *kind == place.kind)
                        .and_then(|(_, _, ty)| *ty)
                }
                StructuralPlaceKind::Result => machine
                    .result
                    .structural()
                    .filter(|result| result.place == place.id)
                    .map(|result| result.structural_type),
                StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => {
                    place.kind.produced_structural_type()
                }
            };
            (place.id, declaration)
        })
        .collect::<Vec<_>>();
    if places.len() > 1 && !places.is_sorted_by_key(|(place, _)| *place) {
        places.sort_unstable_by_key(|(place, _)| *place);
    }
    places
}
