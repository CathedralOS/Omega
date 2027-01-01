// Foreign calling-ABI storage traversal: determines which target-dependent
// `ScalarApplicationId` array extents a calling signature depends on and
// whether a callback-backing record transitively holds any private callback
// slots for a given target.
//
// Both walks use iterative explicit stacks (`Frame` for extent dependencies,
// `CallbackCursorStack` with 16 inline frames for callback slots) and a
// two-bit-per-row `StorageVisits` bitset (`entered`, `complete`) so deep
// structural graphs never overflow the call stack and cycles are caught as
// `Visit::Active`. In `callback_slots`, clearing `entered` while setting
// `complete` encodes a positive `has_slots` result without allocating a third
// bitmask per 64-row block.
//
// Scope boundary: this module only inspects by-value boundary storage, opaque
// carrier selections, target-layout field overrides, and private callback
// demands. Only a single-case sum with no payload storage has a tag-only ABI.

use semantic_vocabulary::{CallingSignatureId, ScalarApplicationId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub use terminal_psi::layouts::record_storage::{
    foreign_opaque_carrier, foreign_record_storage, foreign_sum_storage,
};

// One pair of masks covers the first 64 declaration rows. Reserve the
// remaining blocks only on the first visit outside that inline block.
#[derive(Clone, Copy, Default)]
struct VisitBlock {
    entered: u64, // While `!complete`, bit = active on stack; once `complete`, bit == 0 encodes `has_slots = true`.
    complete: u64, // Bit set once the catalog row's subtree has been fully checked.
}

struct StorageVisits {
    first: VisitBlock,          // Inline block for catalog slots 0..64.
    remaining: Vec<VisitBlock>, // Lazily allocated on the first visit at slot >= 64.
    rows: usize,
}

enum Visit {
    New,
    Active,
    Complete { has_slots: bool },
}

impl StorageVisits {
    fn new(rows: usize) -> Self {
        Self {
            first: VisitBlock::default(),
            remaining: Vec::new(),
            rows,
        }
    }

    fn block(&mut self, slot: usize) -> &mut VisitBlock {
        if slot < 64 {
            return &mut self.first;
        }
        if self.remaining.is_empty() {
            self.remaining = vec![VisitBlock::default(); self.rows.div_ceil(64) - 1];
        }
        &mut self.remaining[slot / 64 - 1]
    }

    fn enter(&mut self, slot: usize) -> Visit {
        let bit = 1u64 << (slot % 64);
        let block = self.block(slot);
        if block.complete & bit != 0 {
            Visit::Complete {
                has_slots: block.entered & bit == 0,
            }
        } else if block.entered & bit != 0 {
            Visit::Active
        } else {
            block.entered |= bit;
            Visit::New
        }
    }

    // Completed rows no longer need an active mark. Clearing it records
    // a positive callback result without a third mask per block.
    fn finish_with_slots(&mut self, slot: usize) {
        let bit = 1u64 << (slot % 64);
        let block = self.block(slot);
        block.entered &= !bit;
        block.complete |= bit;
    }

    fn finish(&mut self, slot: usize) {
        self.block(slot).complete |= 1u64 << (slot % 64);
    }
}

// Check the entire layout before following a child. A missing live field
// takes precedence over errors in a nested type.
fn push_target_scalars(
    masks: &mut Vec<u64>,
    fields: &[terminal_psi::StructuralFieldDeclaration],
    selected: &terminal_psi::layouts::record_storage::ForeignRecordStorage<'_>,
) -> Result<(), String> {
    masks.reserve(fields.len().div_ceil(64));
    for block in fields.chunks(64) {
        let mut mask = 0u64;
        for (position, field) in block.iter().enumerate() {
            if !field.relevance.is_erased()
                && selected
                    .field_ref(field)?
                    .is_some_and(|storage| storage.stored_scalar().is_some())
            {
                mask |= 1u64 << position;
            }
        }
        masks.push(mask);
    }
    Ok(())
}

fn push_target_sum_scalars(
    masks: &mut Vec<u64>,
    common: &[terminal_psi::StructuralFieldDeclaration],
    cases: &[terminal_psi::StructuralCaseDeclaration],
    selected: &terminal_psi::layouts::record_storage::ForeignSumStorage<'_>,
) -> Result<usize, String> {
    let total_fields = common.len() + cases.iter().map(|case| case.fields.len()).sum::<usize>();
    let words = total_fields.div_ceil(64);
    let start = masks.len();
    masks.resize(start + words, 0);
    for (flat_index, field) in common
        .iter()
        .chain(cases.iter().flat_map(|case| case.fields.iter()))
        .enumerate()
    {
        if !field.relevance.is_erased()
            && selected
                .field_ref(field)?
                .is_some_and(|storage| storage.stored_scalar().is_some())
        {
            masks[start + flat_index / 64] |= 1u64 << (flat_index % 64);
        }
    }
    Ok(words)
}

fn next_extent_child(
    fields: &[terminal_psi::StructuralFieldDeclaration],
    next_field: usize,
    target_scalars: &[u64],
) -> Option<(usize, StructuralTypeId)> {
    for (position, field) in fields.iter().enumerate().skip(next_field) {
        let terminal_psi::StructuralFieldType::Structural(child) = field.field_type else {
            continue;
        };
        if field.relevance.is_erased() {
            continue;
        }
        let scalar = if target_scalars.is_empty() {
            field
                .storage
                .as_ref()
                .and_then(|storage| storage.stored_scalar())
                .is_some()
        } else {
            target_scalars[position / 64] & (1u64 << (position % 64)) != 0
        };
        if !scalar {
            return Some((position, child));
        }
    }
    None
}

pub(crate) fn foreign_storage_extent_dependencies(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = StructuralTypeId>,
    target: &str,
) -> Result<Vec<ScalarApplicationId>, String> {
    enum Frame {
        Enter(StructuralTypeId),
        Finish(usize),
        Fields {
            slot: usize,
            next_field: usize,
        },
        SumFields {
            slot: usize,
            case_cursor: usize,
            next_field: usize,
            flat_base: usize,
            mask_words: usize,
        },
    }
    let mut roots = roots.into_iter();
    let Some(first_root) = roots.next() else {
        return Ok(Vec::new());
    };
    let catalog = &module.types.structural_types;
    let mut visits = StorageVisits::new(catalog.len());
    let mut applications = Vec::new();
    let mut stack = Vec::new();
    // Each active target layout owns a suffix of the mask stack. Ordinary
    // records already carry their storage decisions in the field table.
    let mut target_scalars: Vec<u64> = Vec::new();
    for root in std::iter::once(first_root).chain(roots) {
        stack.push(Frame::Enter(root));
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Finish(slot) => visits.finish(slot),
                Frame::Fields { slot, next_field } => {
                    let StructuralTypeShape::Record { fields, storage } = &catalog[slot].shape
                    else {
                        unreachable!("field cursors are installed only for records");
                    };
                    let target_layout = matches!(
                        storage,
                        terminal_psi::StructuralRecordStorage::TargetLayout(_)
                    );
                    let mask_start = if target_layout {
                        target_scalars.len() - fields.len().div_ceil(64)
                    } else {
                        target_scalars.len()
                    };
                    let child =
                        next_extent_child(fields, next_field, &target_scalars[mask_start..]);
                    if let Some((position, child)) = child {
                        stack.push(Frame::Fields {
                            slot,
                            next_field: position + 1,
                        });
                        stack.push(Frame::Enter(child));
                    } else {
                        target_scalars.truncate(mask_start);
                        visits.finish(slot);
                    }
                }
                Frame::SumFields {
                    slot,
                    mut case_cursor,
                    mut next_field,
                    mut flat_base,
                    mask_words,
                } => {
                    let StructuralTypeShape::TargetSum { fields, cases, .. } = &catalog[slot].shape
                    else {
                        unreachable!("sum field cursors are installed only for target sums");
                    };
                    let mask_start = target_scalars.len() - mask_words;
                    let mut next_child = None;
                    while case_cursor <= cases.len() {
                        let current_fields = if case_cursor == 0 {
                            fields.as_slice()
                        } else {
                            cases[case_cursor - 1].fields.as_slice()
                        };
                        for (position, field) in current_fields.iter().enumerate().skip(next_field)
                        {
                            let terminal_psi::StructuralFieldType::Structural(child) =
                                field.field_type
                            else {
                                continue;
                            };
                            if field.relevance.is_erased() {
                                continue;
                            }
                            let flat_index = flat_base + position;
                            let scalar = target_scalars[mask_start + flat_index / 64]
                                & (1u64 << (flat_index % 64))
                                != 0;
                            if !scalar {
                                next_child = Some((case_cursor, position + 1, flat_base, child));
                                break;
                            }
                        }
                        if next_child.is_some() {
                            break;
                        }
                        flat_base += current_fields.len();
                        case_cursor += 1;
                        next_field = 0;
                    }
                    if let Some((cursor, next, base, child)) = next_child {
                        stack.push(Frame::SumFields {
                            slot,
                            case_cursor: cursor,
                            next_field: next,
                            flat_base: base,
                            mask_words,
                        });
                        stack.push(Frame::Enter(child));
                    } else {
                        target_scalars.truncate(mask_start);
                        visits.finish(slot);
                    }
                }
                Frame::Enter(subject) => {
                    let slot = terminal_psi::types::structural_type_position(catalog, subject)
                        .ok_or("boundary value has no canonical storage declaration")?;
                    match visits.enter(slot) {
                        Visit::Complete { .. } => continue,
                        Visit::Active => {
                            return Err(
                                "recursive by-value Terminal data has no finite boundary shape"
                                    .into(),
                            );
                        }
                        Visit::New => {}
                    }
                    let declaration = &catalog[slot];
                    if let Some((_, selected)) = foreign_opaque_carrier(module, declaration)? {
                        stack.push(Frame::Finish(slot));
                        stack.push(Frame::Enter(selected.carrier));
                    } else {
                        match &declaration.shape {
                            StructuralTypeShape::TypeParameter => {
                                return Err(
                                    "a boundary value requires a specialized storage type".into()
                                );
                            }
                            StructuralTypeShape::Opaque
                            | StructuralTypeShape::BorrowingOpaque { .. } => {
                                return Err(
                                    "opaque boundary value has no selected storage representation"
                                        .into(),
                                );
                            }
                            StructuralTypeShape::PrimitiveScalar(_)
                            | StructuralTypeShape::AtomicCell(_)
                            | StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::ByteSequence(_)
                            | StructuralTypeShape::ElementView { .. } => visits.finish(slot),
                            StructuralTypeShape::FixedArray { element, length } => {
                                if let terminal_psi::ArrayExtent::Application(application) = length
                                {
                                    applications.push(*application);
                                }
                                stack.push(Frame::Finish(slot));
                                stack.push(Frame::Enter(*element));
                            }
                            StructuralTypeShape::Record { fields, storage } => {
                                let selected =
                                    foreign_record_storage(module, subject, *storage, target)?;
                                if matches!(
                                    storage,
                                    terminal_psi::StructuralRecordStorage::TargetLayout(_)
                                ) {
                                    push_target_scalars(&mut target_scalars, fields, &selected)?;
                                }
                                stack.push(Frame::Fields {
                                    slot,
                                    next_field: 0,
                                });
                            }
                            StructuralTypeShape::TargetSum {
                                fields,
                                cases,
                                storage,
                            } => {
                                let selected =
                                    foreign_sum_storage(module, subject, storage, target)?;
                                let mask_words = push_target_sum_scalars(
                                    &mut target_scalars,
                                    fields,
                                    cases,
                                    &selected,
                                )?;
                                stack.push(Frame::SumFields {
                                    slot,
                                    case_cursor: 0,
                                    next_field: 0,
                                    flat_base: 0,
                                    mask_words,
                                });
                            }
                            StructuralTypeShape::Sum { .. }
                                if declaration
                                    .shape
                                    .sole_case_tag(|id| module.structural_type(id))
                                    .is_some() =>
                            {
                                visits.finish(slot)
                            }
                            StructuralTypeShape::Sum { .. } | StructuralTypeShape::Mixed { .. } => {
                                return Err("case data is not yet classifiable as a boundary value; pass it by reference".into());
                            }
                        }
                    }
                }
            }
        }
    }
    if applications.len() > 1 && applications.windows(2).any(|pair| pair[0] >= pair[1]) {
        applications.sort_unstable();
        applications.dedup();
    }
    Ok(applications)
}

pub fn calling_abi_extent_dependencies(
    module: &TerminalModule,
    declaration: CallingSignatureId,
    target: &str,
) -> Result<Vec<ScalarApplicationId>, String> {
    let storage = module
        .calling_abi_signature(declaration)
        .ok_or("calling extent query lost its declaration")?
        .storage
        .as_ref()
        .map_err(ToString::to_string)?;
    if storage.result.is_none() && storage.parameters.is_empty() {
        return Ok(Vec::new());
    }
    // Validate callback storage before following any extent roots. Keep just
    // the decisions for backing parameters, in their original order.
    let mut callbacks = StorageVisits::new(module.types.structural_types.len());
    let mut parents = CallbackCursorStack::default();
    let mut first_callback_mask = 0u64;
    let mut remaining_callback_masks = Vec::new();
    for (position, parameter) in storage.parameters.iter().enumerate() {
        let Some(backing) = parameter.callback_backing else {
            continue;
        };
        if !callback_slots(module, target, backing, &mut callbacks, &mut parents)? {
            continue;
        }
        let bit = 1u64 << (position % 64);
        if position < 64 {
            first_callback_mask |= bit;
        } else {
            if remaining_callback_masks.is_empty() {
                remaining_callback_masks = vec![0u64; storage.parameters.len().div_ceil(64) - 1];
            }
            remaining_callback_masks[position / 64 - 1] |= bit;
        }
    }
    let parameters = storage
        .parameters
        .iter()
        .enumerate()
        .flat_map(|(position, parameter)| {
            let owned =
                (parameter.access == StructuralAccess::Owned).then_some(parameter.structural_type);
            let backing = parameter.callback_backing.filter(|_| {
                let word = if position < 64 {
                    first_callback_mask
                } else {
                    remaining_callback_masks
                        .get(position / 64 - 1)
                        .copied()
                        .unwrap_or_default()
                };
                word & (1u64 << (position % 64)) != 0
            });
            owned.into_iter().chain(backing)
        });
    foreign_storage_extent_dependencies(
        module,
        storage.result.into_iter().chain(parameters),
        target,
    )
}

// Keep short paths inline. Only active parents need a cursor, regardless of
// how many sibling fields a record has.
#[derive(Clone, Copy, Default)]
struct CallbackCursor {
    slot: usize,
    next_field: usize,
}

#[derive(Default)]
struct CallbackCursorStack {
    inline: [CallbackCursor; 16],
    inline_count: usize,
    overflow: Vec<CallbackCursor>,
}

impl CallbackCursorStack {
    fn push(&mut self, cursor: CallbackCursor) {
        if self.inline_count < self.inline.len() {
            self.inline[self.inline_count] = cursor;
            self.inline_count += 1;
        } else {
            self.overflow.push(cursor);
        }
    }

    fn pop(&mut self) -> Option<CallbackCursor> {
        if let Some(cursor) = self.overflow.pop() {
            return Some(cursor);
        }
        self.inline_count = self.inline_count.checked_sub(1)?;
        Some(self.inline[self.inline_count])
    }
}

pub fn callback_storage_has_slots(
    module: &TerminalModule,
    target: &str,
    record: StructuralTypeId,
) -> Result<bool, String> {
    let mut visits = StorageVisits::new(module.types.structural_types.len());
    callback_slots(
        module,
        target,
        record,
        &mut visits,
        &mut CallbackCursorStack::default(),
    )
}

fn callback_slots(
    module: &TerminalModule,
    target: &str,
    record: StructuralTypeId,
    visits: &mut StorageVisits,
    parents: &mut CallbackCursorStack,
) -> Result<bool, String> {
    let catalog = &module.types.structural_types;
    let root = terminal_psi::types::structural_type_position(catalog, record)
        .ok_or("callback backing root has no retained storage declaration")?;
    if !matches!(catalog[root].shape, StructuralTypeShape::Record { .. }) {
        return Ok(false);
    }
    if let Visit::Complete { has_slots } = visits.enter(root) {
        return Ok(has_slots);
    }
    let mut cursor = CallbackCursor {
        slot: root,
        next_field: 0,
    };
    'walk: loop {
        let CallbackCursor { slot, next_field } = cursor;
        let declaration = &catalog[slot];
        let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
            unreachable!("callback cursors are only installed for records");
        };
        if next_field == 0 {
            let native = module
                .layouts
                .native_layouts
                .record(declaration.id)
                .ok_or("callback backing record lost its native layout association")?;
            if module
                .layouts
                .native_layouts
                .for_target(native, target)?
                .is_some_and(|row| !row.report.private_callback_demands.is_empty())
            {
                break 'walk;
            }
        }
        for (position, field) in fields.iter().enumerate().skip(next_field) {
            if field.relevance.is_erased() {
                continue;
            }
            let Some(child) = field.field_type.as_structural() else {
                continue;
            };
            let child_slot = terminal_psi::types::structural_type_position(catalog, child)
                .ok_or("callback inline field has no retained storage declaration")?;
            if !matches!(
                catalog[child_slot].shape,
                StructuralTypeShape::Record { .. }
            ) {
                continue;
            }
            match visits.enter(child_slot) {
                Visit::Active => {
                    return Err(
                        "canonical callback storage has a recursive inline record path".into(),
                    );
                }
                Visit::Complete { has_slots: false } => continue,
                Visit::Complete { has_slots: true } => break 'walk,
                Visit::New => {}
            }
            parents.push(CallbackCursor {
                slot,
                next_field: position + 1,
            });
            cursor = CallbackCursor {
                slot: child_slot,
                next_field: 0,
            };
            continue 'walk;
        }
        visits.finish(slot);
        let Some(parent) = parents.pop() else {
            return Ok(false);
        };
        cursor = parent;
    }
    // A demand is reachable from every active ancestor. Completed siblings
    // keep their own negative answer for later parameters.
    visits.finish_with_slots(cursor.slot);
    while let Some(parent) = parents.pop() {
        visits.finish_with_slots(parent.slot);
    }
    Ok(true)
}

#[cfg(test)]
mod tests;
