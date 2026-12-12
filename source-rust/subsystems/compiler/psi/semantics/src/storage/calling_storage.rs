use semantic_vocabulary::{CallingSignatureId, ScalarApplicationId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub use terminal_psi::layouts::record_storage::{foreign_opaque_carrier, foreign_record_storage};

pub(crate) fn foreign_storage_extent_dependencies(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = StructuralTypeId>,
    target: &str,
) -> Result<Vec<ScalarApplicationId>, String> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Visit {
        Unseen,
        Active,
        Complete,
    }
    #[derive(Clone, Copy)]
    enum Frame {
        Enter(StructuralTypeId),
        Finish(StructuralTypeId),
    }
    let mut roots = roots.into_iter();
    let Some(first_root) = roots.next() else {
        return Ok(Vec::new());
    };
    let catalog = &module.types.structural_types;
    let dense_slot = |id: StructuralTypeId| -> Option<usize> {
        let slot = usize::try_from(id.get()).ok()?.checked_sub(1)?;
        catalog
            .get(slot)
            .is_some_and(|row| row.id == id)
            .then_some(slot)
    };
    let mut dense_state = vec![Visit::Unseen; catalog.len()];
    let mut sparse_state: Vec<(StructuralTypeId, Visit)> = Vec::new();
    let mut applications = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    for root in std::iter::once(first_root).chain(roots) {
        stack.push(Frame::Enter(root));
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Finish(subject) => {
                    if let Some(slot) = dense_slot(subject) {
                        dense_state[slot] = Visit::Complete;
                    } else if let Ok(pos) =
                        sparse_state.binary_search_by_key(&subject, |(id, _)| *id)
                    {
                        sparse_state[pos].1 = Visit::Complete;
                    }
                }
                Frame::Enter(subject) => {
                    let state = if let Some(slot) = dense_slot(subject) {
                        dense_state[slot]
                    } else {
                        sparse_state
                            .binary_search_by_key(&subject, |(id, _)| *id)
                            .map_or(Visit::Unseen, |pos| sparse_state[pos].1)
                    };
                    match state {
                        Visit::Complete => continue,
                        Visit::Active => {
                            return Err(
                                "recursive by-value Terminal data has no finite boundary shape"
                                    .into(),
                            );
                        }
                        Visit::Unseen => {}
                    }
                    let declaration = module
                        .structural_type(subject)
                        .ok_or("boundary value has no canonical storage declaration")?;
                    if let Some(slot) = dense_slot(subject) {
                        dense_state[slot] = Visit::Active;
                    } else if sparse_state
                        .last()
                        .is_none_or(|(last_id, _)| *last_id < subject)
                    {
                        sparse_state.push((subject, Visit::Active));
                    } else if let Err(pos) =
                        sparse_state.binary_search_by_key(&subject, |(id, _)| *id)
                    {
                        sparse_state.insert(pos, (subject, Visit::Active));
                    }
                    stack.push(Frame::Finish(subject));
                    let children_start = stack.len();
                    if let Some((_, selected)) = foreign_opaque_carrier(module, declaration)? {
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
                            | StructuralTypeShape::ElementView { .. } => {}
                            StructuralTypeShape::FixedArray { element, length } => {
                                if let terminal_psi::ArrayExtent::Application(application) = length
                                {
                                    applications.push(*application);
                                }
                                stack.push(Frame::Enter(*element));
                            }
                            StructuralTypeShape::Record { fields, storage } => {
                                let selected =
                                    foreign_record_storage(module, subject, *storage, target)?;
                                for field in
                                    fields.iter().filter(|field| !field.relevance.is_erased())
                                {
                                    let storage = selected.field(field)?;
                                    if storage
                                        .as_ref()
                                        .and_then(|storage| storage.stored_scalar())
                                        .is_none()
                                        && let terminal_psi::StructuralFieldType::Structural(child) =
                                            field.field_type
                                    {
                                        stack.push(Frame::Enter(child));
                                    }
                                }
                            }
                            StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. } => {
                                return Err("case data is not yet classifiable as a boundary value; pass it by reference".into());
                            }
                        }
                    }
                    if stack.len() > children_start + 1 {
                        stack[children_start..].reverse();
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
        .map_err(Clone::clone)?;
    if storage.result.is_none() && storage.parameters.is_empty() {
        return Ok(Vec::new());
    }
    let mut roots =
        Vec::with_capacity(usize::from(storage.result.is_some()) + storage.parameters.len());
    roots.extend(storage.result);
    for parameter in &storage.parameters {
        if parameter.access == StructuralAccess::Owned {
            roots.push(parameter.structural_type);
        }
        if let Some(backing) = parameter.callback_backing
            && callback_storage_has_slots(module, target, backing)?
        {
            roots.push(backing);
        }
    }
    foreign_storage_extent_dependencies(module, roots, target)
}

pub fn callback_storage_has_slots(
    module: &TerminalModule,
    target: &str,
    record: StructuralTypeId,
) -> Result<bool, String> {
    let declaration = module
        .structural_type(record)
        .ok_or("callback backing root has no retained storage declaration")?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Ok(false);
    };
    let native = module
        .layouts
        .native_layouts
        .record(record)
        .ok_or("callback backing record lost its native layout association")?;
    if module
        .layouts
        .native_layouts
        .for_target(native, target)?
        .is_some_and(|row| !row.report.private_callback_demands.is_empty())
    {
        return Ok(true);
    }
    if !fields
        .iter()
        .any(|field| !field.relevance.is_erased() && field.field_type.as_structural().is_some())
    {
        return Ok(false);
    }
    let mut active = vec![record];
    let mut clear_records = Vec::new();
    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
        if let Some(child) = field.field_type.as_structural() {
            let child_declaration = module
                .structural_type(child)
                .ok_or("callback inline field has no retained storage declaration")?;
            if let StructuralTypeShape::Record {
                fields: child_fields,
                ..
            } = &child_declaration.shape
                && storage_has_slots(
                    module,
                    target,
                    child,
                    child_fields,
                    &mut active,
                    &mut clear_records,
                )?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

fn storage_has_slots(
    module: &TerminalModule,
    target: &str,
    record: StructuralTypeId,
    fields: &[terminal_psi::StructuralFieldDeclaration],
    active: &mut Vec<StructuralTypeId>,
    clear_records: &mut Vec<StructuralTypeId>,
) -> Result<bool, String> {
    if active.len() >= 128 || active.contains(&record) {
        return Err("canonical callback storage has a recursive inline record path".into());
    }
    if clear_records.binary_search(&record).is_ok() {
        return Ok(false);
    }
    let native = module
        .layouts
        .native_layouts
        .record(record)
        .ok_or("callback backing record lost its native layout association")?;
    if module
        .layouts
        .native_layouts
        .for_target(native, target)?
        .is_some_and(|row| !row.report.private_callback_demands.is_empty())
    {
        return Ok(true);
    }
    active.push(record);
    let result = (|| {
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            if let Some(child) = field.field_type.as_structural() {
                let child_declaration = module
                    .structural_type(child)
                    .ok_or("callback inline field has no retained storage declaration")?;
                if let StructuralTypeShape::Record {
                    fields: child_fields,
                    ..
                } = &child_declaration.shape
                    && storage_has_slots(
                        module,
                        target,
                        child,
                        child_fields,
                        active,
                        clear_records,
                    )?
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    })();
    active.pop();
    if matches!(result, Ok(false)) {
        if clear_records.last().is_none_or(|last| *last < record) {
            clear_records.push(record);
        } else if let Err(pos) = clear_records.binary_search(&record) {
            clear_records.insert(pos, record);
        }
    }
    result
}

#[cfg(test)]
mod tests;
