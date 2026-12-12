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
                    } else if let Some(pos) = find_sparse_visit(&sparse_state, subject) {
                        sparse_state[pos].1 = Visit::Complete;
                    }
                }
                Frame::Enter(subject) => {
                    let state = if let Some(slot) = dense_slot(subject) {
                        dense_state[slot]
                    } else {
                        find_sparse_visit(&sparse_state, subject)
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
                    } else {
                        insert_sparse_visit(&mut sparse_state, subject, Visit::Active);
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
    if contains_structural_type_id(clear_records, record) {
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
        insert_unique_structural_type_id(clear_records, record);
    }
    result
}

fn find_sparse_visit<T>(
    sorted: &[(StructuralTypeId, T)],
    target: StructuralTypeId,
) -> Option<usize> {
    let &(first_id, _) = sorted.first()?;
    if target <= first_id {
        return (target == first_id).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last_id = sorted[last_index].0;
    if target >= last_id {
        return (target == last_id).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, |(id, _)| *id)
        .ok()
        .map(|slot| 1 + slot)
}

fn insert_sparse_visit<T>(
    sorted: &mut Vec<(StructuralTypeId, T)>,
    target: StructuralTypeId,
    value: T,
) {
    let Some(&(last_id, _)) = sorted.last() else {
        sorted.push((target, value));
        return;
    };
    match last_id.cmp(&target) {
        std::cmp::Ordering::Less => {
            sorted.push((target, value));
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    match target.cmp(&sorted[0].0) {
        std::cmp::Ordering::Less => {
            sorted.insert(0, (target, value));
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    if last_index <= 1 {
        sorted.insert(1, (target, value));
        return;
    }
    if let Err(pos) = sorted[1..last_index].binary_search_by_key(&target, |(id, _)| *id) {
        sorted.insert(1 + pos, (target, value));
    }
}

fn contains_structural_type_id(sorted: &[StructuralTypeId], target: StructuralTypeId) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = sorted.len() - 1;
    let last = sorted[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(offset) == Some(&target)
    {
        return true;
    }
    sorted[1..last_index].binary_search(&target).is_ok()
}

fn insert_unique_structural_type_id(sorted: &mut Vec<StructuralTypeId>, value: StructuralTypeId) {
    let Some(&last) = sorted.last() else {
        sorted.push(value);
        return;
    };
    match last.cmp(&value) {
        std::cmp::Ordering::Less => {
            sorted.push(value);
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    match value.cmp(&sorted[0]) {
        std::cmp::Ordering::Less => {
            sorted.insert(0, value);
            return;
        }
        std::cmp::Ordering::Equal => return,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = sorted.len() - 1;
    if last_index <= 1 {
        sorted.insert(1, value);
        return;
    }
    if let Err(pos) = sorted[1..last_index].binary_search(&value) {
        sorted.insert(1 + pos, value);
    }
}

#[cfg(test)]
mod tests;
