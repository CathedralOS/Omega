use semantic_vocabulary::{CallingSignatureId, ScalarApplicationId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub use terminal_psi::layouts::record_storage::{foreign_opaque_carrier, foreign_record_storage};

pub(crate) fn foreign_storage_extent_dependencies(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = StructuralTypeId>,
    target: &str,
) -> Result<Vec<ScalarApplicationId>, String> {
    // A row is active from entry until its finish frame runs. Completed
    // rows stay marked across roots so shared children are visited once.
    #[derive(Clone, Copy, Default)]
    struct VisitBlock {
        entered: u64,
        complete: u64,
    }

    enum Frame {
        Enter(StructuralTypeId),
        Finish(usize),
    }
    let mut roots = roots.into_iter();
    let Some(first_root) = roots.next() else {
        return Ok(Vec::new());
    };
    let catalog = &module.types.structural_types;
    let mut inline = [VisitBlock::default()];
    let mut blocks;
    let visits = if catalog.len() <= 64 {
        &mut inline[..]
    } else {
        blocks = vec![VisitBlock::default(); catalog.len().div_ceil(64)];
        &mut blocks[..]
    };
    let mut applications = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    for root in std::iter::once(first_root).chain(roots) {
        stack.push(Frame::Enter(root));
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Finish(slot) => {
                    visits[slot / 64].complete |= 1u64 << (slot % 64);
                }
                Frame::Enter(subject) => {
                    let slot = terminal_psi::types::structural_type_position(catalog, subject)
                        .ok_or("boundary value has no canonical storage declaration")?;
                    let block = &mut visits[slot / 64];
                    let bit = 1u64 << (slot % 64);
                    if block.complete & bit != 0 {
                        continue;
                    }
                    if block.entered & bit != 0 {
                        return Err(
                            "recursive by-value Terminal data has no finite boundary shape".into(),
                        );
                    }
                    block.entered |= bit;
                    let declaration = &catalog[slot];
                    stack.push(Frame::Finish(slot));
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
