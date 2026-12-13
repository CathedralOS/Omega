use semantic_vocabulary::{CallingSignatureId, ScalarApplicationId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub use terminal_psi::layouts::record_storage::{foreign_opaque_carrier, foreign_record_storage};

// One pair of masks covers the first 64 declaration rows. Reserve the
// remaining blocks only on the first visit outside that inline block.
#[derive(Clone, Copy, Default)]
struct VisitBlock {
    entered: u64,
    complete: u64,
}

struct StorageVisits {
    first: VisitBlock,
    remaining: Vec<VisitBlock>,
    rows: usize,
}

enum Visit {
    New,
    Active,
    Complete,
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
            Visit::Complete
        } else if block.entered & bit != 0 {
            Visit::Active
        } else {
            block.entered |= bit;
            Visit::New
        }
    }

    fn finish(&mut self, slot: usize) {
        self.block(slot).complete |= 1u64 << (slot % 64);
    }
}

pub(crate) fn foreign_storage_extent_dependencies(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = StructuralTypeId>,
    target: &str,
) -> Result<Vec<ScalarApplicationId>, String> {
    enum Frame<'module> {
        Enter(StructuralTypeId),
        Finish(usize),
        Fields {
            remaining: std::slice::Iter<'module, terminal_psi::StructuralFieldDeclaration>,
            selected: terminal_psi::layouts::record_storage::ForeignRecordStorage<'module>,
        },
    }
    let mut roots = roots.into_iter();
    let Some(first_root) = roots.next() else {
        return Ok(Vec::new());
    };
    let catalog = &module.types.structural_types;
    let mut visits = StorageVisits::new(catalog.len());
    let mut applications = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    for root in std::iter::once(first_root).chain(roots) {
        stack.push(Frame::Enter(root));
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Finish(slot) => visits.finish(slot),
                Frame::Fields {
                    mut remaining,
                    selected,
                } => {
                    // Resume this record only after the current child's subtree.
                    // The pending stack grows with depth even for very wide records.
                    for field in remaining.by_ref() {
                        if field.relevance.is_erased() {
                            continue;
                        }
                        let storage = selected.field(field)?;
                        if storage
                            .as_ref()
                            .and_then(|storage| storage.stored_scalar())
                            .is_none()
                            && let terminal_psi::StructuralFieldType::Structural(child) =
                                field.field_type
                        {
                            stack.push(Frame::Fields {
                                remaining,
                                selected,
                            });
                            stack.push(Frame::Enter(child));
                            break;
                        }
                    }
                }
                Frame::Enter(subject) => {
                    let slot = terminal_psi::types::structural_type_position(catalog, subject)
                        .ok_or("boundary value has no canonical storage declaration")?;
                    match visits.enter(slot) {
                        Visit::Complete => continue,
                        Visit::Active => {
                            return Err(
                                "recursive by-value Terminal data has no finite boundary shape"
                                    .into(),
                            );
                        }
                        Visit::New => {}
                    }
                    let declaration = &catalog[slot];
                    stack.push(Frame::Finish(slot));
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
                                stack.push(Frame::Fields {
                                    remaining: fields.iter(),
                                    selected,
                                });
                            }
                            StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. } => {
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
    let catalog = &module.types.structural_types;
    let root = terminal_psi::types::structural_type_position(catalog, record)
        .ok_or("callback backing root has no retained storage declaration")?;
    let mut visits = StorageVisits::new(catalog.len());
    storage_has_slots(module, target, root, &mut visits, 0)
}

fn storage_has_slots(
    module: &TerminalModule,
    target: &str,
    slot: usize,
    visits: &mut StorageVisits,
    depth: usize,
) -> Result<bool, String> {
    let catalog = &module.types.structural_types;
    let declaration = &catalog[slot];
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Ok(false);
    };
    let recursive = "canonical callback storage has a recursive inline record path";
    if depth >= 128 {
        return Err(recursive.into());
    }
    match visits.enter(slot) {
        Visit::Active => return Err(recursive.into()),
        Visit::Complete => return Ok(false),
        Visit::New => {}
    }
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
        return Ok(true);
    }
    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
        if let Some(child) = field.field_type.as_structural() {
            let child_slot = terminal_psi::types::structural_type_position(catalog, child)
                .ok_or("callback inline field has no retained storage declaration")?;
            if storage_has_slots(module, target, child_slot, visits, depth + 1)? {
                return Ok(true);
            }
        }
    }
    visits.finish(slot);
    Ok(false)
}

#[cfg(test)]
mod tests;
