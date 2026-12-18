// Sparse-field access analysis (`access.sparse_fields`) over a single Psi control cycle.
// For each cyclic component in a machine, we first run `direct_accesses` to
// collect every direct indexed field read or write on a record collection
// (`FixedArray` or `ElementView`). If any operation in the cycle could hide
// unmodelled storage traffic, we decline the entire cycle. Otherwise we group
// the collected accesses by element `StructuralTypeId` — merging across
// distinct collections or block parameters because they can alias — and require
// at least one access whose runtime index participates in a unit-step
// recurrence (`induction::Transfers::steps`). For each qualifying element type,
// `summarize` sums the native byte sizes of the touched live fields and emits a
// finding when the element meets `min_element_size`, at least one live field is
// untouched, and the touched share stays at or below `max_access_percent`.

// Scope boundary: we deliberately fail closed on anything we cannot see
// directly. `BorrowAt`, `CallMachine`, `BoundaryCall`, whole-element reads,
// second-level indirections, non-Jump/Conditional terminators, and projected
// successor storage transfers all abort the cycle rather than risk a false
// sparse-access report. A nested field access charges the entire enclosing
// top-level field.

mod induction;

use super::{Confidence, Config, Evidence, Finding, Origins, Sparse, layout::Layouts};
use semantic_vocabulary::{
    BlockId, OperationId, PlaceId, StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    OperationKind, Psi, StructuralPathSegment as Segment, StructuralTypeShape, TerminalMachine,
    Terminator,
};

struct Access {
    element: StructuralTypeId,
    field: StructuralFieldId,
    index: Option<ValueId>, // `None` for fixed-index accesses; they still count toward touched bytes.
    operation: OperationId,
    block: BlockId,
}

pub(super) fn findings(
    module: &Psi,
    machine: &TerminalMachine,
    cycle: &[BlockId],
    layouts: &Layouts<'_>,
    origins: &dyn Origins,
    config: &Config,
    output: &mut Vec<Finding>,
) -> usize {
    let mut accesses = Vec::new();
    if direct_accesses(module, machine, cycle, &mut accesses).is_none() || accesses.is_empty() {
        return super::timings::bytes(&accesses);
    }
    let mut transfer_peak = 0;
    let transfers = induction::Transfers::collect(machine, cycle, &mut transfer_peak);
    // Even different block parameters or collections can alias. Merge every
    // direct observation of the same element type, including conditional uses.
    accesses.sort_by_key(|access| access.element);
    for group in accesses.chunk_by(|left, right| left.element == right.element) {
        let Some(site) = group.iter().find(|access| {
            access
                .index
                .is_some_and(|index| transfers.steps(index, &mut transfer_peak))
        }) else {
            continue;
        };
        let Some(evidence) = summarize(module, group, cycle[0], layouts, origins, config) else {
            continue;
        };
        output.push(Finding {
            subject_id: machine.id.get(),
            subject: super::machine_name(module, machine, origins),
            location: origins
                .operation_location(machine.id, site.operation)
                .or_else(|| origins.block_location(machine.id, site.block)),
            observation: Confidence::Established,
            advice: Confidence::Heuristic,
            evidence: Evidence::Sparse(evidence),
        });
    }
    super::timings::bytes(&accesses) + transfer_peak
}

fn summarize(
    module: &Psi,
    group: &[Access],
    cycle: BlockId,
    layouts: &Layouts<'_>,
    origins: &dyn Origins,
    config: &Config,
) -> Option<Sparse> {
    let element = group.first()?.element;
    let element_size = layouts.size(element)?;
    if element_size < config.min_element_size {
        return None;
    }
    let record = module.structural_type(element)?;
    let mut fields = Vec::new();
    let mut accessed_bytes = 0u32;
    let mut skipped = false;
    for (ordinal, field) in record.shape.fields().enumerate() {
        if field.relevance.is_erased()
            || matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
        {
            continue;
        }
        if group.iter().any(|access| access.field == field.id) {
            accessed_bytes = accessed_bytes.checked_add(layouts.field_size(element, field.id)?)?;
            fields.push(super::field_name(module, record, ordinal, origins));
        } else {
            skipped = true;
        }
    }
    if !skipped
        || accessed_bytes == 0
        || accessed_bytes >= element_size
        // Cross-multiply in u64 to compare `accessed_bytes / element_size`
        // against `max_access_percent / 100` without integer division rounding.
        || u64::from(accessed_bytes) * 100
            > u64::from(element_size) * u64::from(config.max_access_percent)
    {
        return None;
    }
    Some(Sparse {
        element: element.get(),
        name: super::record_name(module, record, origins),
        cycle: cycle.get(), // :CycleKey
        element_size,
        accessed_bytes,
        fields,
    })
}

// Decline the cycle on unmodelled storage users. In particular, reborrows,
// whole-value copies and structural call arguments can hide additional uses.
fn direct_accesses(
    module: &Psi,
    machine: &TerminalMachine,
    cycle: &[BlockId],
    accesses: &mut Vec<Access>,
) -> Option<()> {
    for &block_id in cycle {
        let block = machine.block(&block_id)?;
        if !matches!(
            block.terminator,
            Terminator::Jump { .. } | Terminator::Conditional { .. }
        ) || block
            .terminator
            .successor_storage_transfers()
            .any(|(_, arguments)| arguments.iter().any(|argument| !argument.path.is_empty()))
        {
            return None;
        }
        for operation in &block.operations {
            let (root, prefix, index, suffix, field) = match &operation.kind {
                // Forwarding a slice to the next block can copy its descriptor
                // without reading any bytes of an element.
                OperationKind::StructuralLeafCopy { source, path }
                    if path.is_empty()
                        && module
                            .structural_type(machine.structural_place_type(*source)?)?
                            .shape
                            .is_borrowed_descriptor() =>
                {
                    continue;
                }
                OperationKind::ElementViewRead {
                    source,
                    index,
                    path,
                    ..
                }
                | OperationKind::ElementViewWrite {
                    destination: source,
                    index,
                    path,
                    ..
                } => (
                    source.place,
                    source.path.as_slice(),
                    Some(*index),
                    path.as_slice(),
                    None,
                ),
                OperationKind::PrimitiveScalarRead { source, path }
                | OperationKind::WriteOnlyPrimitiveStore {
                    destination: source,
                    path,
                    ..
                }
                | OperationKind::StructuralScalarFieldStore {
                    destination: source,
                    path,
                    ..
                } => {
                    let Some(position) = path.iter().position(|segment| {
                        matches!(
                            segment,
                            Segment::RuntimeIndex { .. } | Segment::FixedIndex(_)
                        )
                    }) else {
                        continue;
                    };
                    let field = match operation.kind {
                        OperationKind::StructuralScalarFieldStore { field, .. } => Some(field),
                        _ => None,
                    };
                    (
                        *source,
                        &path[..position],
                        path[position].runtime_index().map(|(index, _)| index),
                        &path[position + 1..],
                        field,
                    )
                }
                OperationKind::ElementViewLength { source }
                | OperationKind::FixedArrayLength { source }
                    if !source.path.iter().any(|segment| {
                        matches!(
                            segment,
                            Segment::RuntimeIndex { .. } | Segment::FixedIndex(_)
                        )
                    }) =>
                {
                    continue;
                }
                other if independent(other) => continue,
                _ => return None,
            };
            let element = collection_element(module, machine, root, prefix)?;
            let StructuralTypeShape::Record { fields, .. } =
                &module.structural_type(element)?.shape
            else {
                continue;
            };
            // A nested read charges the complete enclosing field. A whole
            // element or a second level of indirection ends the analysis.
            let field = match suffix {
                [Segment::Field(identity), tail @ ..]
                    if tail.iter().all(|segment| {
                        matches!(segment, Segment::Field(_) | Segment::FixedIndex(_))
                    }) =>
                {
                    terminal_psi::live_field_by_identity(fields, *identity)?
                }
                [] => terminal_psi::live_field_by_id(fields, field?)?,
                _ => return None,
            };
            accesses.push(Access {
                element,
                field: field.id,
                index,
                operation: operation.id,
                block: block_id,
            });
        }
    }
    Some(())
}

// Indirect or boundary calls can access storage beyond their explicit
// operands. Even a scalar-only signature is insufficient to clear them.
fn independent(kind: &OperationKind) -> bool {
    if matches!(
        kind,
        OperationKind::BorrowAt { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::CallMachine { .. }
    ) {
        return false;
    }
    let mut storage = false;
    kind.visit_storage_uses_with_arguments(|_| true, |_, _| storage = true);
    !storage
}

fn collection_element(
    module: &Psi,
    machine: &TerminalMachine,
    root: PlaceId,
    prefix: &[Segment],
) -> Option<StructuralTypeId> {
    let root_type = machine.structural_place_type(root)?;
    let collection = if prefix.is_empty() {
        module.structural_type(root_type)?
    } else {
        terminal_semantics::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            root_type,
            prefix,
        )?
    };
    match collection.shape {
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => Some(element),
        _ => None,
    }
}

#[test]
fn unknown_boundary_effects_preclude_a_direct_access_summary() {
    let call = OperationKind::BoundaryCall {
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        arguments: Vec::new(),
        structural_arguments: Vec::new(),
        completion_receipts: Vec::new(),
        requirement_obligations: Vec::new(),
    };
    assert!(!independent(&call));
}
