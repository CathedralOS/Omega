use super::*;
use crate::descriptor_lifetimes::StructuralTypeIndex;

fn quotient_path_tip(
    types: &StructuralTypeIndex<'_>,
    ty: StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Option<StructuralTypeId>, &'static str> {
    use terminal_psi::{StructuralPathSegment as P, StructuralTypeShape as S};
    let opaque = |ty| types.any_with_id(ty, |row| row.quotient_carrier.is_some());
    let (path, window) = match path.split_last() {
        Some((P::FixedRange { .. }, prefix)) => (prefix, true),
        _ => (path, false),
    };
    let tip = crate::structural::primitive_place::projection_tip_with_policy(
        types,
        ty,
        path,
        |source, segment| {
            !source.is_some_and(opaque)
                && match segment {
                    P::RepresentationView {
                        structural_type, ..
                    } => {
                        !source.is_some_and(|source| contains_quotient_storage(types, source))
                            && !contains_quotient_storage(types, *structural_type)
                    }
                    _ => true,
                }
        },
    )
    .ok_or("structural projection is malformed or crosses an opaque quotient")?;
    if window {
        let selected = tip
            .and_then(|id| types.find(id))
            .ok_or("quotient window has no declared backing")?;
        if opaque(selected.id) || !matches!(selected.shape, S::FixedArray { .. }) {
            return Err("quotient window does not select ordinary array backing");
        }
    }
    Ok(tip)
}

fn contains_quotient_storage(types: &StructuralTypeIndex<'_>, root: StructuralTypeId) -> bool {
    use terminal_psi::{StructuralFieldType as F, StructuralTypeShape as S};
    let children = |fields: &[terminal_psi::StructuralFieldDeclaration]| {
        fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .filter_map(|field| {
                if let F::Structural(child) = field.field_type {
                    Some(child)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>()
    };
    let mut pending = vec![root];
    let mut seen = Vec::new();
    while let Some(id) = pending.pop() {
        if seen.contains(&id) {
            continue;
        }
        seen.push(id);
        let Some(declaration) = types.find(id) else {
            return true;
        };
        if declaration.quotient_carrier.is_some() {
            return true;
        }
        match &declaration.shape {
            S::TypeParameter => return true,
            S::Record { fields, .. } => pending.extend(children(fields)),
            S::Sum { cases } => {
                for case in cases {
                    pending.extend(children(&case.fields));
                }
            }
            S::Mixed { fields, cases } | S::TargetSum { fields, cases, .. } => {
                pending.extend(children(fields));
                for case in cases {
                    pending.extend(children(&case.fields));
                }
            }
            S::FixedArray { element, .. } => pending.push(*element),
            S::Reference { .. }
            | S::ElementView { .. }
            | S::ByteSequence(_)
            | S::PrimitiveScalar(_) => {}
            S::AtomicCell(_) | S::Opaque | S::BorrowingOpaque { .. } => {}
        }
    }
    false
}

pub(crate) fn validate_quotient_opacity(module: &TerminalModule) -> Result<(), &'static str> {
    if module.types.quotients.representations.is_empty() {
        return Ok(());
    }
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    for machine in &module.machines {
        for operation in machine.operations() {
            if let Some(result) = operation.result.structural()
                && types.any_with_id(result.structural_type, |ty| ty.quotient_carrier.is_some())
            {
                let transport = matches!(
                    &operation.kind,
                    OperationKind::StructuralLeafCopy { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::StructuralCaseLeafCopy { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                );
                if !transport {
                    return Err("only licensed minting or whole transport can produce a quotient");
                }
            }
            if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
                let root = quotient_place_type(machine, *source)
                    .ok_or("quotient copy source is absent")?;
                let tip = quotient_path_tip(&types, root, path)?;
                let result = operation
                    .result
                    .structural()
                    .ok_or("quotient copy result is absent")?;
                if tip != Some(result.structural_type)
                    && (tip.is_some_and(|id| {
                        types.any_with_id(id, |ty| ty.quotient_carrier.is_some())
                    }) || types
                        .any_with_id(result.structural_type, |ty| ty.quotient_carrier.is_some()))
                    && quotient_copy_adaptation(module, machine, operation).is_none()
                {
                    return Err("unlicensed nominal quotient copy");
                }
            }
            if let OperationKind::MoveStructuralValue { source } = &operation.kind {
                let root = quotient_place_type(machine, source.place)
                    .ok_or("quotient move source is absent")?;
                let tip = quotient_path_tip(&types, root, &source.path)?;
                if operation
                    .result
                    .structural()
                    .map(|result| result.structural_type)
                    != tip
                {
                    return Err("owned transfer cannot change nominal quotient identity");
                }
            }
            if let OperationKind::StructuralCaseLeafCopy { source, path } = &operation.kind {
                let root = quotient_place_type(machine, *source)
                    .ok_or("quotient case-copy source is absent")?;
                let path = crate::canonical_structural_storage_path(&types, root, path)
                    .ok_or("quotient case-copy path is absent")?;
                quotient_path_tip(&types, root, &path)?;
            }

            for projection in operation.kind.structural_projections() {
                let root = quotient_place_type(machine, projection.root)
                    .ok_or("quotient projection has no declared source")?;
                let tip = quotient_path_tip(&types, root, projection.path)?;
                if !module
                    .types
                    .quotients
                    .representations
                    .iter()
                    .any(|row| Some(row.quotient) == tip)
                {
                    continue;
                }
                let transport = matches!(
                    &operation.kind,
                    OperationKind::StructuralLeafCopy { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::EstablishRecord { .. }
                        | OperationKind::EstablishStructuralCase { .. }
                        | OperationKind::EstablishStructuralArray { .. }
                        | OperationKind::CallStructuralScalar { .. }
                        | OperationKind::CallStructural { .. }
                        | OperationKind::CallStructuralWithScalarArguments { .. }
                        | OperationKind::CallUnit { .. }
                );
                if !transport {
                    return Err("operation observes an opaque quotient value");
                }
            }
        }
        for block in &machine.blocks {
            if let terminal_psi::Terminator::StructuralCase { source, path, .. } = &block.terminator
            {
                let root = quotient_place_type(machine, *source)
                    .ok_or("quotient case source is absent")?;
                let tip = quotient_path_tip(&types, root, path)?;
                if tip.is_some_and(|id| types.any_with_id(id, |ty| ty.quotient_carrier.is_some())) {
                    return Err("case terminator observes an opaque quotient");
                }
            }
        }
    }
    Ok(())
}
