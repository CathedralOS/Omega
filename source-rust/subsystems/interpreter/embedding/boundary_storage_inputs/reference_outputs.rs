// Validates and stages host-written reference outputs (`replace_reference` and
// `replace_reference_address`) against declared lifetime dependencies and active cases.

use super::structural_buffer::{ReferenceOutputWrite, TerminalBoundaryReferenceSelection};
use super::{CapturedReferenceInput, StructuralLoanBinding, TerminalBoundaryStorageBuffer};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::case_membership::active_projected_qualifications;
use crate::engine::execution::TerminalExecution;
use crate::storage::record::storage::ConstructorStorage;
use crate::storage::structural_storage::contents::StorageLeafKind;
use std::sync::Arc;
use terminal_psi::{
    BoundaryLifetimeDependency, BoundaryMachineDeclaration, BoundaryReferenceDestination,
    StructuralAccess, StructuralPathQualification, StructuralPathSegment, StructuralTypeShape,
};

pub(crate) fn source<'captured>(
    selection: &TerminalBoundaryReferenceSelection,
    captures: &'captured [CapturedReferenceInput],
) -> Result<&'captured CapturedReferenceInput, TerminalInterpretError> {
    let mut matching = captures.iter().filter(|capture| {
        capture.argument_index == selection.argument_index
            && Arc::ptr_eq(&capture.identity, &selection.identity)
    });
    let selected = matching.next().ok_or(malformed())?;
    if matching.next().is_some() {
        return Err(malformed());
    }
    Ok(selected)
}

pub(crate) fn stage(
    execution: &TerminalExecution,
    declaration: &BoundaryMachineDeclaration,
    buffers: &[TerminalBoundaryStorageBuffer],
    bindings: &mut [StructuralLoanBinding],
    captures: &[CapturedReferenceInput],
    identity_cursor: &mut Option<u64>,
) -> Result<(), TerminalInterpretError> {
    if declaration.reference_outputs.is_empty() {
        if buffers.iter().any(|buffer| matches!(buffer, TerminalBoundaryStorageBuffer::Structural(buffer) if !buffer.references.is_empty())) {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant("boundary has an undeclared reference output request"));
    }
        return Ok(());
    }
    let types = execution.structural_types();
    for output in &declaration.reference_outputs {
        let BoundaryReferenceDestination::Parameter(index) = output.destination;
        if bindings
            .iter()
            .filter(|binding| binding.argument_index == index as usize)
            .count()
            != 1
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary reference output has no unique captured destination",
            ));
        }
    }
    let mut staged = Vec::new();
    let mut request_count = 0usize;
    for (binding_index, binding) in bindings.iter().enumerate() {
        let mut matching = buffers.iter().filter_map(|buffer| match buffer {
            TerminalBoundaryStorageBuffer::Structural(buffer)
                if buffer.argument_index == binding.argument_index
                    && Arc::ptr_eq(&buffer.identity, &binding.identity) =>
            {
                Some(buffer)
            }
            TerminalBoundaryStorageBuffer::Scalar(_)
            | TerminalBoundaryStorageBuffer::Structural(_)
            | TerminalBoundaryStorageBuffer::ByteView(_) => None,
        });
        let buffer = matching.next().ok_or(malformed())?;
        if matching.next().is_some() {
            return Err(malformed());
        }
        request_count = request_count
            .checked_add(buffer.references.len())
            .ok_or(malformed())?;
        let destination_index = u32::try_from(binding.argument_index).map_err(|_| malformed())?;
        let mut outputs = declaration
            .reference_outputs
            .iter()
            .filter(|output| {
                output.destination == BoundaryReferenceDestination::Parameter(destination_index)
            })
            .peekable();
        if outputs.peek().is_none() {
            continue;
        }
        let leaves = binding.completed_leaves.as_deref().ok_or(malformed())?;
        let cases = leaves
            .iter()
            .filter_map(|leaf| match &leaf.kind {
                StorageLeafKind::Case { case, .. } => Some((leaf, *case)),
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Opaque { .. }
                | StorageLeafKind::ByteField { .. }
                | StorageLeafKind::ByteArray { .. }
                | StorageLeafKind::EmptyScalarArray { .. } => None,
            })
            .map(|(leaf, case)| {
                terminal_semantics::canonical_structural_storage_path(
                    types,
                    binding.referent.structural_type,
                    &leaf.path,
                )
                .map(|path| (path, case))
                .ok_or(malformed())
            })
            .collect::<Result<Vec<_>, _>>()?;
        for output in outputs {
            let endpoint = terminal_semantics::runtime_structural_path_tip(
                types,
                binding.referent.structural_type,
                &output.path,
            )
            .ok_or(malformed())?;
            let StructuralTypeShape::Reference { access, .. } = endpoint.shape else {
                return Err(malformed());
            };
            if access != output.access || binding.access != StructuralAccess::MutableBorrow {
                return Err(malformed());
            }
            let active = crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active(
            &types, binding.referent.structural_type, &output.path,
            &|prefix| cases.iter().find(|(path, _)| path == prefix).map(|(_, case)| *case),
        )?;
            if !active {
                continue;
            }
            let mut requests = buffer
                .references
                .iter()
                .filter(|request| request.path == output.path);
            let request = requests.next().ok_or(malformed())?;
            if requests.next().is_some() {
                return Err(malformed());
            }
            let selected = source(&request.source, captures)?;
            if request.source.access != output.access
                || !crate::storage::reference::access_covers(selected.access, output.access)
            {
                return Err(malformed());
            }
            let relative = terminal_semantics::canonical_structural_storage_path(
                types,
                selected.referent.structural_type,
                &request.source.path,
            )
            .ok_or(malformed())?;
            if let Some(source_binding) = bindings
                .iter()
                .find(|binding| binding.argument_index == selected.argument_index)
            {
                let leaves = source_binding
                    .completed_leaves
                    .as_deref()
                    .ok_or(malformed())?;
                let mut source_cases = leaves
                    .iter()
                    .filter_map(|leaf| match &leaf.kind {
                        StorageLeafKind::Case { case, .. } => {
                            let path = terminal_semantics::canonical_structural_storage_path(
                                types,
                                selected.referent.structural_type,
                                &leaf.path,
                            )?;
                            Some((path, *case))
                        }
                        StorageLeafKind::Scalar { .. }
                        | StorageLeafKind::Opaque { .. }
                        | StorageLeafKind::ByteField { .. }
                        | StorageLeafKind::ByteArray { .. }
                        | StorageLeafKind::EmptyScalarArray { .. } => None,
                    })
                    .collect::<Vec<_>>();
                if source_cases.len() > 1
                    && !source_cases.is_sorted_by(|left, right| left.0 <= right.0)
                {
                    source_cases.sort_unstable_by(|left, right| left.0.cmp(&right.0));
                }
                let prefix_end = relative
                    .iter()
                    .position(|step| matches!(step, StructuralPathSegment::Referent))
                    .unwrap_or(relative.len());
                let active = crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active(
                    &types,
                    selected.referent.structural_type,
                    &relative[..prefix_end],
                    &|prefix| {
                        let first = source_cases.first()?;
                        match prefix.cmp(first.0.as_slice()) {
                            std::cmp::Ordering::Less => return None,
                            std::cmp::Ordering::Equal => return Some(first.1),
                            std::cmp::Ordering::Greater => {}
                        }
                        let last_index = source_cases.len() - 1;
                        if last_index == 0 {
                            return None;
                        }
                        let last = &source_cases[last_index];
                        match prefix.cmp(last.0.as_slice()) {
                            std::cmp::Ordering::Greater => return None,
                            std::cmp::Ordering::Equal => return Some(last.1),
                            std::cmp::Ordering::Less => {}
                        }
                        if last_index <= 1 {
                            return None;
                        }
                        source_cases[1..last_index]
                            .binary_search_by(|(path, _)| path.as_slice().cmp(prefix))
                            .ok()
                            .map(|offset| source_cases[offset + 1].1)
                    },
                )?;
                if !active {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "reference output selects storage invalidated by staged input case replacement",
                    ));
                }
            }
            let mut anchor_matches = false;
            for dependency in &output.dependencies {
                let (argument_index, expected_access, path) = match dependency {
                    BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    } => (*argument_index as usize, *access, None),
                    BoundaryLifetimeDependency::Stored {
                        argument_index,
                        path,
                        access,
                    } => (*argument_index as usize, *access, Some(path)),
                };
                let parameter = declaration
                    .structural_parameters
                    .get(argument_index)
                    .ok_or(malformed())?;
                let mut anchor_captures = captures
                    .iter()
                    .filter(|capture| capture.argument_index == argument_index);
                let capture = anchor_captures.next().ok_or(malformed())?;
                if anchor_captures.next().is_some() {
                    return Err(malformed());
                }
                if let Some(path) = path {
                    let tip = terminal_semantics::runtime_structural_path_tip(
                        types,
                        capture.referent.structural_type,
                        path,
                    )
                    .ok_or(malformed())?;
                    if !matches!(tip.shape, StructuralTypeShape::Reference { access, .. } if crate::storage::reference::access_covers(access, expected_access))
                    {
                        return Err(malformed());
                    }
                    let mut full =
                        Vec::with_capacity(capture.source_argument.path.len() + path.len());
                    full.extend_from_slice(&capture.source_argument.path);
                    full.extend_from_slice(path);
                    execution.resolve_live_projection(
                        capture.source_argument.place,
                        &full,
                        StructuralAccess::SharedBorrow,
                    )?;
                } else if capture.access == StructuralAccess::Owned
                    || !crate::storage::reference::access_covers(parameter.access, expected_access)
                {
                    return Err(malformed());
                }
                if argument_index == request.source.argument_index
                    && crate::storage::reference::access_covers(expected_access, output.access)
                {
                    anchor_matches |= match (
                        relative
                            .iter()
                            .rposition(|step| matches!(step, StructuralPathSegment::Referent)),
                        path,
                    ) {
                        (None, None) => selected.access != StructuralAccess::Owned,
                        (Some(position), Some(anchor)) => {
                            &relative[..position] == anchor.as_slice()
                        }
                        _ => false,
                    };
                }
            }
            if !anchor_matches {
                return Err(malformed());
            }
            let mut argument = selected.source_argument.clone();
            let mut combined = Vec::with_capacity(argument.path.len() + relative.len());
            combined.extend_from_slice(&argument.path);
            combined.extend(relative);
            argument.path = combined.into();
            argument.access = output.access;
            let actual =
                execution.resolve_live_projection(argument.place, &argument.path, output.access)?;
            if selected.access != StructuralAccess::SharedBorrow {
                let normal = bindings
                    .iter()
                    .find(|binding| binding.argument_index == selected.argument_index)
                    .map_or(&[][..], |binding| binding.normal_qualifications.as_slice());
                if !execution.normal_qualifications_cover(
                    &actual,
                    &actual.qualifications,
                    &actual.projected_qualifications,
                    normal,
                )? {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "reference output source lacks exact normal qualification preservation",
                    ));
                }
            }
            let required = declaration
                .normal_qualifications
                .iter()
                .filter(|row| row.argument_index == destination_index)
                .filter_map(|row| {
                    row.path.strip_prefix(output.path.as_slice()).map(|path| {
                        StructuralPathQualification {
                            path: path.into(),
                            domain: row.domain,
                        }
                    })
                })
                .collect::<Vec<_>>();
            if required
                .iter()
                .any(|row| !row.path.starts_with(&[StructuralPathSegment::Referent]))
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "reference output cannot establish membership on the descriptor itself",
                ));
            }
            let (required_whole, required_paths) = StructuralPathQualification::select(
                &[],
                &required,
                &[StructuralPathSegment::Referent],
            );
            let required_paths = active_projected_qualifications(
                &types,
                &actual,
                &execution
                    .array_initialization
                    .cases(&execution.structural_cases),
                required_paths,
            )?;
            if required_whole
                .iter()
                .any(|domain| !actual.qualifications.contains(domain))
                || required_paths
                    .iter()
                    .any(|row| !actual.projected_qualifications.contains(row))
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "reference output selected source lacks a declared normal membership",
                ));
            }
            let mut projected = Vec::new();
            StructuralPathQualification::append_under(
                &actual.qualifications,
                &actual.projected_qualifications,
                &[StructuralPathSegment::Referent],
                &mut projected,
            );
            if projected.len() > 1 && !projected.windows(2).all(|pair| pair[0] < pair[1]) {
                if !projected.is_sorted() {
                    projected.sort();
                }
                projected.dedup();
            }
            let captured = execution.capture_reference(
                &argument,
                endpoint.id,
                &projected,
                None,
                identity_cursor,
            )?;
            let mut leaves = leaves.iter().filter_map(|leaf| match &leaf.kind {
                StorageLeafKind::Opaque {
                    destination,
                    declaration,
                } if *declaration == endpoint.id => {
                    let path = terminal_semantics::canonical_structural_storage_path(
                        types,
                        binding.referent.structural_type,
                        &leaf.path,
                    )?;
                    (path == output.path).then_some(destination)
                }
                StorageLeafKind::Scalar { .. }
                | StorageLeafKind::Case { .. }
                | StorageLeafKind::Opaque { .. }
                | StorageLeafKind::ByteField { .. }
                | StorageLeafKind::ByteArray { .. }
                | StorageLeafKind::EmptyScalarArray { .. } => None,
            });
            let destination = leaves.next().ok_or(malformed())?.clone();
            if leaves.next().is_some() {
                return Err(malformed());
            }
            // An address-only rewrite updates the pointer target without
            // reinterpreting the stored scalar representation, so old and new
            // scalar storage carriers must match exactly.
            if request.write == ReferenceOutputWrite::Address {
                let previous = execution.reference_referents.require(&destination)?;
                let stored_scalar = |reference: &crate::storage::reference::ReferenceReferent| {
                    reference
                        .primitive_loan
                        .as_ref()
                        .map(|loan| loan.storage.storage_scalar().unwrap_or(loan.scalar_type))
                };
                let StructuralTypeShape::Reference { referent, .. } = endpoint.shape else {
                    return Err(malformed());
                };
                let primitive = matches!(
                    types.declaration(&referent)?.shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                );
                let old_scalar = stored_scalar(previous);
                let new_scalar = stored_scalar(&captured.referent);
                if old_scalar != new_scalar || (primitive && old_scalar.is_none()) {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "address-only reference output changes its captured scalar storage interpretation",
                    ));
                }
            }
            staged.push((binding_index, destination, captured.referent));
        }
    }
    if request_count != staged.len() {
        return Err(malformed());
    }
    for (index, destination, reference) in staged {
        bindings[index]
            .reference_replacement
            .get_or_insert_with(|| ConstructorStorage::new(execution.account.as_ref()))
            .stage_reference(destination, reference)?;
    }
    Ok(())
}
