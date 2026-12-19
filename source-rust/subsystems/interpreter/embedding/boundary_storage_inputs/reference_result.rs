// Validates host-returned captured references (`TerminalEffectResult::CapturedReference`)
// against declared borrowed input regions, post-mutation case activity, and normal qualifications.

use super::{BoundaryStorageInputs, structural_buffer::TerminalBoundaryReferenceSelection};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::reference::PreparedReference;
use crate::storage::structural_storage::contents::StorageLeafKind;
use terminal_psi::{StructuralAccess, StructuralPathSegment, TerminalDynamicReferenceRegion};

impl BoundaryStorageInputs {
    pub(crate) fn require_result_captures(
        &self,
        regions: &[TerminalDynamicReferenceRegion],
    ) -> Result<(), TerminalInterpretError> {
        for region in regions {
            let terminal_psi::TerminalDynamicReferenceOrigin::Parameter { argument_index } =
                region.origin
            else {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "host reference result requires captured input storage",
                ));
            };
            if !region.path.is_empty()
                || !self.reference_inputs.iter().any(|capture| {
                    capture.argument_index == argument_index as usize
                        && capture.access != StructuralAccess::Owned
                        && crate::storage::reference::access_covers(capture.access, region.access)
                })
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "host reference result has no admitted borrowed input capture",
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn prepare_reference_result(
        &self,
        execution: &TerminalExecution,
        regions: &[TerminalDynamicReferenceRegion],
        exact_capture: bool,
        result: &terminal_psi::StructuralOperationResult,
        selection: &TerminalBoundaryReferenceSelection,
        identity_cursor: &mut Option<u64>,
    ) -> Result<PreparedReference, TerminalInterpretError> {
        // When `exact_capture` is set, the boundary contract requires returning
        // the captured input root verbatim with no sub-path projection.
        if exact_capture && !selection.path.is_empty() {
            return Err(malformed());
        }
        let selected = super::reference_outputs::source(selection, &self.reference_inputs)?;
        let types = execution.structural_types();
        let terminal_psi::StructuralTypeShape::Reference { access, .. } =
            types.get(&result.structural_type).ok_or(malformed())?.shape
        else {
            return Err(malformed());
        };
        if selection.access != access
            || !crate::storage::reference::access_covers(selected.access, access)
        {
            return Err(malformed());
        }
        let relative = terminal_semantics::canonical_structural_storage_path(
            types,
            selected.referent.structural_type,
            &selection.path,
        )
        .ok_or(malformed())?;
        let allowed = regions.iter().any(|region| {
            if !region.path.is_empty()
                || region.access != access
                || region.origin
                    != (terminal_psi::TerminalDynamicReferenceOrigin::Parameter {
                        argument_index: selected.argument_index as u32,
                    })
            {
                return false;
            }
            let prefix = terminal_semantics::reference_source_storage_path(
                types,
                selected.referent.structural_type,
                &region.source_path,
            );
            relative.starts_with(prefix)
        });
        if !allowed {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host reference result exceeds its public input regions",
            ));
        }
        let source_binding = self
            .structural
            .iter()
            .find(|binding| binding.argument_index == selected.argument_index);
        if let Some(binding) = source_binding {
            let leaves = binding.completed_leaves.as_deref().ok_or(malformed())?;
            let prefix_end = relative
                .iter()
                .position(|step| matches!(step, StructuralPathSegment::Referent))
                .unwrap_or(relative.len());
            let case_paths = leaves
                .iter()
                .filter_map(|leaf| match leaf.kind {
                    StorageLeafKind::Case { case, .. } => {
                        let path = terminal_semantics::canonical_structural_storage_path(
                            types,
                            selected.referent.structural_type,
                            &leaf.path,
                        )?;
                        Some((path, case))
                    }
                    StorageLeafKind::Scalar { .. }
                    | StorageLeafKind::Opaque { .. }
                    | StorageLeafKind::ByteField { .. }
                    | StorageLeafKind::ByteArray { .. }
                    | StorageLeafKind::EmptyScalarArray { .. } => None,
                })
                .collect::<Vec<_>>();
            let active = crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active(
                &types,
                selected.referent.structural_type,
                &relative[..prefix_end],
                &|prefix| {
                    case_paths
                        .iter()
                        .find(|(path, _)| path == prefix)
                        .map(|(_, case)| *case)
                },
            )?;
            if !active {
                return Err(malformed());
            }
        }
        let mut argument = selected.source_argument.clone();
        argument.path.extend(relative);
        argument.access = access;
        let actual = execution.resolve_live_projection(argument.place, &argument.path, access)?;
        if selected.access != StructuralAccess::SharedBorrow {
            let normal =
                source_binding.map_or(&[][..], |binding| binding.normal_qualifications.as_slice());
            if !execution.normal_qualifications_cover(
                &actual,
                &actual.qualifications,
                &actual.projected_qualifications,
                normal,
            )? {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "host reference result lacks exact normal qualification preservation",
                ));
            }
        }
        execution.capture_reference(
            &argument,
            result.structural_type,
            &result.projected_qualifications,
            None,
            identity_cursor,
        )
    }
}
