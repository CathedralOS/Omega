// Binds target pointer and case-tag carrier facts onto `ReferenceStorageGeometry`
// queries for value-image encoding, decoding, and view compatibility checks.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{ScalarApplicationId, StructuralTypeId, TargetCarrierLayout};
use terminal_psi::{StructuralPathSegment, TargetLayoutInput};
use terminal_semantics::{ReferenceStorageGeometry, ReferenceStorageRegion, StorageGeometryError};

#[derive(Clone, Copy)]
pub(crate) struct ImageGeometry<'execution, 'program> {
    pub(super) execution: &'execution TerminalExecution<'program>,
    carriers: Result<Option<TargetCarrierLayout>, StorageGeometryError>, // Deferred carrier error so target-independent queries still succeed.
}

impl<'execution, 'program> ImageGeometry<'execution, 'program> {
    pub(crate) fn new(
        execution: &'execution TerminalExecution<'program>,
        target: Option<&TargetLayoutInput>,
    ) -> Result<Self, TerminalInterpretError> {
        let carriers = target
            .map(|target| {
                Self::carrier_layout(
                    target.pointer_size,
                    target.pointer_alignment,
                    target.case_tag_size,
                    target.case_tag_alignment,
                )
            })
            .transpose()
            .map_err(|_| malformed())?;
        Ok(Self {
            execution,
            carriers: Ok(carriers),
        })
    }

    pub(crate) fn for_execution(execution: &'execution TerminalExecution<'program>) -> Self {
        let carriers = execution
            .program
            .target_layouts
            .as_ref()
            .map(|layouts| {
                let target = layouts.target_facts();
                Self::carrier_layout(
                    target.pointer_size,
                    target.pointer_alignment,
                    target.case_tag_size,
                    target.case_tag_alignment,
                )
            })
            .transpose();
        Self {
            execution,
            carriers,
        }
    }

    fn carrier_layout(
        pointer_size: u64,
        pointer_alignment: u64,
        case_tag_size: u64,
        case_tag_alignment: u64,
    ) -> Result<TargetCarrierLayout, StorageGeometryError> {
        Ok(TargetCarrierLayout {
            pointer_byte_size: pointer_size,
            pointer_byte_alignment: pointer_alignment,
            descriptor_byte_size: pointer_size
                .checked_mul(2)
                .ok_or(StorageGeometryError::Overflow)?,
            descriptor_byte_alignment: pointer_alignment,
            case_tag_byte_size: case_tag_size,
            case_tag_byte_alignment: case_tag_alignment,
        })
    }

    fn available_carriers(&self) -> Option<TargetCarrierLayout> {
        self.carriers.ok().flatten()
    }

    fn geometry_error(&self, error: StorageGeometryError) -> TerminalInterpretError {
        // Closed, target-independent geometry remains usable even if
        // the admitted profile cannot represent a descriptor. A query
        // that needs carriers retains the actual conversion failure.
        let error = if error == StorageGeometryError::MissingCarrierLayout {
            self.carriers.err().unwrap_or(error)
        } else {
            error
        };
        TerminalInterpretError::ValueImageGeometry(error)
    }

    pub(crate) fn layout(
        &self,
        root: StructuralTypeId,
    ) -> Result<(u64, u64), TerminalInterpretError> {
        self.map_geometry_error(query_geometry!(self, layout(root)))
    }

    pub(crate) fn sum_layout(
        &self,
        root: StructuralTypeId,
    ) -> Result<layout_plans::ConventionalSumGeometry, TerminalInterpretError> {
        self.map_geometry_error(query_geometry!(self, sum_layout(root)))
    }

    pub(crate) fn byte_window_recast(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
    ) -> Option<terminal_semantics::ReferenceByteWindow> {
        query_geometry!(self, byte_window_recast(root, path, reference))
    }

    pub(crate) fn view_source_compatible(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
    ) -> bool {
        self.storage_view_source_compatible(root, path, reference, None)
    }

    pub(crate) fn storage_view_source_compatible(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<semantic_vocabulary::ScalarType>,
    ) -> bool {
        query_geometry!(self, view_source_compatible(root, path, reference, stored))
    }

    pub(crate) fn location_alignment_limit(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<u64> {
        query_geometry!(self, location_alignment_limit(root, path))
    }

    pub(crate) fn region(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<ReferenceStorageRegion> {
        query_geometry!(self, region(root, path))
    }

    fn map_geometry_error<T>(
        &self,
        result: Result<T, StorageGeometryError>,
    ) -> Result<T, TerminalInterpretError> {
        result.map_err(|error| self.geometry_error(error))
    }
}

macro_rules! query_geometry {
    ($self:expr, $method:ident($($arg:expr),* $(,)?)) => {{
        let types = $self.execution.structural_types();
        ReferenceStorageGeometry::new(types, unresolved)
            .with_target_carriers($self.available_carriers())
            .$method($($arg),*)
    }};
}
use query_geometry;

fn unresolved(application: ScalarApplicationId) -> Result<u64, StorageGeometryError> {
    Err(StorageGeometryError::UnresolvedExtent(application))
}
