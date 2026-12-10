use std::ops::Deref;

use abstract_operations::StructuralTypeCatalog;
use arena::NonDenseIdentities;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{
    ClosedIntegerType, ClosedScalarType, IntegerType, ScalarType, StructuralTypeId,
    TargetCarrierLayout,
};
use target::NativeTarget;
use terminal_psi::{
    LayoutApplicationId, StructuralFieldType, StructuralPathSegment, TargetLayoutRealization,
};

pub(crate) struct StructuralTypeLookup<'a> {
    layouts: StructuralLayouts<'a>,
    pub(crate) projections: legalized_operations::native_geometry::NativeGeometry<'a>,
    borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    catalog: &'a StructuralTypeCatalog,
    carriers: TargetCarrierLayout,
    verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
}

impl<'a> StructuralTypeLookup<'a> {
    pub(crate) fn new(
        source: &'a StructuralTypeCatalog,
        target: NativeTarget,
        verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
        borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Self, NonDenseIdentities> {
        Ok(Self {
            layouts: StructuralLayouts::with_storage_inputs(
                source.iter(),
                source.storage_inputs(),
            )?,
            projections:
                legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                    source,
                    source.storage_inputs(),
                    target,
                )?,
            catalog: source,
            borrowed_layouts,
            carriers: runtime_abi::target_carrier_layout(target),
            verified,
        })
    }

    pub(crate) fn permits_extended_arguments(
        &self,
        machine: semantic_vocabulary::MachineId,
    ) -> bool {
        self.verified.is_some_and(|facts| {
            facts.permits_extended_arguments(machine) && facts.assembly_call_plan(machine).is_none()
        })
    }

    pub(crate) fn borrowed_layout(
        &self,
        root: StructuralTypeId,
    ) -> Option<&runtime_abi::NativeBorrowedStorageLayout> {
        self.borrowed_layouts
            .iter()
            .find(|layout| layout.structural_type == root)
    }

    pub(crate) fn closed_scalar(&self, scalar: ScalarType) -> Option<ClosedScalarType> {
        match self.verified {
            Some(input) => input.closed_module().closed_types().scalar(scalar).ok(),
            // Public independent raw-plan metadata has no artifact owner.
            // This central adapter only classifies concrete descriptors.
            None => ClosedScalarType::try_from(scalar).ok(),
        }
    }

    pub(crate) fn closed_integer(&self, integer: IntegerType) -> Option<ClosedIntegerType> {
        let ClosedScalarType::Integer(integer) =
            self.closed_scalar(ScalarType::Integer(integer))?
        else {
            return None;
        };
        Some(integer)
    }

    pub(crate) fn catalog(&self) -> &StructuralTypeCatalog {
        self.catalog
    }

    pub(crate) fn storage_region_source_compatible(
        &self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> bool {
        self.storage_reference_compatible(source, path, reference, stored, false)
    }

    pub(crate) fn storage_reference_compatible(
        &self,
        source: StructuralTypeId,
        path: &[StructuralPathSegment],
        reference: StructuralTypeId,
        stored: Option<ScalarType>,
        byte_window: bool,
    ) -> bool {
        // Current native carriers can differ from portable descriptors.
        // Reuse the shared region and validity checks with physical leaf
        // geometry, rather than reading an earlier module or trusting a
        // source-sized parent when calculating this field's byte offset.
        let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
            self.values().copied(),
            |application| {
                Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                    application,
                ))
            },
        )
        .with_target_carriers(Some(self.carriers))
        .with_record_storage(self);
        if byte_window {
            stored.is_none()
                && geometry
                    .byte_window_recast(source, path, reference)
                    .is_some()
        } else {
            geometry.view_source_compatible(source, path, reference, stored)
        }
    }

    pub(crate) fn subtree(
        &self,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralTypeId> {
        if path.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::Case(_)
            )
        }) {
            return None;
        }
        terminal_semantics::runtime_structural_path_tip(self.layouts.values().copied(), root, path)
            .map(|declaration| declaration.id)
    }
}

impl terminal_semantics::RecordStorageResolver for &StructuralTypeLookup<'_> {
    fn carrier_layout(
        &self,
        owner: StructuralTypeId,
        carrier: &StructuralFieldType,
    ) -> Result<Option<(u64, u64)>, terminal_semantics::StorageGeometryError> {
        let shape = self.layouts.field_shape(carrier, owner).map_err(|error| {
            use calling_conventions::terminal_layout::TerminalLayoutError as Native;
            use terminal_semantics::StorageGeometryError as Geometry;
            match error {
                Native::UnknownStructuralType(id) => Geometry::MissingType(id),
                Native::RecursiveStructuralType(id) => Geometry::RecursiveType(id),
                Native::StructuralTypeTooLarge(_) => Geometry::Overflow,
                Native::UnclosedScalarType(scalar) => Geometry::UnsupportedScalar(scalar),
                Native::UnclosedArrayExtent(id)
                | Native::UnclosedOwnedSequence(id)
                | Native::UnclosedTargetLayout(id)
                | Native::ReentrantLayoutQuery(id) => Geometry::UnresolvedLayout(id),
                Native::InvalidStorageGeometry(id) => Geometry::InvalidRecordStorage(id),
                Native::UnclosedOpaqueRepresentation(id)
                | Native::UnsupportedStructuralSum(id)
                | Native::EmptyStructuralType(id) => Geometry::UnsupportedType(id),
            }
        })?;
        Ok(Some((
            u64::from(shape.byte_size),
            u64::from(shape.alignment),
        )))
    }

    fn realization(
        &self,
        record: StructuralTypeId,
        _application: LayoutApplicationId,
    ) -> Result<&TargetLayoutRealization, terminal_semantics::StorageGeometryError> {
        // This stage's catalog already contains closed physical records.
        // An unresolved application is not permission to fetch its old
        // realization from the retained publication owner.
        Err(terminal_semantics::StorageGeometryError::UnresolvedLayout(
            record,
        ))
    }
}

impl<'a> Deref for StructuralTypeLookup<'a> {
    type Target = StructuralLayouts<'a>;

    fn deref(&self) -> &Self::Target {
        &self.layouts
    }
}
