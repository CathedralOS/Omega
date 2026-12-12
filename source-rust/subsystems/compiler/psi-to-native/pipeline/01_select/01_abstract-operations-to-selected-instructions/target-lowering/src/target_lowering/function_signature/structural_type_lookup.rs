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
    LayoutApplicationId, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TargetLayoutRealization,
};

pub(crate) struct StructuralTypeLookup<'a> {
    layouts: StructuralLayouts<'a>,
    leaf_types: Vec<&'a StructuralTypeDeclaration>,
    pub(crate) projections: legalized_operations::native_geometry::NativeGeometry<'a>,
    borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    borrowed_layouts_sorted: bool,
    catalog: &'a StructuralTypeCatalog,
    carriers: TargetCarrierLayout,
    verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
}

#[derive(Clone, Copy)]
pub(crate) struct LayoutsDeclarations<'a, 'b> {
    layouts: &'b StructuralLayouts<'a>,
    leaf_types: &'b [&'a StructuralTypeDeclaration],
}

#[derive(Clone, Copy)]
pub(crate) struct StructuralLayoutsDeclarations<'a, 'b> {
    layouts: &'b StructuralLayouts<'a>,
}

impl<'a, 'b> StructuralLayoutsDeclarations<'a, 'b> {
    pub(crate) const fn new(layouts: &'b StructuralLayouts<'a>) -> Self {
        Self { layouts }
    }
}

impl<'a> terminal_semantics::StructuralDeclarations<'a> for StructuralLayoutsDeclarations<'a, '_> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.layouts.get(id).copied()
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.layouts.get(id).copied().is_some_and(predicate)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.layouts.get(id).copied()
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = self.layouts.get(view).copied()?;
        terminal_semantics::representation_view_declaration(
            std::iter::once(declaration),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = self.layouts.get(field.inline_carrier?).copied()?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.layouts.get(*id).copied();
        }
        field_type.leaf_declaration(self.layouts.values().copied())
    }
}

impl<'a> terminal_semantics::StructuralDeclarations<'a> for LayoutsDeclarations<'a, '_> {
    fn find_declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.layouts.get(id).copied()
    }

    fn any_with_id(
        &self,
        id: StructuralTypeId,
        predicate: impl Fn(&StructuralTypeDeclaration) -> bool,
    ) -> bool {
        self.layouts.get(id).copied().is_some_and(predicate)
    }

    fn unique(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        self.layouts.get(id).copied()
    }

    fn representation_view(
        &self,
        view: StructuralTypeId,
        stored: Option<ScalarType>,
    ) -> Option<&'a StructuralTypeDeclaration> {
        let declaration = self.layouts.get(view).copied()?;
        terminal_semantics::representation_view_declaration(
            std::iter::once(declaration),
            view,
            stored,
        )
    }

    fn inline_carrier(
        &self,
        field: &StructuralFieldDeclaration,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if field.relevance.is_erased() {
            return None;
        }
        let carrier = self.layouts.get(field.inline_carrier?).copied()?;
        terminal_semantics::inline_carrier_declaration(std::iter::once(carrier), field)
    }

    fn leaf_declaration(
        &self,
        field_type: &StructuralFieldType,
    ) -> Option<&'a StructuralTypeDeclaration> {
        if let StructuralFieldType::Structural(id) = field_type {
            return self.layouts.get(*id).copied();
        }
        field_type.leaf_declaration(self.leaf_types.iter().copied())
    }
}

impl<'a> StructuralTypeLookup<'a> {
    pub(crate) fn new(
        source: &'a StructuralTypeCatalog,
        target: NativeTarget,
        verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
        borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Self, NonDenseIdentities> {
        let layouts =
            StructuralLayouts::with_storage_inputs(source.iter(), source.storage_inputs())?;
        let leaf_types = layouts
            .values()
            .copied()
            .filter(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::PrimitiveScalar(_) | StructuralTypeShape::ByteSequence(_)
                )
            })
            .collect();
        let borrowed_layouts_sorted =
            borrowed_layouts.is_sorted_by_key(|layout| layout.structural_type);
        Ok(Self {
            layouts,
            leaf_types,
            projections:
                legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                    source,
                    source.storage_inputs(),
                    target,
                )?,
            catalog: source,
            borrowed_layouts,
            borrowed_layouts_sorted,
            carriers: runtime_abi::target_carrier_layout(target),
            verified,
        })
    }

    pub(crate) fn declarations(&self) -> LayoutsDeclarations<'a, '_> {
        LayoutsDeclarations {
            layouts: &self.layouts,
            leaf_types: &self.leaf_types,
        }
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
        if self.borrowed_layouts_sorted {
            self.borrowed_layouts
                .binary_search_by_key(&root, |layout| layout.structural_type)
                .ok()
                .map(|index| &self.borrowed_layouts[index])
        } else {
            self.borrowed_layouts
                .iter()
                .find(|layout| layout.structural_type == root)
        }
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
        let mut geometry =
            terminal_semantics::ReferenceStorageGeometry::new(self.declarations(), |application| {
                Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                    application,
                ))
            })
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
        terminal_semantics::runtime_structural_path_tip(self.declarations(), root, path)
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
