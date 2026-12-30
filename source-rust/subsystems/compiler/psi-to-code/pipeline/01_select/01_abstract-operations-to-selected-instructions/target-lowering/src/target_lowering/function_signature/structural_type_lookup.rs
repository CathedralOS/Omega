// Wraps `StructuralLayouts`, native geometry projections, precomputed
// reference-bearing type sets, and borrowed-storage layouts for fast queries
// during target lowering.

use std::cell::RefCell;
use std::ops::Deref;
use std::rc::Rc;
use std::sync::Arc;

use abstract_operations::StructuralTypeCatalog;
use arena::NonDenseIdentities;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{
    ClosedIntegerType, ClosedScalarType, IntegerType, MachineId, ScalarType, StructuralTypeId,
    TargetCarrierLayout,
};
use target::NativeTarget;
use target_operations::TargetStructuralHomeLayout;
use terminal_psi::{
    LayoutApplicationId, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TargetLayoutRealization,
};

use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};

pub(crate) struct StructuralTypeLookup<'a> {
    layouts: Arc<StructuralLayouts<'a>>,
    leaf_types: Arc<[&'a StructuralTypeDeclaration]>, // Filtered subset of primitive scalar, atomic cell and byte-sequence declarations shared across worker threads.
    reference_bearing_types: Arc<DenseIdSet<StructuralTypeId>>, // Precomputed transitive closure shared across worker threads.
    home_layouts: Arc<DenseIdMap<StructuralTypeId, TargetStructuralHomeLayout>>, // Precomputed value home layouts indexed by structural type.
    machine_signatures: RefCell<
        DenseIdMap<
            MachineId,
            Rc<crate::target_lowering::control_flow::call_signature::PreparedCallSignature>,
        >,
    >, // Worker-local prepared direct-call signatures.
    projections: Option<legalized_operations::native_geometry::NativeGeometry<'a>>, // Present on lowering workers; omitted on ABI-signature workers while preserving covariance in `'a`.
    borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    borrowed_layouts_sorted: bool, // True when `borrowed_layouts` is sorted by `structural_type`, enabling binary search.
    catalog: &'a StructuralTypeCatalog,
    carriers: TargetCarrierLayout,
    verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>, // `None` only in standalone raw-plan tests without an admitted artifact.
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
    #[cfg(test)]
    pub(crate) fn new(
        source: &'a StructuralTypeCatalog,
        target: NativeTarget,
        verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
        borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Self, NonDenseIdentities> {
        Self::build(source, target, verified, borrowed_layouts, true)
    }

    pub(crate) fn new_without_projections(
        source: &'a StructuralTypeCatalog,
        target: NativeTarget,
        verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
        borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Self, NonDenseIdentities> {
        Self::build(source, target, verified, borrowed_layouts, false)
    }

    fn build(
        source: &'a StructuralTypeCatalog,
        target: NativeTarget,
        verified: Option<&'a verified_optimization_input::AdmittedLoweringFacts>,
        borrowed_layouts: &'a [runtime_abi::NativeBorrowedStorageLayout],
        with_projections: bool,
    ) -> Result<Self, NonDenseIdentities> {
        let layouts = Arc::new(StructuralLayouts::with_storage_inputs(
            source.iter(),
            source.storage_inputs(),
        )?);
        let leaf_types: Arc<[&'a StructuralTypeDeclaration]> = layouts
            .values()
            .copied()
            .filter(|declaration| {
                matches!(
                    declaration.shape,
                    StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::ByteSequence(_)
                )
            })
            .collect::<Vec<_>>()
            .into();
        let borrowed_layouts_sorted =
            borrowed_layouts.is_sorted_by_key(|layout| layout.structural_type);
        let reference_bearing_types = Arc::new(compute_reference_bearing_types(&layouts));
        let home_layouts = Arc::new(compute_home_layouts(&layouts));
        let projections = if with_projections {
            Some(
                legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                    source,
                    source.storage_inputs(),
                    target,
                )?,
            )
        } else {
            None
        };
        Ok(Self {
            layouts,
            leaf_types,
            reference_bearing_types,
            home_layouts,
            machine_signatures: RefCell::new(DenseIdMap::new()),
            projections,
            catalog: source,
            borrowed_layouts,
            borrowed_layouts_sorted,
            carriers: runtime_abi::target_carrier_layout(target),
            verified,
        })
    }

    /// Capture immutable tables once for ABI signature workers that never
    /// query storage-view `NativeGeometry` projections.
    pub(crate) fn signature_worker_factory(&self) -> impl Fn() -> Self + Sync + Send + use<'a> {
        let layouts = Arc::clone(&self.layouts);
        let source = self.catalog;
        let leaf_types = Arc::clone(&self.leaf_types);
        let reference_bearing_types = Arc::clone(&self.reference_bearing_types);
        let home_layouts = Arc::clone(&self.home_layouts);
        let borrowed_layouts = self.borrowed_layouts;
        let borrowed_layouts_sorted = self.borrowed_layouts_sorted;
        let verified = self.verified;
        let carriers = self.carriers;
        move || Self {
            layouts: Arc::clone(&layouts),
            leaf_types: Arc::clone(&leaf_types),
            reference_bearing_types: Arc::clone(&reference_bearing_types),
            home_layouts: Arc::clone(&home_layouts),
            machine_signatures: RefCell::new(DenseIdMap::new()),
            projections: None,
            catalog: source,
            borrowed_layouts,
            borrowed_layouts_sorted,
            carriers,
            verified,
        }
    }

    /// Capture immutable tables once. Each lowering worker shares `layouts`
    /// via `Arc` and builds one worker-local `NativeGeometry` reused across
    /// both target lowering and legalization.
    pub(crate) fn worker_factory(
        &self,
        target: NativeTarget,
    ) -> impl Fn() -> Result<Self, NonDenseIdentities> + Sync + Send + use<'a> {
        let layouts = Arc::clone(&self.layouts);
        let source = self.catalog;
        let leaf_types = Arc::clone(&self.leaf_types);
        let reference_bearing_types = Arc::clone(&self.reference_bearing_types);
        let home_layouts = Arc::clone(&self.home_layouts);
        let borrowed_layouts = self.borrowed_layouts;
        let borrowed_layouts_sorted = self.borrowed_layouts_sorted;
        let verified = self.verified;
        let carriers = self.carriers;
        move || {
            Ok(Self {
                layouts: Arc::clone(&layouts),
                leaf_types: Arc::clone(&leaf_types),
                reference_bearing_types: Arc::clone(&reference_bearing_types),
                home_layouts: Arc::clone(&home_layouts),
                machine_signatures: RefCell::new(DenseIdMap::new()),
                projections: Some(
                    legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                        source,
                        source.storage_inputs(),
                        target,
                    )?,
                ),
                catalog: source,
                borrowed_layouts,
                borrowed_layouts_sorted,
                carriers,
                verified,
            })
        }
    }

    #[inline]
    pub(crate) fn layouts(&self) -> &StructuralLayouts<'a> {
        &self.layouts
    }

    #[inline]
    pub(crate) fn projections(&self) -> &legalized_operations::native_geometry::NativeGeometry<'a> {
        self.projections
            .as_ref()
            .expect("lowering lookup must carry initialized NativeGeometry projections")
    }

    #[inline]
    pub(crate) fn call_origins(
        &self,
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
        result: semantic_vocabulary::PlaceId,
        inlined_origins: &abstract_operations::InlinedProvenanceOrigins,
    ) -> Result<Vec<target_operations::TargetDescriptorOrigin>, crate::LoweringError> {
        let Some(facts) = self.verified else {
            return Ok(Vec::new());
        };
        let (origin_machine, origin_operation) =
            inlined_origins.resolve_operation(machine, operation);
        if origin_machine == machine && origin_operation == operation {
            return facts
                .call_origins(machine, operation, result)
                .ok_or(crate::LoweringError::DescriptorCallOrigins {
                    machine,
                    result,
                    reason: "missing admitted structural call",
                })?
                .iter()
                .cloned()
                .map(|origin| {
                    crate::target_lowering::call_result_origins::project(machine, result, origin)
                })
                .collect();
        }
        let origins = facts
            .call_origins_by_operation(origin_machine, origin_operation)
            .ok_or(crate::LoweringError::DescriptorCallOrigins {
                machine,
                result,
                reason: "missing admitted structural call",
            })?;
        if !origins.is_empty() {
            return Err(crate::LoweringError::DescriptorCallOrigins {
                machine,
                result,
                reason: "inlined structural call carries unremapped descriptor origins",
            });
        }
        Ok(Vec::new())
    }

    pub(crate) fn contains_reference(&self, root: StructuralTypeId) -> bool {
        self.reference_bearing_types.contains(&root)
    }

    #[inline]
    pub(crate) fn home_layout(
        &self,
        structural_type: StructuralTypeId,
    ) -> Option<&TargetStructuralHomeLayout> {
        self.home_layouts.get(&structural_type)
    }

    #[inline]
    pub(crate) fn machine_signature(
        &self,
        machine: MachineId,
    ) -> Option<Rc<crate::target_lowering::control_flow::call_signature::PreparedCallSignature>>
    {
        self.machine_signatures.borrow().get(&machine).cloned()
    }

    #[inline]
    pub(crate) fn record_machine_signature(
        &self,
        machine: MachineId,
        signature: Rc<crate::target_lowering::control_flow::call_signature::PreparedCallSignature>,
    ) {
        self.machine_signatures
            .borrow_mut()
            .insert(machine, signature);
    }

    #[inline]
    pub(crate) fn leaf_types(&self) -> &[&'a StructuralTypeDeclaration] {
        &self.leaf_types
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

/// Precomputes the exact set of structural types that satisfy
/// `terminal_psi::structural_type_contains_reference_by` in a single O(T + F)
/// reverse-edge CSR propagation pass, avoiding repeated graph walks during
/// target lowering.
fn compute_reference_bearing_types(
    layouts: &StructuralLayouts<'_>,
) -> DenseIdSet<StructuralTypeId> {
    let has_direct_seed = layouts.values().any(|declaration| {
        matches!(
            declaration.shape,
            StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::TypeParameter
                | StructuralTypeShape::BorrowingOpaque { .. }
        )
    });
    if !has_direct_seed {
        return DenseIdSet::new();
    }

    let mut declarations: Vec<&StructuralTypeDeclaration> = Vec::new();
    let mut slot_by_id: DenseIdMap<StructuralTypeId, u32> = DenseIdMap::new();
    let mut worklist: Vec<usize> = Vec::new();
    for &declaration in layouts.values() {
        let decl_slot = declarations.len();
        declarations.push(declaration);
        slot_by_id.insert(declaration.id, decl_slot as u32);
        if matches!(
            declaration.shape,
            StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::TypeParameter
                | StructuralTypeShape::BorrowingOpaque { .. }
        ) {
            worklist.push(decl_slot);
        }
    }
    let decl_count = declarations.len();

    fn for_each_child(
        declaration: &StructuralTypeDeclaration,
        slot_by_id: &DenseIdMap<StructuralTypeId, u32>,
        mut visit: impl FnMut(usize),
    ) {
        let mut visit_fields = |fields: &[StructuralFieldDeclaration]| {
            for field in fields {
                if let StructuralFieldType::Structural(child_id) = field.field_type
                    && let Some(&child_slot) = slot_by_id.get(&child_id)
                {
                    visit(child_slot as usize);
                }
            }
        };
        match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => visit_fields(fields),
            StructuralTypeShape::Sum { cases } => {
                for case in cases {
                    visit_fields(&case.fields);
                }
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                visit_fields(fields);
                for case in cases {
                    visit_fields(&case.fields);
                }
            }
            StructuralTypeShape::FixedArray { element, length } => {
                if *length != terminal_psi::ArrayExtent::Literal(0)
                    && let Some(&child_slot) = slot_by_id.get(element)
                {
                    visit(child_slot as usize);
                }
            }
            StructuralTypeShape::ElementView { element, .. } => {
                if let Some(&child_slot) = slot_by_id.get(element) {
                    visit(child_slot as usize);
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::ByteSequence(_) => {}
        }
    }

    // Pass 1: count incoming parent references per child slot.
    let mut reverse_offsets = vec![0usize; decl_count + 1];
    for declaration in &declarations {
        for_each_child(declaration, &slot_by_id, |child_slot| {
            reverse_offsets[child_slot + 1] += 1;
        });
    }
    for decl_slot in 0..decl_count {
        reverse_offsets[decl_slot + 1] += reverse_offsets[decl_slot];
    }

    // Pass 2: scatter parent slots into flat CSR reverse adjacency slab.
    let mut write_cursors = reverse_offsets[..decl_count].to_vec();
    let mut reverse_parents = vec![0u32; reverse_offsets[decl_count]];
    for (parent_slot, declaration) in declarations.iter().enumerate() {
        for_each_child(declaration, &slot_by_id, |child_slot| {
            reverse_parents[write_cursors[child_slot]] = parent_slot as u32;
            write_cursors[child_slot] += 1;
        });
    }

    // BFS propagation along reverse edges from direct seeds.
    let mut marked = vec![false; decl_count];
    for &seed_slot in &worklist {
        marked[seed_slot] = true;
    }
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let child_slot = worklist[head_index];
        head_index += 1;
        for &parent_slot_u32 in
            &reverse_parents[reverse_offsets[child_slot]..reverse_offsets[child_slot + 1]]
        {
            let parent_slot = parent_slot_u32 as usize;
            if !marked[parent_slot] {
                marked[parent_slot] = true;
                worklist.push(parent_slot);
            }
        }
    }

    let mut reference_bearing = DenseIdSet::new();
    for (decl_slot, &is_bearing) in marked.iter().enumerate() {
        if is_bearing {
            reference_bearing.insert(declarations[decl_slot].id);
        }
    }
    reference_bearing
}

fn compute_home_layouts(
    layouts: &StructuralLayouts<'_>,
) -> DenseIdMap<StructuralTypeId, TargetStructuralHomeLayout> {
    let mut home_layouts = DenseIdMap::new();
    for declaration in layouts.values().copied() {
        let layout = if matches!(
            declaration.shape,
            terminal_psi::sum_or_mixed_shape_pattern!()
        ) {
            layouts
                .sum_layout(declaration.id)
                .ok()
                .map(Arc::new)
                .map(TargetStructuralHomeLayout::Sum)
        } else {
            layouts
                .shape(declaration.id)
                .ok()
                .map(TargetStructuralHomeLayout::Aggregate)
        };
        if let Some(layout) = layout {
            home_layouts.insert(declaration.id, layout);
        }
    }
    home_layouts
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::BindingRelevance;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralFieldId};
    use terminal_psi::{
        ArrayExtent, StructuralAccess, StructuralMultiplicity, StructuralRecordStorage,
        TerminalIdentityTableBuilder,
    };

    fn make_decl(
        id: u64,
        identity: terminal_psi::TerminalIdentityIndex,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn make_field(
        id: u64,
        identity: terminal_psi::TerminalIdentityIndex,
        field_type: StructuralFieldType,
        erased: bool,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity,
            relevance: if erased {
                BindingRelevance::Erased
            } else {
                BindingRelevance::Relevant
            },
            field_type,
            storage: None,
        }
    }

    #[test]
    fn reference_bearing_csr_matches_recursive_psi_query_across_shapes() {
        let mut names = TerminalIdentityTableBuilder::default();
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let t_scalar = StructuralTypeId::new(1).unwrap();
        let t_ref = StructuralTypeId::new(2).unwrap();
        let t_rec_holding_ref = StructuralTypeId::new(3).unwrap();
        let t_zero_arr_of_ref = StructuralTypeId::new(4).unwrap();
        let t_nonzero_arr_of_rec = StructuralTypeId::new(5).unwrap();
        let t_erased_ref_field = StructuralTypeId::new(6).unwrap();
        let t_type_parameter = StructuralTypeId::new(7).unwrap();
        let t_plain_rec = StructuralTypeId::new(8).unwrap();
        let t_element_view_of_parameter = StructuralTypeId::new(9).unwrap();

        let declarations = vec![
            make_decl(
                1,
                names.intern("scalar"),
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u64_ty)),
            ),
            make_decl(
                2,
                names.intern("ref_t"),
                StructuralTypeShape::Reference {
                    referent: t_scalar,
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            make_decl(
                3,
                names.intern("rec_ref"),
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        1,
                        names.intern("f1"),
                        StructuralFieldType::Structural(t_ref),
                        false,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                4,
                names.intern("zero_arr"),
                StructuralTypeShape::FixedArray {
                    element: t_ref,
                    length: ArrayExtent::Literal(0),
                },
            ),
            make_decl(
                5,
                names.intern("nonzero_arr"),
                StructuralTypeShape::FixedArray {
                    element: t_rec_holding_ref,
                    length: ArrayExtent::Literal(2),
                },
            ),
            make_decl(
                6,
                names.intern("erased_ref"),
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        2,
                        names.intern("f2"),
                        StructuralFieldType::Structural(t_ref),
                        true,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                7,
                names.intern("type_param"),
                StructuralTypeShape::TypeParameter,
            ),
            make_decl(
                8,
                names.intern("plain_rec"),
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        3,
                        names.intern("f3"),
                        StructuralFieldType::Structural(t_scalar),
                        false,
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_decl(
                9,
                names.intern("elem_view"),
                StructuralTypeShape::ElementView {
                    element: t_type_parameter,
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        ];
        let layouts = StructuralLayouts::new(declarations.iter()).unwrap();
        let precomputed = compute_reference_bearing_types(&layouts);
        for declaration in &declarations {
            let expected = terminal_psi::structural_type_contains_reference_by(
                |id| layouts.get(id).copied(),
                declaration.id,
            );
            assert_eq!(
                precomputed.contains(&declaration.id),
                expected,
                "mismatch for structural type {:?}",
                declaration.id
            );
        }
        assert!(!precomputed.contains(&t_scalar));
        assert!(precomputed.contains(&t_ref));
        assert!(precomputed.contains(&t_rec_holding_ref));
        assert!(!precomputed.contains(&t_zero_arr_of_ref));
        assert!(precomputed.contains(&t_nonzero_arr_of_rec));
        assert!(precomputed.contains(&t_erased_ref_field));
        assert!(precomputed.contains(&t_type_parameter));
        assert!(!precomputed.contains(&t_plain_rec));
        assert!(precomputed.contains(&t_element_view_of_parameter));
    }
}
