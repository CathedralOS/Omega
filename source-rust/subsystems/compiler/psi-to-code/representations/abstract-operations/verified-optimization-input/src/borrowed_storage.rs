// We capture and replay host borrowed-storage layouts (`AdmittedBorrowedStorage`)
// from the admitted boundary and reachable owned backing types before
// downstream stages can remove a backing local or call.

use abstract_operations::{AbstractOperationPlan, StructuralTypeCatalog};
use calling_conventions::terminal_layout::NativeGeometry;
use runtime_abi::NativeBorrowedStorageLayouts;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{BoundaryMachineResult, StructuralAccess, StructuralTypeShape};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedBorrowedStorage {
    layouts: NativeBorrowedStorageLayouts, // Sealed host borrow layouts resolved from `catalog` and `roots`.
    catalog: StructuralTypeCatalog, // Retained verbatim so `replay` can recompute `layouts` independently.
    roots: Vec<StructuralTypeId>, // Sorted, deduplicated boundary and backing root types feeding `NativeGeometry`.
}

impl AdmittedBorrowedStorage {
    pub fn from_plan(plan: &AbstractOperationPlan) -> Result<Self, &'static str> {
        let mut results: Vec<_> = plan
            .boundary_machines
            .iter()
            .filter_map(|machine| match &machine.result {
                BoundaryMachineResult::Structural(result) => Some(result.structural_type),
                BoundaryMachineResult::Unit | BoundaryMachineResult::Scalar(_) => None,
            })
            .collect();
        let mut roots = Vec::new();
        // A returned reference has a carrier recipe and a separate recipe for
        // its provider-owned backing.
        if !results.is_empty() {
            if results.len() > 1 {
                results.sort_unstable();
            }
            let single_result = (results.len() == 1).then(|| results[0]);
            roots.extend(
                plan.structural_types
                    .iter()
                    .filter(|ty| match single_result {
                        Some(only) => ty.id == only,
                        None => results.binary_search(&ty.id).is_ok(),
                    })
                    .filter_map(|ty| match &ty.shape {
                        StructuralTypeShape::Reference { referent, .. } => Some(*referent),
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::FixedArray { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => None,
                    }),
            );
            roots.append(&mut results);
        }
        let mut needs_backing = false;
        for parameter in plan
            .boundary_machines
            .iter()
            .flat_map(|machine| &machine.structural_parameters)
        {
            roots.push(parameter.structural_type);
            needs_backing |= matches!(
                parameter.access,
                terminal_psi::reading_borrow_pair_pattern!()
            );
        }
        if needs_backing {
            for function in &plan.functions {
                roots.extend(
                    function
                        .structural_parameters
                        .iter()
                        .chain(function.block_structural_parameters())
                        .filter(|parameter| parameter.access == StructuralAccess::Owned)
                        .map(|parameter| parameter.structural_type),
                );
                roots.extend(
                    function
                        .operations()
                        .filter_map(|operation| operation.materialized_structural_result())
                        .map(|(_, result)| result.structural_type),
                );
            }
        }
        if roots.len() > 1 {
            roots.sort_unstable();
            roots.dedup();
        }
        let catalog = plan.structural_types.clone();
        let layouts = Self::resolve(&catalog, &roots)?;
        Ok(Self {
            layouts,
            roots,
            catalog,
        })
    }

    pub fn layouts(&self) -> &NativeBorrowedStorageLayouts {
        &self.layouts
    }

    pub(crate) fn replay(&self) -> Result<NativeBorrowedStorageLayouts, &'static str> {
        Self::resolve(&self.catalog, &self.roots)
    }

    fn resolve(
        catalog: &StructuralTypeCatalog,
        roots: &[StructuralTypeId],
    ) -> Result<NativeBorrowedStorageLayouts, &'static str> {
        if roots.is_empty() {
            return Ok(NativeBorrowedStorageLayouts::default());
        }
        let geometry = NativeGeometry::with_storage_inputs(catalog, catalog.storage_inputs())
            .map_err(|_| "borrowed storage declarations have non-dense structural identities")?;
        // A reachable opaque type may have no native representation. Consumers
        // requiring that recipe must refuse the borrow when its row is absent.
        let layouts = roots
            .iter()
            .filter_map(|root| geometry.borrowed_storage(*root))
            .collect();
        NativeBorrowedStorageLayouts::seal(layouts).map_err(|error| error.reason)
    }
}
