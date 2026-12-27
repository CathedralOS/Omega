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
        Self::from_plan_in::<optimization_unit::function_ranges::SingleRange>(plan)
    }

    pub(crate) fn from_plan_in<Workers: optimization_unit::function_ranges::FunctionRanges>(
        plan: &AbstractOperationPlan,
    ) -> Result<Self, &'static str> {
        let type_count = plan.structural_types.len();
        let dense_words = type_count.div_ceil(64);
        let mark_id =
            |bits: &mut [u64], extra: &mut Vec<StructuralTypeId>, id: StructuralTypeId| {
                let raw = id.get();
                if raw >= 1 && (raw as usize) <= type_count {
                    let slot = (raw as usize) - 1;
                    bits[slot >> 6] |= 1u64 << (slot & 63);
                } else {
                    extra.push(id);
                }
            };
        let mut bits = vec![0u64; dense_words];
        let mut extra = Vec::new();
        let mut results: Vec<_> = plan
            .boundary_machines
            .iter()
            .filter_map(|machine| match &machine.result {
                BoundaryMachineResult::Structural(result) => Some(result.structural_type),
                BoundaryMachineResult::Unit | BoundaryMachineResult::Scalar(_) => None,
            })
            .collect();
        // A returned reference has a carrier recipe and a separate recipe for
        // its provider-owned backing.
        if !results.is_empty() {
            if results.len() > 1 {
                results.sort_unstable();
            }
            let single_result = (results.len() == 1).then(|| results[0]);
            for ty in plan
                .structural_types
                .iter()
                .filter(|ty| match single_result {
                    Some(only) => ty.id == only,
                    None => results.binary_search(&ty.id).is_ok(),
                })
            {
                match &ty.shape {
                    StructuralTypeShape::Reference { referent, .. } => {
                        mark_id(&mut bits, &mut extra, *referent);
                    }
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
                    | StructuralTypeShape::TypeParameter => {}
                }
            }
            for id in results {
                mark_id(&mut bits, &mut extra, id);
            }
        }
        let mut needs_backing = false;
        for parameter in plan
            .boundary_machines
            .iter()
            .flat_map(|machine| &machine.structural_parameters)
        {
            mark_id(&mut bits, &mut extra, parameter.structural_type);
            needs_backing |= matches!(
                parameter.access,
                terminal_psi::reading_borrow_pair_pattern!()
            );
        }
        if needs_backing {
            let parts = optimization_unit::function_ranges::map_ranges::<Workers, _>(
                plan.functions.len(),
                |range| {
                    let mut local_bits = vec![0u64; dense_words];
                    let mut local_extra = Vec::new();
                    for function in &plan.functions[range] {
                        for parameter in function
                            .structural_parameters
                            .iter()
                            .chain(function.block_structural_parameters())
                        {
                            if parameter.access == StructuralAccess::Owned {
                                mark_id(
                                    &mut local_bits,
                                    &mut local_extra,
                                    parameter.structural_type,
                                );
                            }
                        }
                        for operation in function.operations() {
                            if let Some((_, result)) = operation.materialized_structural_result() {
                                mark_id(&mut local_bits, &mut local_extra, result.structural_type);
                            }
                        }
                    }
                    (local_bits, local_extra)
                },
            );
            for (local_bits, local_extra) in parts {
                for (target, word) in bits.iter_mut().zip(local_bits) {
                    *target |= word;
                }
                extra.extend(local_extra);
            }
        }
        let mut roots = Vec::with_capacity(
            bits.iter()
                .map(|word| word.count_ones() as usize)
                .sum::<usize>()
                + extra.len(),
        );
        for (word_index, mut word) in bits.into_iter().enumerate() {
            let base = word_index << 6;
            while word != 0 {
                let bit = word.trailing_zeros() as usize;
                let id = StructuralTypeId::new((base + bit + 1) as u64)
                    .expect("dense structural type id is nonzero");
                roots.push(id);
                word &= word - 1;
            }
        }
        if !extra.is_empty() {
            roots.extend(extra);
            roots.sort_unstable();
            roots.dedup();
        }
        let catalog = plan.structural_types.clone();
        let layouts = Self::resolve_in::<Workers>(&catalog, &roots)?;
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
        Self::resolve_in::<optimization_unit::function_ranges::SingleRange>(
            &self.catalog,
            &self.roots,
        )
    }

    fn resolve_in<Workers: optimization_unit::function_ranges::FunctionRanges>(
        catalog: &StructuralTypeCatalog,
        roots: &[StructuralTypeId],
    ) -> Result<NativeBorrowedStorageLayouts, &'static str> {
        if roots.is_empty() {
            return Ok(NativeBorrowedStorageLayouts::default());
        }
        // A reachable opaque type may have no native representation. Consumers
        // requiring that recipe must refuse the borrow when its row is absent.
        let layouts = if Workers::workers() <= 1 || roots.len() <= 32 {
            let geometry = NativeGeometry::with_storage_inputs(catalog, catalog.storage_inputs())
                .map_err(
                |_| "borrowed storage declarations have non-dense structural identities",
            )?;
            roots
                .iter()
                .filter_map(|root| geometry.borrowed_storage(*root))
                .collect()
        } else {
            let parts =
                optimization_unit::function_ranges::map_ranges::<Workers, _>(
                    roots.len(),
                    |range| {
                        let geometry =
                        NativeGeometry::with_storage_inputs(catalog, catalog.storage_inputs())
                            .map_err(|_| {
                                "borrowed storage declarations have non-dense structural identities"
                            })?;
                        let local: Vec<_> = roots[range]
                            .iter()
                            .filter_map(|root| geometry.borrowed_storage(*root))
                            .collect();
                        Ok::<_, &'static str>(local)
                    },
                );
            let mut combined = Vec::with_capacity(roots.len());
            for part in parts {
                combined.extend(part?);
            }
            combined
        };
        NativeBorrowedStorageLayouts::seal(layouts).map_err(|error| error.reason)
    }
}
