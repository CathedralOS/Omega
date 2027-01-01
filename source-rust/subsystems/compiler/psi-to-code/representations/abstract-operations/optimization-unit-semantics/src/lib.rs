#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We expose read-only semantic queries over a single `PsiOptimizationUnit`
// revision for target lowering (native stage 04) and image emission (stage 15).
// `descriptor_results` builds cohort descriptor and reference flow graphs,
// `callable_values` resolves which machines each callable value can name,
// `access_references` checks placed native backing, and the structural catalog
// answers which storage a borrowed place projects. Every query derives its
// answer directly from the unit's current operations and signatures instead of
// cached summaries, and fails closed with `OptimizationUnitValidationError`
// when the unit does not support the answer.

// Scope boundary: this crate only answers read-only queries needed by lowering
// and emission. Whole-unit validation, rewrite-candidate replay, and live
// ownership-frontier reconstruction used to live here for the native
// abstract-operations optimizer and are intentionally excluded.

pub use structural_storage_queries::access_reference_validation as access_references;
pub mod callable_values;
mod current_ownership;
#[path = "descriptor_results/descriptor_results.rs"]
pub mod descriptor_results;
mod error;
mod unit_validation;

pub use error::{OperationSite, OptimizationUnitValidationError};

pub use unit_validation::structural_catalog::{
    StructuralStorageProjection, structural_borrowed_storage_projection,
    structural_borrowed_storage_projection_expected,
};

use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralTypeDeclaration;

pub(crate) trait StructuralTypes {
    fn declaration(&self, id: StructuralTypeId) -> Option<&StructuralTypeDeclaration>;
    fn declarations(&self) -> impl Iterator<Item = &StructuralTypeDeclaration> + Clone;
}

// Callers must pass a slice sorted ascending by `StructuralTypeDeclaration::id`
// because `declaration` uses binary search directly.
impl StructuralTypes for [StructuralTypeDeclaration] {
    fn declaration(&self, id: StructuralTypeId) -> Option<&StructuralTypeDeclaration> {
        self.binary_search_by_key(&id, |row| row.id)
            .ok()
            .map(|position| &self[position])
    }

    fn declarations(&self) -> impl Iterator<Item = &StructuralTypeDeclaration> + Clone {
        self.iter()
    }
}
