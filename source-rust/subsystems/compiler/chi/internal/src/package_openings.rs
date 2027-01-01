// Existential package-opening marker and handle shared between side-table lowering and
// field-opening records.

use arena::Handle;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PackageOpening;

pub type PackageOpeningHandle = Handle<PackageOpening>;
