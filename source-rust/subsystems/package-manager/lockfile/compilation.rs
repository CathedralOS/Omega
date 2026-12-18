// We hold the accepted compiler identity and explicit semantic/native bindings
// retained per package occurrence; the containing occurrence supplies and
// verifies source, purpose, and target coordinates before compilation uses them.

use super::PackageLockError;
use build_providers::acceptance::AcceptedSemanticBinding;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct AcceptedPackageCompilation {
    compiler_identity: [u8; 32], // Must be nonzero SHA-256; all-zero is rejected by `new`.
    semantic_bindings: Vec<AcceptedSemanticBinding>,
    pub(super) native_bindings: Vec<build_model::receipts::NativeBindingMaterialization>, // Populated only for `Product` occurrences.
}

impl AcceptedPackageCompilation {
    pub fn new(
        compiler_identity: [u8; 32],
        semantic_bindings: Vec<AcceptedSemanticBinding>,
    ) -> Result<Self, PackageLockError> {
        if compiler_identity == [0; 32] {
            return Err(PackageLockError::CompilerIdentity);
        }
        Ok(Self {
            compiler_identity,
            semantic_bindings,
            native_bindings: Vec::new(),
        })
    }

    pub const fn compiler_identity(&self) -> [u8; 32] {
        self.compiler_identity
    }

    pub(crate) fn native_bindings(&self) -> &[build_model::receipts::NativeBindingMaterialization] {
        &self.native_bindings
    }

    pub fn semantic_bindings(&self) -> &[AcceptedSemanticBinding] {
        &self.semantic_bindings
    }
}
