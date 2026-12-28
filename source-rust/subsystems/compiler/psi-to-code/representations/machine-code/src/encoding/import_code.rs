// Pre-encoded import call stubs and operand patch sites keyed by normalized import locator.
// Container placement may only patch declared operands; it never asks the encoder for new bodies.

use std::sync::Arc;
use target::{NativeTarget, NormalizedImportLocator};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportOperandKind {
    X86Relative32,
    X86SignedOrdinal32,
    Aarch64Page21,
    Aarch64PageOffset12 { scale: u8 },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportOperandTarget {
    BindingSlot,
    LoaderContext,
    LoaderResolver,
    ResolverEntry,
    BindingOrdinal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ImportOperand {
    pub offset: usize,
    pub kind: ImportOperandKind,
    pub target: ImportOperandTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportBodyResources {
    pub effects: calling_conventions::StateEffectsEvidence,
    /// Local stack consumed by this body, excluding the foreign loader/callee.
    pub local_stack_bytes: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedImportBody {
    pub resources: ImportBodyResources,
    pub bytes: Vec<u8>,
    pub operands: Vec<ImportOperand>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedImport {
    pub identity: NormalizedImportLocator,
    pub body: EncodedImportBody,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedImportProgram {
    pub target: NativeTarget,
    pub resolver: Option<EncodedImportBody>,
    pub imports: Vec<EncodedImport>,
}

impl EncodedImportProgram {
    pub fn empty(target: NativeTarget) -> Self {
        Self {
            target,
            resolver: None,
            imports: Vec::new(),
        }
    }

    pub fn body(&self, identity: &NormalizedImportLocator) -> Option<&EncodedImportBody> {
        // Fail closed on duplicate entries for the same locator rather than picking one arbitrarily.
        let mut matches = self
            .imports
            .iter()
            .filter(|entry| &entry.identity == identity);
        let body = &matches.next()?.body;
        matches.next().is_none().then_some(body)
    }

    /// Composition joins already encoded bodies by exact locator identity.
    pub fn join(&mut self, other: &Self) -> Result<(), &'static str> {
        if self.target != other.target {
            return Err("encoded import programs belong to different targets");
        }
        if self
            .resolver
            .as_ref()
            .zip(other.resolver.as_ref())
            .is_some_and(|(left, right)| left != right)
        {
            return Err("encoded import resolver bodies disagree");
        }
        if other.imports.is_empty() {
            if self.resolver.is_none() {
                self.resolver = other.resolver.clone();
            }
            return Ok(());
        }
        // Validate every candidate (including intra-`other` duplicates) before mutating
        // `self` so a conflict leaves the receiver completely untouched.
        let mut to_append: Vec<usize> = Vec::new();
        for (index, entry) in other.imports.iter().enumerate() {
            if let Some(existing) = self
                .imports
                .iter()
                .find(|existing| existing.identity == entry.identity)
            {
                if existing != entry {
                    return Err("one import identity has different encoded bodies");
                }
            } else if let Some(&seen) = to_append
                .iter()
                .find(|&&seen| other.imports[seen].identity == entry.identity)
            {
                if other.imports[seen] != *entry {
                    return Err("one import identity has different encoded bodies");
                }
            } else {
                to_append.push(index);
            }
        }
        if self.resolver.is_none() {
            self.resolver = other.resolver.clone();
        }
        self.imports.reserve(to_append.len());
        for index in to_append {
            self.imports.push(other.imports[index].clone());
        }
        Ok(())
    }
}

/// Encoded imports and private function references carried with one machine
/// program through block placement, relaxation and object construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedBodyBindings {
    pub private_references: Arc<[function_identity::MachineFunctionIdentity]>,
    pub imports: Arc<EncodedImportProgram>,
    pub windows_internet: Option<Arc<crate::WindowsInternetProviderCode>>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::StateEffectsEvidence;
    use target::{ForeignLocatorCandidate, TargetProfile, normalize_foreign_locator};

    fn sample_import(export: &[u8], byte: u8) -> EncodedImport {
        let locator = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: export.to_vec(),
            },
            TargetProfile::WindowsX64,
        )
        .unwrap();
        EncodedImport {
            identity: locator.into(),
            body: EncodedImportBody {
                resources: ImportBodyResources {
                    effects: StateEffectsEvidence::empty(),
                    local_stack_bytes: 0,
                },
                bytes: vec![byte],
                operands: Vec::new(),
            },
        }
    }

    #[test]
    fn import_program_join_merges_unique_and_is_atomic_on_conflict() {
        let first_import = sample_import(b"CreateFileA", 1);
        let second_import = sample_import(b"WriteFile", 2);
        let b_conflict = sample_import(b"WriteFile", 9);

        let mut left = EncodedImportProgram::empty(NativeTarget::windows_x64());
        left.imports.push(first_import.clone());

        let mut right = EncodedImportProgram::empty(NativeTarget::windows_x64());
        right.imports.push(first_import.clone());
        right.imports.push(second_import.clone());
        right.imports.push(second_import.clone());

        assert!(left.join(&right).is_ok());
        assert_eq!(left.imports.len(), 2);
        assert_eq!(left.body(&first_import.identity), Some(&first_import.body));
        assert_eq!(
            left.body(&second_import.identity),
            Some(&second_import.body)
        );

        let third_import = sample_import(b"CloseHandle", 3);
        let mut conflicting = EncodedImportProgram::empty(NativeTarget::windows_x64());
        conflicting.imports.push(third_import.clone());
        conflicting.imports.push(b_conflict);
        assert!(left.join(&conflicting).is_err());
        // Must remain unchanged on error.
        assert_eq!(left.imports.len(), 2);

        // Conflicting duplicates within `other` itself must also fail atomically.
        let c_conflict = sample_import(b"CloseHandle", 7);
        let mut intra_conflicting = EncodedImportProgram::empty(NativeTarget::windows_x64());
        intra_conflicting.imports.push(third_import);
        intra_conflicting.imports.push(c_conflict);
        assert!(left.join(&intra_conflicting).is_err());
        assert_eq!(left.imports.len(), 2);
    }
}
