// Reconciles an admitted entry's physical and foreign authority leaves against
// the bounded resources (`IsolatedExecutionGrant`) provided by an isolated runner.

use crate::AdmittedNativeProviders;
use crate::terminal_authority_policy::private_linux_syscall_classes;
use diagnostics::Diagnostic;
use runtime_abi::{
    DescriptorOperation, descriptor_import_by_digest, descriptor_mode_import_by_digest,
    descriptor_system_call,
};
#[cfg(test)]
use semantic_vocabulary::PortableFilesystemAuthorityFacet;
use semantic_vocabulary::TerminalAuthorityClass as Class;
#[cfg(test)]
use semantic_vocabulary::TerminalAuthorityDisposition;
#[cfg(test)]
use target::ForeignLocatorCandidate;
use target::TargetProfile;
use terminal_authority_receipts::{
    NormalizedForeignTerminalMechanismIdentity, TerminalAuthorityClosureLeaf,
    TerminalMechanismIdentity,
};

use host_provider_inputs::capabilities::class_mask;

const fn first_missing_in_mask(granted: u16, required: u16) -> Option<Class> {
    let missing = required & !granted;
    if missing == 0 {
        None
    } else {
        Some(Class::ALL[missing.trailing_zeros() as usize])
    }
}

#[derive(Debug, Clone)]
pub struct IsolatedExecutionGrant {
    classes_mask: u16, // Bitmask of `TerminalAuthorityClass` tags granted by the isolated runner.
    target: TargetProfile, // Exact target profile this grant applies to; foreign/syscall leaves for other targets fail closed.
    private_filesystem: bool, // True when the runner confines filesystem operations beneath a private root.
}

impl IsolatedExecutionGrant {
    /// The runner captures stdout and stderr and contains process termination.
    pub fn captured_process(
        target: TargetProfile,
        finite_input: bool,
        private_filesystem: bool,
    ) -> Self {
        const BASE_MASK: u16 = class_mask(&[Class::ProcessOutput, Class::ProcessTermination]);
        const WITH_INPUT_MASK: u16 = class_mask(&[
            Class::ProcessOutput,
            Class::ProcessTermination,
            Class::ProcessInput,
        ]);
        const WITH_PRIVATE_FS_MASK: u16 = class_mask(&[
            Class::ProcessOutput,
            Class::ProcessTermination,
            Class::ProcessInput,
            Class::FilesystemContentRead,
            Class::FilesystemContentWrite,
            Class::FilesystemMetadataQuery,
            Class::DirectoryEnumeration,
            Class::FilesystemNamespaceMutation,
            Class::FilesystemMetadataMutation,
        ]);
        let classes_mask = if private_filesystem {
            WITH_PRIVATE_FS_MASK
        } else if finite_input {
            WITH_INPUT_MASK
        } else {
            BASE_MASK
        };
        Self {
            classes_mask,
            target,
            private_filesystem,
        }
    }

    fn check(&self, leaf: &TerminalAuthorityClosureLeaf, subject: &str) -> Result<(), Diagnostic> {
        let scoped: Option<u16> = match leaf.mechanism() {
            TerminalMechanismIdentity::Syscall(call) => {
                if call.target() == self.target && !call.checked_argument_contract().is_zero() {
                    if let Some(mask) =
                        scoped_linux_virtual_memory_syscall(call.target(), call.number())
                    {
                        Some(mask)
                    } else if self.private_filesystem {
                        private_linux_syscall_classes(call).map(class_mask)
                    } else {
                        // The bounded child inherits only fd 0, 1 and 2. Its admitted closure
                        // has no means to open another descriptor. Psi installs that same table.
                        descriptor_system_call(call.target(), i64::from(call.number()))
                            .map(|(_, operation)| descriptor_mask(operation))
                    }
                } else {
                    None
                }
            }
            TerminalMechanismIdentity::NormalizedForeign(foreign) => {
                if foreign.target() == self.target && !foreign.implementation_contract().is_zero() {
                    scoped_foreign_authority(foreign, self.private_filesystem)
                } else {
                    None
                }
            }
            TerminalMechanismIdentity::CompilerIntrinsic(_)
            | TerminalMechanismIdentity::CheckedPhysical(_)
            | TerminalMechanismIdentity::Table { .. } => None,
        };
        if leaf.exercised().is_none() && scoped.is_none() {
            return Err(Diagnostic::error(format!(
                "isolated execution cannot grant unclassified physical authority to `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        // Both the installed provider and the receiving descriptor adapter can
        // require authority. Each must fit the resources supplied to this run.
        let missing = leaf
            .exercised()
            .and_then(|required| {
                first_missing_in_mask(self.classes_mask, class_mask(required.classes()))
            })
            .or_else(|| {
                scoped.and_then(|required| first_missing_in_mask(self.classes_mask, required))
            });
        if let Some(missing) = missing {
            return Err(Diagnostic::error(format!(
                "isolated execution has no {missing:?} grant for `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        if scoped.is_none()
            && !matches!(
                leaf.mechanism(),
                TerminalMechanismIdentity::CompilerIntrinsic(_)
                    | TerminalMechanismIdentity::CheckedPhysical(_)
            )
        {
            return Err(Diagnostic::error(format!(
                "isolated execution has no scoped host adapter for `{subject}`"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
        Ok(())
    }
}

const fn descriptor_mask(operation: DescriptorOperation) -> u16 {
    match operation {
        DescriptorOperation::Read => class_mask(&[Class::ProcessInput]),
        DescriptorOperation::Write => class_mask(&[Class::ProcessOutput]),
    }
}

/// Process-private anonymous page allocation (`mmap`/`munmap`) is adapted onto
/// the host's tracked allocation ledger in Psi and confined to the child's own
/// address space in native isolated runs.
const fn scoped_linux_virtual_memory_syscall(target: TargetProfile, number: u32) -> Option<u16> {
    match (target, number) {
        (TargetProfile::LinuxX64, 9 | 11) | (TargetProfile::LinuxArm64, 222 | 215) => Some(0),
        _ => None,
    }
}

/// Standard stream descriptor imports (`_read`/`_write`/`_setmode`, libSystem,
/// glibc) operate on the runner's captured stdin/stdout/stderr pipes. Process-private
/// virtual memory imports (`VirtualAlloc`/`VirtualFree`, `_mmap`/`_munmap`) map onto
/// the host's tracked allocation ledger in Psi and the child's address space natively.
/// Under a private filesystem, confined Windows/POSIX imports also operate strictly
/// beneath the invocation's mapped private root.
fn scoped_foreign_authority(
    foreign: NormalizedForeignTerminalMechanismIdentity,
    private_filesystem: bool,
) -> Option<u16> {
    let target = foreign.target();
    let locator = foreign.locator_identity();
    if let Some((_, operation)) = descriptor_import_by_digest(target, locator) {
        return Some(descriptor_mask(operation));
    }
    if descriptor_mode_import_by_digest(target, locator) {
        return Some(0);
    }
    host_provider_inputs::capabilities::HostImport::new(target, locator)
        .confined_classes(private_filesystem)
}

impl AdmittedNativeProviders<'_> {
    pub fn check_isolated_execution_grant(
        &self,
        grant: &IsolatedExecutionGrant,
    ) -> Result<(), Vec<Diagnostic>> {
        if !self.installed_interrupts.scopes().is_empty() {
            return Err(vec![
                Diagnostic::error(
                    "isolated execution has no grant for host interrupt installation",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        let review = self.terminal_authority_closure_review();
        for leaf in review.leaves() {
            let subject = review
                .identities()
                .text(leaf.subject_identity())
                .unwrap_or_default();
            grant.check(leaf, subject).map_err(|error| vec![error])?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
