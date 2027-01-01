// Sealed descriptor namespace and host dispatcher contract for runtime-bound
// provider callables minted by an admitted `ProviderLoader::load_provider`.
//
// Runtime provider descriptors occupy the upper half of `MachineDescriptorId`
// space (`RUNTIME_PROVIDER_DESCRIPTOR_BIT = 1 << 63`), disjoint from compiler-
// emitted 1-based static descriptors. Every runtime descriptor must be
// explicitly registered by a live `ProviderLoader::load_provider` result AND
// confirmed active by the host's `TerminalRuntimeCallableDispatcher` on every
// invocation; forged or retired descriptors always fail closed.

use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::values::TerminalScalarValue;
use semantic_vocabulary::{CallableContractId, MachineDescriptorId};

/// High-bit tag separating host-registered runtime provider callable
/// descriptors from compiler-emitted static `SelectMachine` descriptors.
pub const RUNTIME_PROVIDER_DESCRIPTOR_BIT: u64 = 1u64 << 63;

/// Returns true iff `descriptor` lies in the reserved runtime provider
/// callable descriptor namespace.
#[inline]
pub const fn is_runtime_provider_descriptor(descriptor: MachineDescriptorId) -> bool {
    (descriptor.get() & RUNTIME_PROVIDER_DESCRIPTOR_BIT) != 0
}

/// Constructs a `MachineDescriptorId` in the runtime provider callable
/// namespace from a 1-based host slot index. Returns `None` on zero or
/// bit-63 overflow.
#[inline]
pub fn runtime_provider_descriptor_id(slot: u64) -> Option<MachineDescriptorId> {
    if slot == 0 || (slot & RUNTIME_PROVIDER_DESCRIPTOR_BIT) != 0 {
        return None;
    }
    MachineDescriptorId::new(slot | RUNTIME_PROVIDER_DESCRIPTOR_BIT)
}

/// Borrowed byte-slice argument (`@[u8]` or `@mutable [u8]`) marshaled across
/// `TerminalRuntimeCallableDispatcher::invoke_runtime_callable`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeCallableByteSliceArgument {
    pub mutable: bool,
    pub bytes: Vec<u8>,
}

/// Host-supplied dispatcher invoked when `CallMachine` executes a live
/// runtime-bound provider callable minted by `ProviderLoader::load_provider`.
pub trait TerminalRuntimeCallableDispatcher {
    /// Returns `true` iff `(contract, descriptor)` is registered and active
    /// (not retired or revoked) for this exact `CallableContractId`.
    fn admits_runtime_callable(
        &self,
        contract: CallableContractId,
        descriptor: MachineDescriptorId,
    ) -> bool;

    /// Executes the live runtime provider operation identified by
    /// `(contract, descriptor)` with the evaluated scalar and borrowed
    /// byte-slice arguments. Mutable slices may be modified in place (preserving
    /// slice length) and are written back to caller storage on normal return.
    fn invoke_runtime_callable(
        &self,
        contract: CallableContractId,
        descriptor: MachineDescriptorId,
        arguments: &[TerminalScalarValue],
        byte_slices: &mut [RuntimeCallableByteSliceArgument],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection>;
}
