// Settles the provider values that an accepted Psi program chooses for a target.
//
// `plan_realization` builds `ProviderPlan`s and direct boundary leaves from
// `ClosedLogicalProviders` and frozen `TargetSupplyExecutionInputs`.
// `realized_supply` checks complete roster correspondence, composition modes,
// and independent component imports before sealing a `RealizedTargetSupply`.
// `installation_reach` then resolves authored installation-reach service bounds
// against the selected bodies' call closures, and `incomplete` validates and
// reports partial deployments as `MissingTargetSupplies`. This anchor also
// defines the shared `DirectLeafKey` (`(declaration_identity, callable_identity)`)
// index helpers so leaves and checked boundaries match via binary search rather
// than quadratic scans.
//
// Scope boundary: source selection and Build-over-default precedence finish
// before this module runs. Retained code and schemas are never treated as
// invocation roots; the caller supplies the reached boundaries to settle.

mod incomplete;
mod plan_realization;
mod realized_supply;

pub use incomplete::MissingTargetSupplies;
pub(crate) use plan_realization::{TargetSupplyCoverage, assess_target_supply_with_analyses};

#[cfg(feature = "test-support")]
pub use plan_realization::realize_target_supply;
pub use plan_realization::{
    PublishedComponentSuppliers, TargetSupplyExecutionInputs, TargetSupplyRealizationError,
    TargetSupplyRealizationRequest,
};
pub use realized_supply::{RealizedTargetSupply, SelectedProviderRealization};

mod installation_reach;
pub use installation_reach::NormalizedNativeSupply;

/// A direct leaf supplies a checked boundary when both carry the same
/// declaration and callable identities. Comparing keys lets callers sort leaves
/// or boundaries once and binary-search them, instead of comparing every pair.
type DirectLeafKey<'text> = (&'text str, &'text str);

fn direct_leaf_key(leaf: &direct_boundary_bindings::DirectBoundaryLeaf) -> DirectLeafKey<'_> {
    (&leaf.declaration_identity, &leaf.callable_identity)
}

/// The key a leaf must carry to supply this boundary declaration. A
/// declaration that lost either identity has no key, and no leaf supplies it.
fn boundary_leaf_key<'text>(
    identities: &'text terminal_psi::TerminalIdentityTable,
    kind: semantic_vocabulary::BoundaryRequirementKind,
    declaration: &terminal_psi::CheckedBoundaryCallable,
) -> Option<DirectLeafKey<'text>> {
    // Trait requirements and non-`Provider` executions key on the semantic
    // declaration, whereas `Provider` executions key on the concrete machine identity.
    let declaration_identity = if kind == semantic_vocabulary::BoundaryRequirementKind::Trait
        || declaration.execution != terminal_psi::CheckedBoundaryExecution::Provider
    {
        declaration.source.semantic_declaration
    } else {
        declaration.source.machine.identity()
    };
    Some((
        identities.text(declaration_identity)?,
        identities.text(declaration.source.callable)?,
    ))
}

/// Each leaf's key with its position in `leaves`, sorted by key.
fn sorted_leaf_keys(
    leaves: &[direct_boundary_bindings::DirectBoundaryLeaf],
) -> Vec<(DirectLeafKey<'_>, usize)> {
    let mut keys = leaves
        .iter()
        .enumerate()
        .map(|(position, leaf)| (direct_leaf_key(leaf), position))
        .collect::<Vec<_>>();
    if !keys.is_sorted() {
        keys.sort_unstable();
    }
    keys
}

/// The entries of a sorted key index whose key equals `key`.
fn entries_with_key<'index, 'text>(
    sorted: &'index [(DirectLeafKey<'text>, usize)],
    key: DirectLeafKey<'_>,
) -> &'index [(DirectLeafKey<'text>, usize)] {
    let first = sorted.partition_point(|(entry, _)| *entry < key);
    let count = sorted[first..].partition_point(|(entry, _)| *entry == key);
    &sorted[first..first + count]
}
