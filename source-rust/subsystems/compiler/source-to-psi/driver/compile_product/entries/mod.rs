// We admit program entry contracts, target profiles, root bindings, and bound
// entry shapes here before the frozen source frontier. `source_targets` holds
// the target profile data and physical entry contract custody checks;
// `entry_roots` anchors each Build-selected root to its Stage 02 `SymbolId`;
// `entry_shapes` resolves each bound slot to its arrival requirement signature
// and visible parameter list directly over `SyntaxTrees` + `ResolvedSideTable`
// without touching `TypedTrees`.

// Scope boundary: this module reads declarations and pre-admitted target data
// only. We never call into a native planner to discover extra declarations, and
// we never type-check or prove entry machine bodies — body satisfaction is left
// to the lowered-form checker.

pub(super) mod entry_contracts;
pub(super) mod entry_roots;
pub(super) mod entry_shapes;
pub mod source_targets;
