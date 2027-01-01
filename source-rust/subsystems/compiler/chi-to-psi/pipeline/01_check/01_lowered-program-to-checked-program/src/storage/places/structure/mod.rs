// Structural storage geometry, observable leaves, block arrivals, logical
// snapshots, and alignment observations for one checked machine.
//
// Every storage query in the lowered-form checker starts by turning a `Lineage`
// (a root `PlaceId` plus path `Segment`s) into a concrete `Shape` and verifying
// that each step matches the declared `StructuralTypeDeclaration`. We split
// that work across five support files:
// - `shapes` resolves paths segment-by-segment, checks read authority, and
//   reconstructs canonical operation-safety and collection-contract goals.
// - `leaves` walks observable storage leaves under a place, skipping erased
//   fields and short-circuiting inline arrays, records, and sums that are
//   already established whole.
// - `arrivals` validates and caches incoming edge bindings for structural block
//   parameters and traces view element types across block boundaries.
// - `contents` authenticates logical entry and post-call snapshots and emits
//   the data-clause and domain-predicate premises those snapshots establish.
// - `alignment` translates `align_of` observations (including 16-byte `fxsave`
//   buffer goals and call-site reborrows) into stable `ScalarTerm`s.

// This submodule intentionally stays stateless with respect to mutable write
// history, borrow lifetimes, and view aliasing. Once a query needs to know
// which writes may overlap a region or which backing allocations a descriptor
// can point to, it crosses into sibling `views` or the parent `places` module.

pub(super) mod alignment;
pub(super) mod arrivals;
pub(super) mod contents;
pub(super) mod leaves;
pub(super) mod shapes;
