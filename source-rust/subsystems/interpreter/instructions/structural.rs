// Structural operation execution for the Terminal Psi engine: record and sum-case
// establishment, field observations, scalar and structural field mutations, leaf
// copies, and byte-carrier record decoding.
//
// Every structural operation runs against the live runtime tables (`structural_values`,
// `structural_scalar_fields`, `structural_cases`, `structural_byte_storage`, and
// `array_initialization`) using paid `RuntimeRows` reservations. When an operation
// constructs or replaces a subtree, we stage new rows and identity allocations first
// so a mid-flight validation or storage-budget failure leaves the existing frame
// untouched. Common record fields and sum-case payload fields stay in separate
// `StructuralFieldNamespace` buckets so a case transition never collides with
// common member slots.
//
// Submodules split the work by phase: `establishment` mints new homes and zeroed
// storage, `observations` handles read-only field/case/byte queries, `field_mutations`
// handles moves, decompositions, and stores, `leaf_copy` handles copyable subtrees
// and descriptors, and `byte_record` decodes packed records out of byte arrays.

// Scope boundary: this module owns instruction-level structural semantics inside an
// active frame. Call-boundary argument marshaling lives in `instructions/calls`,
// simultaneous block-edge transfers and cleanup schedules live in
// `instructions/terminators`, and the underlying storage tables live in `memory/`.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
use crate::boundary::values::{StructuralByteSequenceRuntimeField, StructuralRuntimePlace};
use crate::boundary::values::{StructuralFieldNamespace, StructuralScalarRuntimeField};
use crate::boundary::values::{
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::custody::whole_path_discard;
use crate::engine::execution::{
    OperationFlow, TerminalExecution, dispatched_operation, operation_kind,
};
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::byte_sequences::ByteSequenceView;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::{ConstructorStorage, ConstructorValue};
use crate::storage::reference::{AggregateViewTip, translate_aggregate_view_field};
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage::scalar_storage::CheckedReferenceScalar;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerSign, IntegerType, IntegerValue, ScalarType,
    StructuralDomainId, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, OperationKind, StructuralAccess, StructuralArgument, StructuralFieldType,
    StructuralMultiplicity, StructuralPathQualification, StructuralPathSegment,
    StructuralTypeShape, find_structural_case, nonlinear_multiplicity_pair_pattern,
};
use terminal_semantics::{
    ZeroedStructuralLeaf, is_copyable_carrier, observed_field_declaration, record_field_carrier,
};

mod byte_record;

struct ResolvedStructuralWindow {
    backing: TerminalStructuralValue, // Underlying storage home (may be a view's backing carrier, not the view type).
    structural_type: semantic_vocabulary::StructuralTypeId, // Logical type at the hole; differs from `backing.structural_type` through an aggregate view.
    path: Vec<StructuralPathSegment>, // Complete canonical projection path from the root place to this hole.
    aggregate_view: Option<AggregateViewTip>, // Present only when the hole views `backing` through a different aggregate type.
    collection_home: Option<crate::storage::element_views::ElementViewHome>, // Owning collection home when the window was projected through an element view.
}

mod establishment;
mod field_mutations;
mod leaf_copy;
mod observations;

#[cfg(test)]
mod byte_carrier_leaf_copy_tests;
