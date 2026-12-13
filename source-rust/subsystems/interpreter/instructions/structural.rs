/*
    Structural operation execution: record and case construction, field projection,
    subtree transplant, and byte/array view operations in the Terminal Psi engine.

    We execute structural operations against live runtime tables while preserving
    paid cell reservations and namespace separation between common and case-payload
    fields.
*/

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
    backing: TerminalStructuralValue,
    structural_type: semantic_vocabulary::StructuralTypeId,
    path: Vec<StructuralPathSegment>,
    aggregate_view: Option<AggregateViewTip>,
    collection_home: Option<crate::storage::element_views::ElementViewHome>,
}

mod establishment;
mod field_mutations;
mod leaf_copy;
mod observations;

#[cfg(test)]
mod byte_carrier_leaf_copy_tests;
