/*
We compute and intern canonical, binder-aware type identities (`type_identity`)
across open indices, constraints, lifetimes, portable machine applications, and
callable signatures in `TypedTrees`.
*/

#[path = "applications/applied_identities.rs"]
mod applied_identities;
pub(crate) mod callable_identity;
pub(crate) mod constraint_identity;
pub(crate) mod derived_declarations;
#[path = "identity_context/identity_context.rs"]
pub(crate) mod identity_context;
pub(crate) mod lifetime_parameters;
pub(crate) mod normalized_identities;
pub(crate) mod open_index_identity;
#[cfg(test)]
#[path = "tests/package_policy_reading_tests.rs"]
pub(crate) mod package_policy_reading_tests;
#[path = "applications/portable_machine_applications.rs"]
pub(crate) mod portable_machine_applications;
pub(crate) mod result_dispatch_terms;
#[path = "applications/static_operand_identity.rs"]
pub(crate) mod static_operand_identity;
pub(crate) mod storage_identity;
#[path = "applications/substitution.rs"]
pub(crate) mod substitution;
#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;
mod typed_trees_methods;

pub(crate) mod coordinates {
    pub(crate) use application_identity::type_identity::encoding::CoordinateTag;
}

pub use application_identity::type_identity::TypeIdentityPackageOwnerVisitor;
pub use application_identity::type_identity::TypeIdentityVisitError;
pub use application_identity::type_identity::visit_type_identity_package_owners;
pub use applied_identities::{
    AppliedTypeIdentityScope, IndexIdentityArgument, applied_index_identity,
    applied_lifetime_identity, applied_type_identity, applied_type_identity_in_region_scope,
    descriptive_type_identity_in_region_scope, normalized_index_identity,
    portable_applied_index_identity, portable_applied_lifetime_identity,
    portable_applied_type_identity,
};
pub(crate) use applied_identities::{
    CanonicalServiceRegions, applied_index_identity_with_records, local_trait_application_identity,
    local_trait_contract_identity, normalized_const_index_expression_identity,
    normalized_domain_index, portable_applied_index_identity_with_region_projection,
    portable_applied_lifetime_identity_with_region_projection,
    portable_applied_type_identity_with_region_projection, portable_bound_type_argument_identity,
    portable_trait_application_identity, scoped_index_identity, scoped_scalar_argument_matches,
};
pub use callable_identity::{
    CallableIdentityId, CallableIdentityTable, CallableParametersId, CallablePathId,
    CallableResultDispatchId,
};
pub use identity_context::TypeIdentityQualification;
pub use lifetime_parameters::{
    LifetimeParameterIdentity, applied_lifetime_parameter_identity_with_supplier,
    apply_resolved_lifetime_parameter_identity, declaration_lifetime_parameters,
    lifetime_parameter_identity, lifetime_parameter_name, portable_lifetime_parameter_identity,
};
pub use normalized_identities::{
    NormalizedDomainTerm, NormalizedResultDispatchSet, NormalizedTypeIdentity, TypeIdentityId,
    TypeIdentityTable,
};
pub use portable_machine_applications::{
    OperationRecordTable, portable_machine_selection_identity,
};
pub(crate) use portable_machine_applications::{
    portable_machine_selection_identity_in_context, portable_record_schema_identity_in_context,
};
pub use static_operand_identity::{
    DeclaredStaticOperandIdentityRequest, StaticOperandIdentityRequest,
};
pub use typed_trees_methods::{ExactOwnerTypeIdentityRequest, TypeIdentityRequest};

use typed_trees_methods::{callable_type_binders, signature_lifetime_binders};

use crate::source_state::TypedTrees;

/// Encode the builtin symbol that source typing selected.
pub fn builtin_type_name(builtin: symbols::BuiltinTypeAtom) -> String {
    application_identity::type_identity::compiler_type_name(&builtin.identity())
}

/// Encode the complete named type for the builtin symbol.
pub fn builtin_type_identity(builtin: symbols::BuiltinTypeAtom) -> String {
    application_identity::type_identity::compiler_type_identity(&builtin.identity())
}

/*
    Every program numbers type identities in its own table, and a program can
    hold another (its product declaration frontier). Under a canonical
    numbering, each program's fields are written under its own table's, and
    the enclosing one is restored after; see `TypeIdentityTable`'s `Record`.
*/
pub(crate) fn write_under_own_numbering(
    program: &TypedTrees,
    output: &mut record_storage::RecordWriter,
    write: impl FnOnce(&mut record_storage::RecordWriter) -> Result<(), record_storage::RecordError>,
) -> Result<(), record_storage::RecordError> {
    let Some(enclosing) = output.take_renumbering::<TypeIdentityId>() else {
        return write(output);
    };
    program.type_identities.renumber_canonically(output);
    let written = write(output);
    output.restore_renumbering::<TypeIdentityId>(Some(enclosing));
    written
}

pub(super) fn program_intern_type_identity(
    program: &TypedTrees,
    identity: String,
) -> TypeIdentityId {
    program.type_identities.intern(&identity)
}
