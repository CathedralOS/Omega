#![forbid(unsafe_code)]

// Shared semantic judgments over Terminal Psi, consumed by source checking,
// native lowering, and the Psi interpreter so all three agree on operation
// meaning, storage layout, call closures, proof obligations, and reference
// lifetimes.
//
// We group the rules into domain subsystems (`access`, `descriptors`,
// `execution`, `invocations`, `proofs`, `references`, `scalars`, `storage`,
// `structural`, `supply`) and re-export their public queries here. The
// operation catalog lives in `execution::operations`, while descriptor result
// and lifetime queries share the dataflow engine under `descriptors/dataflow/`
// and cache per-module analyses in `supply::module_analyses::ModuleAnalyses`.

// This crate is strictly read-only analysis over already-formed Terminal Psi:
// we never mutate IR, emit machine code, or issue the compiler's final
// publication verdict (that belongs to the lowered-form checker in
// `source-to-psi`). When a judgment needs target-specific ABI or object-file
// lowering, it belongs in `psi-to-code`, not here.

#[path = "access/access.rs"]
pub(crate) mod access;
pub mod dependents;
#[path = "descriptors/descriptors.rs"]
pub(crate) mod descriptors;
#[path = "execution/execution.rs"]
mod execution;
#[cfg(test)]
mod fixtures;
#[path = "invocations/invocations.rs"]
mod invocations;
pub(crate) mod machine_arena;
pub mod ordered_work;
#[path = "proofs/proofs.rs"]
mod proofs;
#[path = "references/references.rs"]
pub mod references;
#[path = "../storage-bounds/src/lib.rs"]
pub mod resource_bounds;
#[path = "scalars/scalars.rs"]
pub(crate) mod scalars;
mod slot_worklist;
#[path = "storage/storage.rs"]
pub mod storage;
#[path = "structural/structural.rs"]
pub mod structural;
#[path = "supply/supply.rs"]
mod supply;

pub use content_transformations::{domain_preservation, quotients};
pub use domain_issuance::DeniedEstablishment;
pub(crate) use execution::operations;
pub use execution::{
    control_graph, evaluation_crashes, evaluation_scope, static_reach, suspension_frontier,
};
pub use invocations::{
    call_projection, callable_envelopes, callable_values, calls, entry_values,
    external_completions, normal_completion, synchronous_calls,
};
pub use membership_facts::{
    BodyMemberships, MembershipTest, TestedMembership, same_boundary_memberships,
    service_memberships, test_memberships_in, test_memberships_in_storage,
    validate_boundary_memberships,
};
pub use module_analyses::{
    BorrowedStorageMachineSemantics, BoundaryProviderIndex, DescriptorRowFamily, DescriptorRowView,
    DescriptorRows, MachineSlots, ModuleAnalyses, ReusableModuleAnalyses, StructuralDomainIndex,
};
pub use proof_admission;
pub(crate) use proofs::membership_facts;
pub use proofs::{inhabitation, theorems};
pub use references::reference_ends;
pub use scalar_target_ranges::{
    TargetScalarRange, array_extent_literal_conditions, array_extent_literal_conditions_in,
    layout_call_conditions, layout_call_conditions_in, layout_return_conditions_in,
    target_scalar_ranges, target_scalar_ranges_in,
};
pub use scalars::atomic_update::atomic_read_modify_write;
pub(crate) use scalars::{bytes, scalar_target_ranges};
pub use scalars::{
    float_meaning_sources, numeric_primitives, scalar_conditions, scalar_qualifications,
};
pub(crate) use storage::owned_sequence_bounds;
pub use storage::{plain_affine, synchronization};
pub use structural::{content_transformations, structural_qualifications, substitution};
pub(crate) use supply::domain_issuance;
pub use supply::{
    body_services, logical_providers, module_analyses, packages, provider_candidates,
};

pub(crate) use ::wire::digest_encoder;
pub use access::access_lifecycles::{
    AccessResultContract, access_result_contract, access_view_reference_slot,
    validate_access_lifecycle_plans, validate_access_view_content,
};
pub use access::access_ram_correspondence::{
    AccessRamCorrespondence, access_ram_plan_correspondence, access_reference_correspondence,
};
pub use access::access_view_plans::{
    access_view_matches_lifecycle, borrowed_view_matches_lifecycle, contains_access_carrier,
    contains_access_carrier_in_analyses, validate_access_view_plans,
};
pub(crate) use access::access_view_plans::{
    contains_access_carrier_in_catalog, validate_access_view_catalog,
};
pub use access::accessor_scalar_boundaries::{
    AccessorScalarBoundaryDemand, access_region_projection, accessor_scalar_boundary_demand,
};
pub use calls::closed_conformances;
pub use calls::closed_reach;
pub use calls::compiler_invocation::{
    ChiArtifactShape, ChiExprNodeShape, ChiHandleShape, ChiMachineShape, ChiModuleDataShape,
    ChiOriginShape, ChiOverflowPolicyShape, ChiRankingShape, ChiScalarTypeShape, ChiSecrecyShape,
    ChiSpanRangeShape, ChiStmtNodeShape, ChiStrIdShape, ChiTypeShape, CompileChiRequestShape,
    CompileDiagnosticSeverityShape, CompileDiagnosticShape, CompileProviderResultShape,
    CompileResultShape, CompileStatusShape, CompilerSessionShape, HostedCompilerInvocationShape,
    PsiCanonicalDigestShape, TargetArchitectureShape, TargetEnvironmentShape,
    TargetOperatingSystemShape, hosted_compiler_invocation,
};
pub use calls::program_launcher::{
    CapturedRunResultShape, HostedProgramLauncherShape, RunResultShape, hosted_program_launcher,
};
pub use calls::provider_loader::{
    HostedProviderLoaderShape, ProviderOperationFieldShape, ProviderOperationsShape,
    hosted_provider_loader,
};
pub use descriptors::descriptor_results;
pub use owned_sequence_bounds::closed_owned_sequence_bounds;
pub use references::resident_references::{
    backing_has_granted_domain, backing_range_region_field, resident_reference_plan,
    validate_resident_owner_geometry_in_types,
};
pub use storage::activation_storage;
pub use storage::borrowed_storage;
pub use storage::calling_storage::{callback_storage_has_slots, calling_abi_extent_dependencies};
pub use storage::storage_dependencies::{
    inline_storage_extent_dependencies, storage_operand_dependencies,
};
pub use storage::structural_locals::{
    validate_vacant_structural_local, validate_vacant_structural_local_declaration,
};
pub use structural::nominal_cleanup;
pub use structural::owned_structure;
pub(crate) mod exactly_one {

    pub(crate) fn exactly_one<Row>(
        rows: impl Iterator<Item = Row>,
        keep: impl Fn(&Row) -> bool,
    ) -> Option<Row> {
        let mut matching = rows.filter(|row| keep(row));
        let row = matching.next()?;
        matching.next().is_none().then_some(row)
    }
}
pub use calls::erased_aggregates::aggregate_proof_matches;
pub use calls::invocation_inputs::validate_empty_erased_invocation_inputs;
pub use descriptors::membership_presentations::present_structural_memberships;
pub use domain_preservation::{
    domain_predicate_is_closed, domain_predicate_observes_no_storage,
    reference_preserves_ancestor_qualifications, scalar_field_store_preserves_content,
    scalar_field_store_preserves_domain_content, store_preserves_content,
};
pub use references::reference_completion::{
    BorrowedLoanSource, BorrowedLoanSources, CallLifetimeIndex, ReferenceCompletionError,
    ReferenceCompletionOccurrence, RetainedCallLoan, borrowed_contents_loan_sources,
    borrowed_loan_source, borrowed_loan_sources, callee_may_store_references,
    disposed_reference_on_return, incoming_view_occurrence, incoming_view_query,
    provider_write_footprint, reference_call_lifetimes, reference_call_lifetimes_indexed,
    validate_reference_result_completion,
};
pub use references::reference_origins::{
    BorrowedResultLeaf, BorrowedResultLeafKind, ReferenceCallContract, ReferenceCallOrigin,
    ReferenceCallResult, ReferenceCallSource, ReferenceOriginBinding, ReferenceResultMemberships,
    bind_reference_call_results, bind_reference_origin, borrowed_result_leaves,
    reference_origin_type, reference_result_contents, validate_descriptor_result_regions,
};
pub(crate) use references::reference_origins::{ReferenceInventory, reference_inventory_indexed};
pub use references::reference_storage_geometry::{
    RecordStorageResolver, ReferenceArrayWindow, ReferenceByteWindow, ReferenceRecordField,
    ReferenceRepeatedField, ReferenceScalarStorage, ReferenceStorageGeometry,
    ReferenceStorageProjection, ReferenceStorageRegion, StorageGeometryError,
    UnselectedRecordStorage, authored_field_storage_extent, layout_is_symbolic,
    reference_scalar_storage, reference_storage_layout, reference_storage_projection,
    reference_storage_region, reference_storage_size, scalar_field_storage_geometry,
    schema_field_layout_source,
};
pub use references::{DeclaredReferenceResult, selected_reference_result};
pub use references::{
    boundary_result_lifetimes, boundary_result_lifetimes_match, boundary_result_slots,
};
pub(crate) use references::{
    public_reference_result, public_reference_result_indexed,
    requirement_reference_result_for_machine_indexed,
};
pub use structural::inline_carriers::{
    InlineCarrierError, inline_carrier_declaration, inline_field_presentation,
    validate_inline_carriers,
};
pub use structural::structural_store::{
    StructuralStoreValueError, discardable_store_value, structural_store_value_admitted,
    validate_structural_store_values,
};

pub use access::access_view_referent::{
    AccessViewInputError, AccessViewReferentError, access_view_input_parameter,
    validate_access_view_referent,
};
pub use bytes::byte_carriers::{
    ByteCarrierLayout, ByteCarrierScalarLeaf, byte_carrier_scalar_layout,
};
pub use bytes::byte_sequence_predicates::{
    MachineScalarIndex, ScalarConstantOrigin, ScalarConstants, byte_literal_qualifications_hold,
    byte_literal_qualifications_hold_in, byte_owned_call_result, byte_owned_result_predicates,
    byte_parameter_predicates, byte_parameter_predicates_in, byte_predicate_carrier,
    byte_predicate_requirement, byte_qualification_predicates_in,
    byte_sequence_argument_predicates, byte_sequence_source_predicates, byte_subslice_is_whole,
    byte_transfer_qualifications_hold, byte_transfer_qualifications_hold_indexed,
    incoming_byte_sequence_argument_predicates, pure_byte_qualifications,
    scalar_array_qualifications_hold, scalar_operation_literal, scalar_operation_origin,
    shared_byte_field_copy_predicates,
};
pub use bytes::operation_bounds::{byte_sequence_access_width, operation_safety_goal};
pub use calls::call_composition::{
    BorrowedReferentPresentation, FixedCollectionWindow, borrowed_referent_matches,
    borrowed_referent_presentation, boundary_buffer_capacity, bounded_byte_owner_capacity,
    fixed_byte_array_loan, fixed_byte_array_window, fixed_byte_extent, fixed_byte_storage_window,
    fixed_collection_storage_window, fixed_element_array_extent, shared_boundary_buffer_capacity,
    stored_view_field_presentation,
};
pub(crate) use operations::{OperationSemanticCustody, operation_semantic_row};
pub use operations::{OperationSemanticError, OperationSemanticTag};
pub use references::layout_properties::StructuralLayoutProperties;
pub use references::reference_views::{
    borrowed_field_presentation, descriptor_copy_matches, descriptor_geometry_matches,
    descriptor_reborrow_matches, descriptor_reborrow_shapes_match,
    descriptor_source_projection_accessible, descriptor_value_transfer_matches,
    is_copyable_carrier, mutability_upgrade_shapes_match, mutability_upgrade_source,
    reference_byte_field_compatible, reference_referent_compatible, reference_source_compatible,
    reference_source_projection_accessible, reference_source_projection_compatible,
    reference_source_storage_path, reference_storage_export_byte_width,
    reference_storage_source_compatible, scalar_reference_view_admits,
    shared_byte_descriptor_storage_matches, shared_descriptor_copy_matches,
    shared_direct_byte_descriptor_source, stored_reference_access,
    successor_argument_carrier_matches,
};
pub use references::representation_geometry::{
    ReferenceViewTargetError, all_bit_patterns_are_valid, guaranteed_module_storage_alignment,
    is_proof_gated_boolean_view, reference_byte_window_goal, reference_byte_window_layouts,
    reference_formation_view_compatible, reference_formation_view_compatible_with_properties,
    reference_view_compatible, reference_view_offset_is_zero, validate_reference_view_source,
    validate_reference_view_target, validate_reference_view_target_with_properties,
};
pub use scalars::float_facts::{
    FLOAT_FACT_FINITE, FLOAT_FACT_NON_NAN, FLOAT_FACT_NON_NEGATIVE, FLOAT_FACT_NON_ZERO,
    FloatFactAccumulator, FloatFactMask, collect_proposition_float_facts,
};
pub(crate) use scalars::proof_bearing_scalar::ProofBearingScalarSemanticRow;
pub use scalars::proof_bearing_scalar::{
    CanonicalScalarGoal, ProofBearingScalarLeafSemantics, TrappingIntegerSemantics,
    proof_bearing_scalar_leaf_semantics, trapping_integer_semantics,
};
pub use scalars::scalar_array::{
    PackedArrayRole, PackedFloatRole, packed_float_array_type, packed_float_binary_operand_type,
    packed_float_ternary_operand_type, packed_float_unary_operand_type, packed_integer_array_type,
    packed_integer_ternary_array_type, packed_integer_unary_array_type,
    scalar_array_application_leaf, scalar_array_leaf_declaration,
    scalar_array_leaf_declaration_indexed, scalar_array_leaf_path, scalar_array_leaf_path_with,
    scalar_array_leaf_shape, scalar_array_leaf_shape_indexed,
};
pub use scalars::scalar_field_requirements::{
    scalar_domain_admits_zero, scalar_field_accepts_literal, scalar_field_requirement,
    scalar_field_requires_evidence, scalar_field_requires_initialization_evidence,
};
pub(crate) use scalars::scalar_field_requirements::{
    scalar_field_accepts_zero, scalar_field_entails,
};
pub use scalars::scalar_leaf_schema::{
    ScalarLeafCrashPolicy, ScalarLeafDenotation, ScalarLeafFactShape, ScalarLeafFrontierPolicy,
    ScalarLeafGoalShape, ScalarLeafOperandShape, ScalarLeafResultShape, ScalarLeafSchema,
    ScalarLeafWorkPolicy,
};
pub use scalars::scalar_leaf_semantics::{
    GoalFreeScalarLeafSemantics, SortedValueTypes, ValueTypes, goal_free_scalar_leaf_semantics,
    validate_goal_free_scalar_leaf_types,
};
pub use storage::arrival_storage::{
    arrival_parameter, arrival_parameter_canonical, borrowed_storage_parameter,
    borrowed_storage_reference_ceiling, borrowed_view_payload_parameter,
    descriptor_parameter_access, projection_before_edge, structural_argument_source,
    structural_argument_source_canonical, structural_projection_authority,
    view_descriptor_parameter, view_descriptor_projected_qualifications,
};
pub use storage::collection_backing::{
    CollectionBacking, CollectionExtent, CollectionStorage, CollectionViewDescriptor,
    collection_backing, collection_view_descriptor,
};
pub(crate) use storage::storage_regions::{
    canonical_field_storage_region, canonical_storage_region, crosses_unaliased_reference,
    projected_storage_region,
};
pub(crate) use storage::zero_valid_storage::scalar_declaration_accepts_zero;
pub use structural::atomic_cell::atomic_cell_type;
#[cfg(test)]
pub(crate) use structural::partial_affine::partial_affine_residuals_in_regions;
pub(crate) use structural::partial_affine::{
    partial_affine_residuals, partial_affine_residuals_in_regions_with_cases,
    structural_region_is_vacant,
};
pub use structural::primitive_place::{
    Position, RuntimeIndexGoalError, StructuralDeclarations, StructuralStorageSelection,
    borrowed_primitive_projection_declaration, borrowed_projection_type,
    borrowed_storage_field_type, canonical_inline_region, canonical_primitive_path,
    canonical_primitive_read_path, canonical_primitive_read_type, canonical_read_projection,
    canonical_static_projection, inline_descriptor_type, preceding_collection_length,
    primitive_projection_declaration, primitive_projection_restriction, primitive_projection_type,
    primitive_read_projection_type, primitive_store_preserves_custody,
    projection_stays_in_inline_storage, runtime_read_projection_tip, runtime_structural_copy_type,
    runtime_structural_path_tip, scalar_index_bound, static_projection_tip,
    stored_descriptor_paths, visit_runtime_index_goals,
};
pub(crate) use structural::primitive_place::{
    byte_carrier_geometry_matches, primitive_operation_projection_type, primitive_read_field,
    projection_storage_dependencies,
};
pub use structural::record_field::{
    CasePayloadCarrier, SequenceFieldObservation, StructuralCarrier, case_payload_carrier,
    observed_field_backing_access, observed_field_declaration, projected_field_declaration,
    record_field_carrier, resolved_structural_path, runtime_structural_field,
    sequence_field_allows_observation, static_field_projection,
};
pub use structural::shared_mutation::{SharedMutation, shared_mutation, shared_mutation_indexed};
pub(crate) use structural::static_path::canonical_storage_dependencies;
pub use structural::static_path::{
    canonical_case_leaf_type, canonical_structural_path_tip, canonical_structural_storage_path,
    constant_runtime_index, qualification_path_carrier, runtime_index_selects,
    structural_memberships_disjoint_from_write, structural_paths_may_overlap,
    structural_paths_select_same_location, visit_canonical_inline_carriers,
};
pub(crate) use structural::structural_effect::StructuralEffectExternalEffect;
pub use structural::structural_effect::{
    StructuralEffectAction, StructuralEffectCustody, StructuralEffectFrontierPolicy,
    StructuralEffectGoalShape, StructuralEffectLeafSchema, StructuralEffectObservation,
    StructuralEffectResultShape, StructuralEffectSemanticRow, StructuralEffectWorkPolicy,
    byte_predicate_equation, element_view_leaf_scalar, element_view_read_scalar,
    same_descriptor_coordinate, structural_effect_leaf_observation,
};
pub use structural::structural_window::{
    structural_window_origins, structural_window_projection, structural_window_selects_child,
};
pub(crate) use structural::zeroed_structural::zeroed_structural_types_and_fields_satisfy_indexed;
pub use structural::zeroed_structural::{
    EstablishedErasedStructuralField, RepeatedZeroedElement, ZeroedStructuralLeaf,
    ZeroedStructuralStorage, zeroed_projected_byte_qualifications_hold, zeroed_structural_leaves,
    zeroed_structural_leaves_modulo_references, zeroed_structural_shape,
    zeroed_structural_shape_indexed, zeroed_structural_storage,
};
pub use terminal_psi::types::representation_views::{
    ScalarRepresentationViewPair, ScalarViewValue, declaration as representation_view_declaration,
    reference_storage_byte_width, reference_storage_view_is_compatible,
    scalar_reference_view_is_total, scalar_reference_view_value,
};

pub use descriptors::descriptor_lifetimes;

pub use storage::representation_regions::{
    ElementViewRegionGeometry, RepresentationElementLayout, RepresentationScalarLeaf,
    element_view_shape_region_geometry, representation_byte_extent, representation_element_layout,
    whole_representation_count_goal, whole_representation_region_goal,
};

pub(crate) use storage::element_representation::element_representation_layout;
pub use storage::element_representation::{
    ElementRepresentationLayout, ElementRepresentationLeaf, ElementRepresentationRelation,
    element_representation_relation,
};

pub use storage::collection_backing::collection_view_preserves_coordinates;

pub use structural::structural_claims::{
    ResultClaimCatalogError, result_claim_bindings_match_returns, result_claim_paths_match_returns,
    structural_claim_paths_may_overlap, validate_result_claim_catalog,
    validate_result_claim_catalog_in,
};

pub use scalars::scalar_observations::{
    fixed_array_length, indexed_borrowed_scalar_declaration, known_storage_alignment,
    layout_observation_bound, scalar_application_read_equation, storage_alignment_bounds,
    storage_alignment_fact, structural_observation_bound, structural_observation_upper_bound,
    structural_read_byte_sequence_carrier, structural_read_byte_sequence_carrier_with_extents,
    structural_read_scalar_type, structural_read_type_with_crossings,
    structural_read_type_with_extents,
};

pub use access::access_ram_origins::{
    AccessRamFormation, AccessRamOrigin, AccessRamOriginAnalysis, MachineReachability,
};

pub use descriptors::primitive_store_memberships::{
    IntrinsicMemberships, lift_scalar_predicate_to_primitive_place, primitive_scalar_memberships,
    primitive_store_byte_predicates, primitive_store_preserves_scalar_memberships,
    primitive_store_restriction,
};

pub(crate) use structural::structural_declarations::{structural_declaration, structural_shape};

/// Release thread-local semantic, dataflow, affine, proof-admission, and kernel scratch on this thread.
pub fn purge_thread_local_scratch() {
    descriptors::purge_thread_local_scratch();
    machine_arena::purge_thread_local_scratch();
    proofs::membership_facts::purge_thread_local_scratch();
    storage::purge_thread_local_scratch();
    supply::purge_thread_local_scratch();
    proof_admission::purge_thread_local_scratch();
}
