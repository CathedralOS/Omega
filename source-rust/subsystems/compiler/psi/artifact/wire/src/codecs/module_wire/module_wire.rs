/*
Ordered top-level section encoder and decoder (`encode_raw`, `decode_module_body`) for
`TerminalModule`, including interned identities, domain declarations, boundary requirements,
access views/lifecycles, quotients, native layouts, and scalar conditions.
*/

pub(crate) mod calls;
pub(crate) mod layouts;
pub(crate) mod proofs;
pub(crate) mod scalars;
pub(crate) mod storage;

pub(crate) use calls::{
    boundary_application_wire, callable_wire, callback_application_wire, calling_signature_wire,
    operation_crash_contract_wire, suspension_wire, task_activation_wire,
};
pub(crate) use layouts::{native_layout_wire, opaque_representation_wire, target_layout_wire};
pub(crate) use proofs::{
    closed_conformance_wire, proof_output_wire, proof_scope_wire, theorem_parameter_wire,
};
pub(crate) use scalars::{
    folded_constant_wire, scalar_application_wire, scalar_block_invariant_wire,
    scalar_condition_wire, scalar_predicate_wire,
};
pub(crate) use storage::{
    borrow_wire, installed_interrupt_wire, recursive_component_wire, unoptimized_behavior_wire,
};

use super::super::external_provider_wire;
pub(crate) use psi_callable_encoding::catalogs as callable_values_wire;
pub(crate) use psi_callable_encoding::evidence as evidence_wire;
pub(crate) use psi_declaration_encoding::access::inputs as access_view_wire;
pub(crate) use psi_declaration_encoding::access::lifecycles as access_lifecycle_wire;
pub(crate) use psi_declaration_encoding::access::views as access_view_plan_wire;
pub(crate) use psi_declaration_encoding::dispatch as dynamic_dispatch_wire;
pub(crate) use psi_declaration_encoding::domains as declaration_wire;
pub(crate) use psi_declaration_encoding::quotients as quotient_wire;
pub(crate) use psi_declaration_encoding::terms::float_meaning as float_meaning_wire;

use terminal_psi::{
    TerminalIdentityFormation, TerminalIdentityFormations, TerminalIdentityIndex,
    TerminalIdentityTable, TerminalIndexedTheorem, TerminalMathematicalCarrier, TerminalModule,
    TerminalRootServiceReach, VocabularyMarker,
};

use super::super::wire::{Reader, Writer, decode_bytes, strictly_increasing};
use super::super::wire_fields::{
    Field, Id, Ids, List, MachineDeclaration, Optional, Referent, StructuralType, U32,
    delegated_fields, wire_record,
};
use super::super::{CodecError, FORMAT_MARKER, MAGIC};
use terminal_psi::AssemblyLinearDisposal;

delegated_fields! {
    ScalarQualifications: terminal_psi::ScalarQualificationCatalog
        => super::super::scalar_qualification_wire::encode, super::super::scalar_qualification_wire::decode;
    ScalarApplications: terminal_psi::ScalarApplications
        => scalar_application_wire::encode, scalar_application_wire::decode;
    AccessViewPlan: terminal_psi::TerminalAccessViewPlan
        => access_view_plan_wire::encode, access_view_plan_wire::decode;
    AccessLifecycle: terminal_psi::TerminalAccessLifecyclePlan
        => access_lifecycle_wire::encode, access_lifecycle_wire::decode;
    ExternalProvider: terminal_psi::ExternalProviderConformance
        => external_provider_wire::encode, external_provider_wire::decode;
    ProviderCandidate: terminal_psi::ProviderCandidateConformance
        => super::super::provider_candidate_wire::encode_provider_candidate,
           super::super::provider_candidate_wire::decode_provider_candidate;
    SuspensionPlan: terminal_psi::TerminalSuspensionCallPlan
        => suspension_wire::encode_suspension_call_plan,
           suspension_wire::decode_suspension_call_plan;
    Machine: terminal_psi::TerminalMachine
        => super::super::machine_wire::encode_machine, super::super::machine_wire::decode_machine;
    BoundaryDemand: terminal_psi::TerminalBoundaryApplicationDemand
        => boundary_application_wire::encode_demand, boundary_application_wire::decode_demand;
    BoundaryCandidate: terminal_psi::BoundaryApplicationCandidate
        => boundary_application_wire::encode_candidate, boundary_application_wire::decode_candidate;
}

// The saved module interleaves fields from several parts of the in-memory model.
// Use the same exhaustive pattern to borrow fields for writing and assemble them
// after reading. The field codecs below run in the order of the published format.
macro_rules! module_wire_record {
    ($model:ident $layout:tt; $($field:ident: $codec:ty,)*) => {
        struct Module;

        impl Field<$model> for Module {
            fn write(writer: &mut Writer, module: &$model) -> Result<(), CodecError> {
                let $model $layout = module;
                $(<$codec as Field<_>>::write(writer, $field)?;)*
                Ok(())
            }

            fn read(reader: &mut Reader<'_>) -> Result<$model, CodecError> {
                $(let $field = <$codec as Field<_>>::read(reader)?;)*
                Ok($model $layout)
            }
        }
    };
}

module_wire_record! {
    TerminalModule {
        vocabulary_marker,
        identities,
        entry,
        machines,
        types: terminal_psi::TypeDeclarations {
            scalar_qualifications,
            structural_types,
            structural_referents,
            structural_domains,
            structural_qualification_changes,
            opaque_representations,
            mathematical_carriers,
            identity_formations,
            quotients,
        },
        scalars: terminal_psi::ScalarDeclarations {
            scalar_applications,
            folded_constants,
            float_meaning_projections,
            float_meaning_equalities,
            scalar_predicate_definitions,
        },
        interfaces: terminal_psi::ProgramInterfaces {
            services,
            root_service_reach,
            boundary_machines,
            calling_signatures,
            calling_abi_signatures,
            calling_policy_requests,
            service_schemas,
            program_entry_contracts,
            provider_selections,
            provider_exports,
            external_providers,
            provider_candidates,
            provider_instance_requirements,
            boundary_application_candidates,
            callback_applications,
            installed_interrupt_registrations,
            boundary_application_demands,
        },
        access: terminal_psi::AccessDeclarations {
            access_view_inputs,
            access_view_plans,
            access_lifecycle_plans,
            reborrow_restored_call_uses,
        },
        execution: terminal_psi::ExecutionDeclarations {
            callables,
            packages,
            unoptimized_behavior,
            declaration_contracts,
            suspension_call_plan_count,
            suspension_call_sites,
            suspension_call_plans,
            task_activation_demands,
        },
        proofs: terminal_psi::ProgramProofs {
            theorem_parameters,
            theorem_applications,
            theorem_citations,
            indexed_theorems,
            proposition_declarations,
            proposition_applications,
            evidence_terms,
            evidence_contract_lanes,
            proof_output_calls,
            proof_recursive_components,
            scalar_block_invariants,
            operation_crash_contracts,
            closed_conformance_applications,
            assembly_linear_disposals,
        },
        layouts: terminal_psi::LayoutDeclarations {
            target_layout_applications,
            native_layouts,
        },
    };
    vocabulary_marker: Vocabulary,
    entry: Optional<callable_wire::Callable>,
    identities: Identities,
    theorem_parameters: List<theorem_parameter_wire::Parameter>,
    theorem_applications: List<theorem_parameter_wire::Application>,
    theorem_citations: List<theorem_parameter_wire::Citation>,
    indexed_theorems: List<IndexedTheorem>,
    mathematical_carriers: List<MathematicalCarrier>,
    identity_formations: IdentityFormations,
    scalar_qualifications: ScalarQualifications,
    quotients: quotient_wire::Catalog,
    folded_constants: folded_constant_wire::Closure,
    scalar_applications: ScalarApplications,
    structural_types: List<StructuralType>,
    structural_referents: List<Referent>,
    structural_domains: List<declaration_wire::Domain>,
    structural_qualification_changes: List<super::super::structural_result_wire::QualificationChange>,
    services: List<declaration_wire::Service>,
    root_service_reach: RootServiceReach,
    access_view_plans: List<AccessViewPlan>,
    access_lifecycle_plans: List<AccessLifecycle>,
    access_view_inputs: List<access_view_wire::Input>,
    reborrow_restored_call_uses: List<borrow_wire::RestoredCallUse>,
    boundary_machines: List<super::super::structural_signature_wire::BoundaryMachine>,
    calling_signatures: List<calling_signature_wire::Declaration>,
    calling_abi_signatures: List<calling_signature_wire::AbiDeclaration>,
    calling_policy_requests: List<calling_signature_wire::PolicyRequest>,
    service_schemas: List<crate::service_schema_wire::Schema>,
    program_entry_contracts: List<crate::service_schema_wire::EntryContract>,
    provider_selections: List<crate::service_schema_wire::ProviderSelection>,
    provider_exports: List<crate::service_schema_wire::ProviderExport>,
    opaque_representations: List<opaque_representation_wire::Representation>,
    unoptimized_behavior: List<unoptimized_behavior_wire::Behavior>,
    external_providers: List<ExternalProvider>,
    provider_candidates: List<ProviderCandidate>,
    provider_instance_requirements: List<super::super::provider_candidate_wire::InstanceRequirements>,
    callables: callable_values_wire::Catalog,
    float_meaning_projections: List<float_meaning_wire::Projection>,
    float_meaning_equalities: List<float_meaning_wire::Equality>,
    proposition_declarations: List<super::super::proof_declaration_wire::Declaration>,
    scalar_predicate_definitions: List<super::super::proof_declaration_wire::ScalarPredicate>,
    proposition_applications: List<super::super::proof_declaration_wire::Application>,
    evidence_terms: List<evidence_wire::Term>,
    evidence_contract_lanes: List<evidence_wire::Lane>,
    proof_output_calls: List<proof_output_wire::Call>,
    proof_recursive_components: List<recursive_component_wire::Component>,
    closed_conformance_applications: List<closed_conformance_wire::Application>,
    suspension_call_plan_count: U32,
    suspension_call_sites: List<suspension_wire::CallSite>,
    suspension_call_plans: List<SuspensionPlan>,
    scalar_block_invariants: List<scalar_block_invariant_wire::Invariant>,
    operation_crash_contracts: List<operation_crash_contract_wire::Contract>,
    declaration_contracts: List<super::super::contract_wire::Contract>,
    machines: ParallelMachines,
    target_layout_applications: List<target_layout_wire::Application>,
    native_layouts: native_layout_wire::Catalog,
    boundary_application_demands: List<BoundaryDemand>,
    callback_applications: List<callback_application_wire::Application>,
    installed_interrupt_registrations: List<installed_interrupt_wire::Registration>,
    boundary_application_candidates: List<BoundaryCandidate>,
    task_activation_demands: List<task_activation_wire::Demand>,
    packages: crate::package_wire::Catalog,
    assembly_linear_disposals: List<AssemblyLinearDisposalRow>,
}

wire_record! {
    AssemblyLinearDisposalRow: AssemblyLinearDisposal {
        machine: Id,
        parameter: Id,
    }
}

wire_record! {
    RootServiceReach: TerminalRootServiceReach {
        concrete: Ids,
        installation_dependencies: List<declaration_wire::ReachDependency>,
    }
}

struct ParallelMachines;
impl Field<Vec<terminal_psi::TerminalMachine>> for ParallelMachines {
    fn write(
        writer: &mut Writer,
        values: &Vec<terminal_psi::TerminalMachine>,
    ) -> Result<(), CodecError> {
        const CHUNK_SIZE: usize = 128;
        if worker_budget::current_workers() > 1 && values.len() >= 2 {
            use worker_budget::prelude::*;
            writer.len("list", values.len())?;
            for chunk in values.chunks(CHUNK_SIZE) {
                let encoded: Vec<(Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes)> = chunk
                    .par_iter()
                    .map(|machine| {
                        let mut local = Writer::default();
                        Machine::write(&mut local, machine)?;
                        Ok(local.finish_with_integer_types())
                    })
                    .collect::<Result<Vec<_>, CodecError>>()?;
                let chunk_bytes: usize = encoded.iter().map(|(bytes, _)| bytes.len()).sum();
                writer.reserve(chunk_bytes);
                for (bytes, types) in encoded {
                    writer.append_encoded(&bytes, types);
                }
            }
            Ok(())
        } else {
            List::<Machine>::write(writer, values)
        }
    }

    fn read(reader: &mut Reader<'_>) -> Result<Vec<terminal_psi::TerminalMachine>, CodecError> {
        List::<Machine>::read(reader)
    }
}

struct Vocabulary;
impl Field<VocabularyMarker> for Vocabulary {
    fn write(writer: &mut Writer, value: &VocabularyMarker) -> Result<(), CodecError> {
        writer.u16(value.get());
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<VocabularyMarker, CodecError> {
        let raw = reader.u16()?;
        if raw != VocabularyMarker::CURRENT.get() {
            return Err(CodecError::UnsupportedVocabularyMarker(raw));
        }
        Ok(VocabularyMarker::CURRENT)
    }
}

struct Identities;
impl Field<TerminalIdentityTable> for Identities {
    fn write(writer: &mut Writer, value: &TerminalIdentityTable) -> Result<(), CodecError> {
        writer.strings("identity", value.entries())
    }
    fn read(reader: &mut Reader<'_>) -> Result<TerminalIdentityTable, CodecError> {
        let entries = reader.strings("identity")?;
        if entries.first().map(String::as_str) != Some("") {
            return Err(CodecError::MalformedStructuralFoundation(
                "identity table must begin with the empty identity",
            ));
        }
        let tail = &entries[1..];
        if tail.iter().any(String::is_empty) {
            return Err(CodecError::MalformedStructuralFoundation(
                "identity table entries must be non-empty and unique",
            ));
        }
        // Skip allocating and sorting a duplicate-check vector when the tail is
        // trivially unique (len <= 1) or already strictly sorted.
        if tail.len() >= 2 && !tail.windows(2).all(|pair| pair[0] < pair[1]) {
            let mut seen: Vec<&str> = tail.iter().map(String::as_str).collect();
            seen.sort_unstable();
            if seen.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(CodecError::MalformedStructuralFoundation(
                    "identity table entries must be non-empty and unique",
                ));
            }
        }
        Ok(TerminalIdentityTable::from(entries))
    }
}

struct IndexedTheorem;
impl Field<TerminalIndexedTheorem> for IndexedTheorem {
    fn write(writer: &mut Writer, value: &TerminalIndexedTheorem) -> Result<(), CodecError> {
        MachineDeclaration::write(writer, &value.source_contract)?;
        writer.u32(value.ensure_ordinal);
        writer.u32(value.evidence_source_position);
        writer.u32(value.type_identity.0);
        writer.len("indexed theorem proof evidence", value.proof_evidence.len())?;
        writer.bytes(&value.proof_evidence);
        List::<U32>::write(writer, &value.assumption_closure)
    }
    fn read(reader: &mut Reader<'_>) -> Result<TerminalIndexedTheorem, CodecError> {
        let source_contract = MachineDeclaration::read(reader)?;
        let ensure_ordinal = reader.u32()?;
        let evidence_source_position = reader.u32()?;
        let type_identity = TerminalIdentityIndex(reader.u32()?);
        let proof_evidence = decode_bytes(reader)?;
        super::super::mathematical_proof_evidence_wire::decode_mathematical_proof_evidence(
            &proof_evidence,
        )?;
        let assumption_closure = List::<U32>::read(reader)?;
        if type_identity.is_absent() || !strictly_increasing(assumption_closure.iter().copied()) {
            return Err(CodecError::MalformedMathematicalProofEvidence(
                "invalid indexed theorem root",
            ));
        }
        Ok(TerminalIndexedTheorem {
            source_contract,
            ensure_ordinal,
            evidence_source_position,
            type_identity,
            proof_evidence,
            assumption_closure,
        })
    }
}

struct MathematicalCarrier;
impl Field<TerminalMathematicalCarrier> for MathematicalCarrier {
    fn write(writer: &mut Writer, value: &TerminalMathematicalCarrier) -> Result<(), CodecError> {
        writer.u32(value.type_identity.0);
        writer.len("mathematical carrier key", value.carrier_key.len())?;
        writer.bytes(&value.carrier_key);
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<TerminalMathematicalCarrier, CodecError> {
        let type_identity = TerminalIdentityIndex(reader.u32()?);
        let carrier_key = decode_bytes(reader)?;
        let decoded =
            super::super::mathematical_proof_evidence_wire::decode_mathematical_proof_evidence(
                &carrier_key,
            )?;
        if type_identity.is_absent()
            || decoded.proof_evidence.level_arity != 0
            || !decoded.proof_evidence.context.is_empty()
            || !decoded
                .arena
                .structurally_equal(decoded.proof_evidence.term, decoded.proof_evidence.expected)
        {
            return Err(CodecError::MalformedMathematicalProofEvidence(
                "invalid mathematical carrier key",
            ));
        }
        Ok(TerminalMathematicalCarrier {
            type_identity,
            carrier_key,
        })
    }
}

wire_record! {
    IdentityFormation: TerminalIdentityFormation {
        source_owner: super::super::wire_fields::Index,
        source_carrier: super::super::wire_fields::Index,
        declaration: U32,
        subject_origins: List<(U32, U32)>,
        subject_carriers: List<super::super::wire_fields::Index>,
    }
    IdentityFormations: TerminalIdentityFormations {
        rows: List<IdentityFormation>,
        proof_evidence: super::super::wire_fields::Bytes,
    }
}

#[cfg(any(test, feature = "test-support"))]
pub fn encode_raw(module: &TerminalModule) -> Result<Vec<u8>, CodecError> {
    encode_raw_closed(module).map(|(bytes, _)| bytes)
}

pub(crate) fn encode_raw_closed(
    module: &TerminalModule,
) -> Result<(Vec<u8>, crate::ClosedTypeCatalog), CodecError> {
    let mut writer = Writer::default();
    writer.bytes(MAGIC);
    writer.u16(FORMAT_MARKER);
    Module::write(&mut writer, module)?;
    let (bytes, integers) = writer.finish_with_integer_types();
    Ok((
        bytes,
        crate::ClosedTypeCatalog::from_encoded_integers(integers),
    ))
}

pub(crate) fn decode_module_body(reader: &mut Reader<'_>) -> Result<TerminalModule, CodecError> {
    Module::read(reader)
}
