// Module header and field-to-table assignment. The layout pattern exhaustively
// binds the model for both directions and preserves declaration digest order.
// Scope boundary: this module owns top-level section ordering and local decode invariants
// (matching `VocabularyMarker::CURRENT`, unique non-empty identity table prefixed by `""`,
// strictly increasing theorem assumption closures, and closed mathematical carrier keys).
// Cross-section canonical-order checks and semantic validation live outside `module_wire`.

pub(crate) mod calls;
pub(crate) mod layouts;
mod package_owners;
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
use super::super::{CodecError, MAGIC, WIRE_FORMAT_MARKER};
use terminal_psi::AssemblyLinearDisposal;

delegated_fields! {
    ScalarQualifications: terminal_psi::ScalarQualificationCatalog
        => super::super::scalar_qualification_wire::encode, super::super::scalar_qualification_wire::decode;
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
    BoundaryDemand: terminal_psi::TerminalBoundaryApplicationDemand
        => boundary_application_wire::encode_demand, boundary_application_wire::decode_demand;
    BoundaryCandidate: terminal_psi::BoundaryApplicationCandidate
        => boundary_application_wire::encode_candidate, boundary_application_wire::decode_candidate;
}

use crate::columns::{self, MACHINES, Tables};
use crate::packed;
// A source package key commits to every input byte. Use the dense names of
// the machines being checked in the proof index. Keep shared type names and
// other declarations byte-exact. The publication writer never uses this path.
fn machine_names(module: &TerminalModule) -> Result<Vec<bool>, CodecError> {
    let mut names = vec![false; module.identities.entries().len()];
    for machine in &module.machines {
        if let Some(declaration) = &machine.declaration {
            for name in [
                declaration.machine.identity(),
                declaration.state.identity(),
                declaration.semantic_declaration,
                declaration.callable,
            ] {
                if name != TerminalIdentityIndex::ABSENT {
                    *names.get_mut(name.0 as usize).ok_or(
                        CodecError::MalformedStructuralFoundation(
                            "machine name outside identity table",
                        ),
                    )? = true;
                }
            }
        }
    }
    Ok(names)
}

macro_rules! proof_field {
    ($writer:ident, $names:ident, service_schemas, $value:ident, $codec:ty) => {
        <$codec>::write(
            $writer,
            $value,
            crate::service_schema_wire::Layout::Commitment,
        )?
    };
    ($writer:ident, $names:ident, identities, $value:ident, $codec:ty) => {{
        $writer.len("identity", $names.len())?;
        for (name, local) in $value.entries().iter().zip(&$names) {
            $writer.string("identity", if *local { "" } else { name })?;
        }
    }};
    ($writer:ident, $names:ident, scalar_applications, $value:ident, $codec:ty) => {
        scalar_application_wire::encode_with_names(
            $writer,
            $value,
            proof_scope_wire::Encoding::Digest(&$names),
        )?
    };
    ($writer:ident, $names:ident, $field:ident, $value:ident, $codec:ty) => {
        <$codec as Field<_>>::write($writer, $value)?
    };
}

// Charge package and method owner expansion to the same load account.
// Keep the column list authoritative for both machine representations.
macro_rules! write_column_field {
    (service_schemas, $writer:expr, $value:ident, $codec:ty, $module:ident) => {
        <$codec>::write(
            $writer,
            $value,
            crate::service_schema_wire::Layout::Artifact,
        )
    };
    (scalar_applications, $writer:expr, $value:ident, $codec:ty, $module:ident) => {
        scalar_application_wire::encode_with_names(
            $writer,
            $value,
            proof_scope_wire::Encoding::Wire(&$module.identities),
        )
    };
    (identities, $writer:expr, $value:ident, $codec:ty, $module:ident) => {
        package_owners::write($writer, $value.entries())
    };
    ($field:ident, $writer:expr, $value:ident, $codec:ty, $module:ident) => {
        <$codec as Field<_>>::write($writer, $value)
    };
}
macro_rules! read_column_field {
    (service_schemas, $reader:expr, $account:ident, $codec:ty, $names:ident) => {
        <$codec>::read($reader, $account)
    };
    (scalar_applications, $reader:expr, $account:ident, $codec:ty, $names:ident) => {
        scalar_application_wire::decode($reader, &$names, $account)
    };
    (identities, $reader:expr, $account:ident, $codec:ty, $names:ident) => {
        read_identities($reader, $account)
    };
    ($field:ident, $reader:expr, $account:ident, $codec:ty, $names:ident) => {
        <$codec as Field<_>>::read($reader)
    };
}

/// The scope's leading callable rows and the machine column advance in
/// lockstep. Stop at the first other declaration kind. Never search by name.
#[derive(Clone, Copy)]
struct CallablePrefix<'scope>(&'scope [terminal_psi::ProofScopeDeclaration]);

impl<'scope> CallablePrefix<'scope> {
    fn new(scope: &'scope terminal_psi::ProofApplicationScope) -> Self {
        let rows = scope.declarations.storage_slice();
        let count = rows
            .iter()
            .take_while(|row| matches!(row, terminal_psi::ProofScopeDeclaration::Callable(_)))
            .count();
        Self(&rows[..count])
    }

    fn at(self, slot: usize) -> Option<&'scope terminal_psi::CheckedMachineDeclaration> {
        if let Some(terminal_psi::ProofScopeDeclaration::Callable(row)) = self.0.get(slot) {
            Some(row)
        } else {
            None
        }
    }
}

macro_rules! module_wire_record {
    ($model:ident $layout:tt; $vocabulary:ident, $machines:ident, $wave_bodies:ident, $names:ident, $applications:ident; $($table:ident $field:ident: $codec:ty,)*) => {
        struct Module;
        impl Module {
            fn write_column(
                module: &$model,
                target_column: usize,
            ) -> Result<(Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes), CodecError> {
                let $model $layout = module;
                let _ = ($vocabulary, $machines, $wave_bodies);
                let mut writer = Writer::default();
                $(
                    if columns::$table == target_column {
                        write_column_field!($field, &mut writer, $field, $codec, module)?;
                    }
                )*
                Ok(writer.finish_with_integer_types())
            }

            fn write_headers_parallel(
                module: &$model,
            ) -> Result<[(Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes); 3], CodecError>
            {
                let write_column = |column| Self::write_column(module, column);
                if worker_budget::current_workers() <= 1 {
                    return Ok([
                        write_column(columns::IDENTITIES)?,
                        write_column(columns::DECLARATIONS)?,
                        write_column(columns::PROOFS)?,
                    ]);
                }
                let (identities, (declarations, proofs)) = worker_budget::join(
                    || write_column(columns::IDENTITIES),
                    || {
                        worker_budget::join(
                            || write_column(columns::DECLARATIONS),
                            || write_column(columns::PROOFS),
                        )
                    },
                );
                Ok([identities?, declarations?, proofs?])
            }

            // Exercise exactly the same field codecs for admission and integer
            // membership. Discard the scratch bytes after each independent row.
            fn close(tables: &mut Tables<Writer>, module: &$model) -> Result<(), CodecError> {
                let $model $layout = module;
                let _ = ($vocabulary, $wave_bodies);
                $(
                    write_column_field!($field, &mut tables[columns::$table], $field, $codec, module)?;
                    tables[columns::$table].clear();
                )*
                tables[MACHINES].len("machines", $machines.len())?;
                let shared = CallablePrefix::new(&$applications.proof_scope);
                for (slot, machine) in $machines.iter().enumerate() {
                    if let Some(body) = module.machine_body(slot) {
                        crate::machine_wire::write_machine_row_from_slab(tables, machine, shared.at(slot), body)?;
                    } else {
                        crate::machine_wire::write_machine_row(tables, machine, shared.at(slot))?;
                    }
                    for column in &mut tables[MACHINES..] {
                        column.clear();
                    }
                }
                Ok(())
            }

            fn read(
                tables: &mut Tables<Reader<'_>>,
                $vocabulary: VocabularyMarker,
                account: &mut crate::LoadAccount,
            ) -> Result<$model, CodecError> {
                $(let $field = read_column_field!($field, &mut tables[columns::$table], account, $codec, $names)?;)*
                let shared = CallablePrefix::new(&$applications.proof_scope);
                let count = tables[MACHINES].count()? as usize;
                let mut slot = 0;
                let $machines = columns::rows(tables, MACHINES, count, |tables| {
                    let machine = crate::machine_wire::read_machine_row(tables, shared.at(slot))?;
                    slot += 1;
                    Ok(machine)
                })?;
                let $wave_bodies = terminal_psi::machines::WaveBodyTable::new();
                Ok($model $layout)
            }

            fn read_into_wave_bodies(
                tables: &mut Tables<Reader<'_>>,
                $vocabulary: VocabularyMarker,
                account: &mut crate::LoadAccount,
            ) -> Result<$model, CodecError> {
                $(let $field = read_column_field!($field, &mut tables[columns::$table], account, $codec, $names)?;)*
                let shared = CallablePrefix::new(&$applications.proof_scope);
                let count = tables[MACHINES].count()? as usize;
                if count > tables[MACHINES].remaining() {
                    return Err(CodecError::UnexpectedEnd);
                }
                let mut builder = terminal_psi::machines::body_slab::WaveBodyBuilder::new(0);
                let mut $machines = Vec::with_capacity(count);
                let mut spans = Vec::with_capacity(count);
                for slot in 0..count {
                    let (machine, span) =
                        crate::machine_wire::read_machine_row_into_slab(tables, shared.at(slot), &mut builder)?;
                    $machines.push(machine);
                    spans.push(span);
                }
                let $wave_bodies = terminal_psi::machines::WaveBodyTable::from_parts(
                    vec![std::sync::Arc::new(builder.finish())],
                    spans,
                );
                Ok($model $layout)
            }

            fn write_declarations(writer: &mut Writer, module: &$model) -> Result<(), CodecError> {
                let $model $layout = module;
                let _ = ($machines, $wave_bodies);
                Vocabulary::write(writer, $vocabulary)?;
                let names = machine_names(module)?;
                $(proof_field!(writer, names, $field, $field, $codec);)*
                Ok(())
            }
        }
    };
}

// @Volatile: the field list below defines the published section order for `WIRE_FORMAT_MARKER`;
// reordering, inserting, or removing a section requires bumping `WIRE_FORMAT_MARKER` and updating
// `encoding.md`.
module_wire_record! {
    TerminalModule {
        vocabulary_marker,
        identities,
        entry,
        machines,
        wave_bodies,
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
    vocabulary_marker, machines, wave_bodies, identities, scalar_applications;
    DECLARATIONS entry: Optional<callable_wire::Callable>,
    IDENTITIES identities: Identities,
    PROOFS theorem_parameters: List<theorem_parameter_wire::Parameter>,
    PROOFS theorem_applications: List<theorem_parameter_wire::Application>,
    PROOFS theorem_citations: List<theorem_parameter_wire::Citation>,
    PROOFS indexed_theorems: List<IndexedTheorem>,
    PROOFS mathematical_carriers: List<MathematicalCarrier>,
    PROOFS identity_formations: IdentityFormations,
    DECLARATIONS scalar_qualifications: ScalarQualifications,
    DECLARATIONS quotients: quotient_wire::Catalog,
    DECLARATIONS folded_constants: folded_constant_wire::Closure,
    DECLARATIONS scalar_applications: ScalarApplications,
    DECLARATIONS structural_types: List<StructuralType>,
    DECLARATIONS structural_referents: List<Referent>,
    DECLARATIONS structural_domains: List<declaration_wire::Domain>,
    DECLARATIONS structural_qualification_changes: List<super::super::structural_result_wire::QualificationChange>,
    DECLARATIONS services: List<declaration_wire::Service>,
    DECLARATIONS root_service_reach: RootServiceReach,
    DECLARATIONS access_view_plans: List<AccessViewPlan>,
    DECLARATIONS access_lifecycle_plans: List<AccessLifecycle>,
    DECLARATIONS access_view_inputs: List<access_view_wire::Input>,
    DECLARATIONS reborrow_restored_call_uses: List<borrow_wire::RestoredCallUse>,
    DECLARATIONS boundary_machines: List<super::super::structural_signature_wire::BoundaryMachine>,
    DECLARATIONS calling_signatures: List<calling_signature_wire::Declaration>,
    DECLARATIONS calling_abi_signatures: List<calling_signature_wire::AbiDeclaration>,
    DECLARATIONS calling_policy_requests: List<calling_signature_wire::PolicyRequest>,
    DECLARATIONS service_schemas: crate::service_schema_wire::Schemas,
    DECLARATIONS program_entry_contracts: List<crate::service_schema_wire::EntryContract>,
    DECLARATIONS provider_selections: List<crate::service_schema_wire::ProviderSelection>,
    DECLARATIONS provider_exports: List<crate::service_schema_wire::ProviderExport>,
    DECLARATIONS opaque_representations: List<opaque_representation_wire::Representation>,
    DECLARATIONS unoptimized_behavior: List<unoptimized_behavior_wire::Behavior>,
    DECLARATIONS external_providers: List<ExternalProvider>,
    DECLARATIONS provider_candidates: List<ProviderCandidate>,
    DECLARATIONS provider_instance_requirements: List<super::super::provider_candidate_wire::InstanceRequirements>,
    DECLARATIONS callables: callable_values_wire::Catalog,
    DECLARATIONS float_meaning_projections: List<float_meaning_wire::Projection>,
    DECLARATIONS float_meaning_equalities: List<float_meaning_wire::Equality>,
    PROOFS proposition_declarations: List<super::super::proof_declaration_wire::Declaration>,
    DECLARATIONS scalar_predicate_definitions: List<super::super::proof_declaration_wire::ScalarPredicate>,
    PROOFS proposition_applications: List<super::super::proof_declaration_wire::Application>,
    PROOFS evidence_terms: List<evidence_wire::Term>,
    PROOFS evidence_contract_lanes: List<evidence_wire::Lane>,
    PROOFS proof_output_calls: List<proof_output_wire::Call>,
    PROOFS proof_recursive_components: List<recursive_component_wire::Component>,
    PROOFS closed_conformance_applications: List<closed_conformance_wire::Application>,
    DECLARATIONS suspension_call_plan_count: U32,
    DECLARATIONS suspension_call_sites: List<suspension_wire::CallSite>,
    DECLARATIONS suspension_call_plans: List<SuspensionPlan>,
    PROOFS scalar_block_invariants: List<scalar_block_invariant_wire::Invariant>,
    PROOFS operation_crash_contracts: List<operation_crash_contract_wire::Contract>,
    DECLARATIONS declaration_contracts: List<super::super::contract_wire::Contract>,
    DECLARATIONS target_layout_applications: List<target_layout_wire::Application>,
    DECLARATIONS native_layouts: native_layout_wire::Catalog,
    DECLARATIONS boundary_application_demands: List<BoundaryDemand>,
    DECLARATIONS callback_applications: List<callback_application_wire::Application>,
    DECLARATIONS installed_interrupt_registrations: List<installed_interrupt_wire::Registration>,
    DECLARATIONS boundary_application_candidates: List<BoundaryCandidate>,
    DECLARATIONS task_activation_demands: List<task_activation_wire::Demand>,
    DECLARATIONS packages: crate::package_wire::Catalog,
    PROOFS assembly_linear_disposals: List<AssemblyLinearDisposalRow>,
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

fn read_identities(
    reader: &mut Reader<'_>,
    account: &mut crate::LoadAccount,
) -> Result<TerminalIdentityTable, CodecError> {
    let entries = package_owners::read(reader, account)?;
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
        let assumption_closure: Vec<_> = List::<U32>::read(reader)?;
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

// A mathematical carrier key must be a closed, self-equal proof-evidence term (zero level arity,
// empty context, `term == expected`); decoding validates that shape immediately so downstream
// consumers can treat the raw bytes as a canonical carrier identity.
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

pub(crate) fn close_types(module: &TerminalModule) -> Result<crate::ClosedTypeCatalog, CodecError> {
    let mut tables = Tables::default();
    Vocabulary::write(
        &mut tables[columns::DECLARATIONS],
        &module.vocabulary_marker,
    )?;
    Module::close(&mut tables, module)?;
    let mut integers = psi_declaration_encoding::EncodedIntegerTypes::default();
    for table in tables {
        integers.merge(table.finish_with_integer_types().1);
    }
    Ok(crate::ClosedTypeCatalog::from_encoded_integers(integers))
}

/// Pre-encoded row bytes for one machine (across `MACHINES`,
/// `BLOCKS`, and `OPERATIONS`) plus its collected closed integer types.
/// Lets callers encode machines out of order in bounded waves and flush them
/// into [`StreamingModuleEncoder`] in ascending `MachineId` order.
pub struct EncodedMachineFragment<'scope> {
    slot: usize,
    shared: CallablePrefix<'scope>,
    machines: Vec<u8>,
    blocks: Vec<u8>,
    operations: Vec<u8>,
    integers: psi_declaration_encoding::EncodedIntegerTypes,
}

impl<'scope> EncodedMachineFragment<'scope> {
    pub fn encode(
        stream: &StreamingModuleEncoder<'scope>,
        slot: usize,
        machine: &terminal_psi::TerminalMachine,
    ) -> Result<Self, CodecError> {
        let mut local = Tables::default();
        crate::machine_wire::write_machine_row(&mut local, machine, stream.shared.at(slot))?;
        Self::finish_tables(local, stream.shared, slot)
    }

    pub fn encode_from_slab(
        stream: &StreamingModuleEncoder<'scope>,
        slot: usize,
        machine: &terminal_psi::TerminalMachine,
        slab: &terminal_psi::machines::body_slab::WaveBodySlab,
        span: terminal_psi::machines::body_slab::MachineBodySpan,
    ) -> Result<Self, CodecError> {
        let mut local = Tables::default();
        crate::machine_wire::write_machine_row_from_slab(
            &mut local,
            machine,
            stream.shared.at(slot),
            (slab, span),
        )?;
        Self::finish_tables(local, stream.shared, slot)
    }

    fn finish_tables(
        local: Tables<Writer>,
        shared: CallablePrefix<'scope>,
        slot: usize,
    ) -> Result<Self, CodecError> {
        let mut integers = psi_declaration_encoding::EncodedIntegerTypes::default();
        let [_, _, _, machines, blocks, operations] = local.map(|writer| {
            let (bytes, types) = writer.finish_with_integer_types();
            integers.merge(types);
            bytes
        });
        Ok(Self {
            slot,
            shared,
            machines,
            blocks,
            operations,
            integers,
        })
    }
}

/// Streams machine, block, and operation columns directly into
/// independent `1 MiB` compressed pages without holding the whole uncompressed
/// module in RAM. Emitted bytes are bit-for-bit identical to whole-module
/// encoding.
pub struct StreamingModuleEncoder<'scope> {
    shared: CallablePrefix<'scope>,
    expected_machines: usize,
    emitted_machines: usize,
    batch_page_limit: usize,
    body_columns: [packed::StreamingPackedColumn; 3], // [machines, blocks, operations]
    scratch_pool: Box<[packed::PageScratch]>,
    integers: psi_declaration_encoding::EncodedIntegerTypes,
}

impl<'scope> StreamingModuleEncoder<'scope> {
    pub fn new(module: &'scope TerminalModule) -> Result<Self, CodecError> {
        Self::with_count(module, module.machines.len())
    }

    fn with_count(
        module: &'scope TerminalModule,
        expected_machines: usize,
    ) -> Result<Self, CodecError> {
        let mut header = Writer::with_capacity(4);
        header.len("machines", expected_machines)?;
        let mut machines = packed::StreamingPackedColumn::new();
        machines.push_bytes(header.as_bytes());
        Ok(Self {
            shared: CallablePrefix::new(&module.scalars.scalar_applications.proof_scope),
            expected_machines,
            emitted_machines: 0,
            batch_page_limit: packed::parallel_page_batch_limit(),
            body_columns: [
                machines,
                packed::StreamingPackedColumn::new(),
                packed::StreamingPackedColumn::new(),
            ],
            scratch_pool: Box::default(),
            integers: psi_declaration_encoding::EncodedIntegerTypes::default(),
        })
    }

    #[inline]
    fn maybe_flush_full_pages(&mut self) {
        let ready_pages = self.body_columns[0].pending_full_pages()
            + self.body_columns[1].pending_full_pages()
            + self.body_columns[2].pending_full_pages();
        if ready_pages >= self.batch_page_limit {
            packed::flush_full_pages_batch(&mut self.body_columns, &mut self.scratch_pool);
        }
    }

    #[inline]
    fn append_encoded_chunk(
        &mut self,
        machines_bytes: &[u8],
        machines_types: psi_declaration_encoding::EncodedIntegerTypes,
        blocks_bytes: &[u8],
        blocks_types: psi_declaration_encoding::EncodedIntegerTypes,
        operations_bytes: &[u8],
        operations_types: psi_declaration_encoding::EncodedIntegerTypes,
    ) {
        self.body_columns[0].push_bytes(machines_bytes);
        self.body_columns[1].push_bytes(blocks_bytes);
        self.body_columns[2].push_bytes(operations_bytes);
        self.integers.merge(machines_types);
        self.integers.merge(blocks_types);
        self.integers.merge(operations_types);
    }

    pub fn push_fragment(
        &mut self,
        fragment: EncodedMachineFragment<'scope>,
    ) -> Result<(), CodecError> {
        if self.emitted_machines >= self.expected_machines
            || fragment.slot != self.emitted_machines
            || !std::ptr::eq(self.shared.0, fragment.shared.0)
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        self.body_columns[0].push_bytes(&fragment.machines);
        self.body_columns[1].push_bytes(&fragment.blocks);
        self.body_columns[2].push_bytes(&fragment.operations);
        self.integers.merge(fragment.integers);
        self.emitted_machines += 1;
        self.maybe_flush_full_pages();
        Ok(())
    }

    fn append_encoded_batch(
        &mut self,
        batch: (
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
        ),
    ) {
        let (
            (machines_bytes, machines_types),
            (blocks_bytes, blocks_types),
            (operations_bytes, operations_types),
        ) = batch;
        self.append_encoded_chunk(
            &machines_bytes,
            machines_types,
            &blocks_bytes,
            blocks_types,
            &operations_bytes,
            operations_types,
        );
    }

    fn encode_machine_batch_with_wave_bodies(
        shared: CallablePrefix<'_>,
        machines: &[terminal_psi::TerminalMachine],
        wave_bodies: &terminal_psi::machines::WaveBodyTable,
        start_slot: usize,
    ) -> Result<
        (
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
            (Vec<u8>, psi_declaration_encoding::EncodedIntegerTypes),
        ),
        CodecError,
    > {
        let mut local = Tables::default();
        for (offset, machine) in machines.iter().enumerate() {
            if let Some(body) = wave_bodies.machine_body(start_slot + offset) {
                crate::machine_wire::write_machine_row_from_slab(
                    &mut local,
                    machine,
                    shared.at(start_slot + offset),
                    body,
                )?;
            } else {
                crate::machine_wire::write_machine_row(
                    &mut local,
                    machine,
                    shared.at(start_slot + offset),
                )?;
            }
        }
        let [_, _, _, machines_part, blocks_part, operations_part] =
            local.map(Writer::finish_with_integer_types);
        Ok((machines_part, blocks_part, operations_part))
    }

    pub fn push_machine(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
    ) -> Result<(), CodecError> {
        self.push_machines_slice(std::slice::from_ref(machine))
    }

    pub fn push_machine_from_slab(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        slab: &terminal_psi::machines::body_slab::WaveBodySlab,
        span: terminal_psi::machines::body_slab::MachineBodySpan,
    ) -> Result<(), CodecError> {
        let fragment = EncodedMachineFragment::encode_from_slab(
            self,
            self.emitted_machines,
            machine,
            slab,
            span,
        )?;
        self.push_fragment(fragment)
    }

    /// Encode a bounded slice of machines in parallel chunks, reading bodies
    /// directly from `wave_bodies` when present without materializing `Vec<Block>`.
    pub fn push_machines_slice_with_wave_bodies(
        &mut self,
        machines: &[terminal_psi::TerminalMachine],
        wave_bodies: &terminal_psi::machines::WaveBodyTable,
        start_slot: usize,
    ) -> Result<(), CodecError> {
        const CHUNK: usize = 16;
        if start_slot != self.emitted_machines
            || machines.len() > self.expected_machines - self.emitted_machines
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        if machines.len() <= CHUNK {
            let batch = Self::encode_machine_batch_with_wave_bodies(
                self.shared,
                machines,
                wave_bodies,
                start_slot,
            )?;
            self.append_encoded_batch(batch);
        } else {
            let work: Vec<(usize, &[terminal_psi::TerminalMachine])> = machines
                .chunks(CHUNK)
                .enumerate()
                .map(|(chunk_index, slice)| (start_slot + chunk_index * CHUNK, slice))
                .collect();
            let chunks =
                terminal_semantics::ordered_work::map_batches(work, |(chunk_start, slice)| {
                    Self::encode_machine_batch_with_wave_bodies(
                        self.shared,
                        slice,
                        wave_bodies,
                        chunk_start,
                    )
                });
            for chunk in chunks {
                self.append_encoded_batch(chunk?);
            }
        }
        self.emitted_machines += machines.len();
        self.maybe_flush_full_pages();
        Ok(())
    }

    /// Encode a bounded slice of machines in parallel chunks and immediately
    /// stream their row bytes into batched parallel `1 MiB` page waves.
    pub fn push_machines_slice(
        &mut self,
        machines: &[terminal_psi::TerminalMachine],
    ) -> Result<(), CodecError> {
        self.push_machines_slice_with_wave_bodies(
            machines,
            &terminal_psi::machines::WaveBodyTable::new(),
            self.emitted_machines,
        )
    }

    /// Consumes a wave of owned machines in parallel chunks, reading packed
    /// bodies directly from `wave_bodies` when present and dropping each chunk
    /// immediately off the critical path.
    fn push_owned_machines_wave_with_wave_bodies(
        &mut self,
        machine_chunks: Vec<(usize, Vec<terminal_psi::TerminalMachine>)>,
        machine_count: usize,
        wave_bodies: &terminal_psi::machines::WaveBodyTable,
    ) -> Result<(), CodecError> {
        if self.emitted_machines + machine_count > self.expected_machines {
            return Err(CodecError::NonCanonicalEncoding);
        }
        let shared = self.shared;
        let encode_and_drop =
            |(chunk_start, chunk): (usize, Vec<terminal_psi::TerminalMachine>)| {
                let batch = Self::encode_machine_batch_with_wave_bodies(
                    shared,
                    &chunk,
                    wave_bodies,
                    chunk_start,
                )?;
                drop(chunk);
                Ok::<_, CodecError>(batch)
            };
        if machine_chunks.len() <= 1 {
            for item in machine_chunks {
                let batch = encode_and_drop(item)?;
                self.append_encoded_batch(batch);
            }
        } else {
            let encoded_chunks =
                terminal_semantics::ordered_work::map_batches(machine_chunks, encode_and_drop);
            for encoded in encoded_chunks {
                self.append_encoded_batch(encoded?);
            }
        }
        self.emitted_machines += machine_count;
        self.maybe_flush_full_pages();
        Ok(())
    }

    /// Finishes the canonical `PSITERM\0` byte stream by encoding
    /// the global `[IDENTITIES, DECLARATIONS, PROOFS]` headers from `module`
    /// (without reading `module.machines`) and flushing all six packed columns
    /// in one parallel wave.
    pub fn finish(
        mut self,
        module: &TerminalModule,
    ) -> Result<(Vec<u8>, crate::ClosedTypeCatalog), CodecError> {
        if self.emitted_machines != self.expected_machines
            || !std::ptr::eq(
                self.shared.0,
                CallablePrefix::new(&module.scalars.scalar_applications.proof_scope).0,
            )
        {
            return Err(CodecError::NonCanonicalEncoding);
        }
        let mut writer = Writer::default();
        writer.bytes(MAGIC);
        writer.u16(WIRE_FORMAT_MARKER);
        Vocabulary::write(&mut writer, &module.vocabulary_marker)?;
        let [
            (identities_bytes, identities_types),
            (declarations_bytes, declarations_types),
            (proofs_bytes, proofs_types),
        ] = Module::write_headers_parallel(module)?;
        let identities_col = packed::StreamingPackedColumn::from_vec(identities_bytes);
        self.integers.merge(identities_types);

        let declarations_col = packed::StreamingPackedColumn::from_vec(declarations_bytes);
        self.integers.merge(declarations_types);

        let proofs_col = packed::StreamingPackedColumn::from_vec(proofs_bytes);
        self.integers.merge(proofs_types);

        let [machines_col, blocks_col, operations_col] = self.body_columns;
        packed::finish_streaming_tables(
            &mut writer,
            [
                identities_col,
                declarations_col,
                proofs_col,
                machines_col,
                blocks_col,
                operations_col,
            ],
            &mut self.scratch_pool,
        );
        writer.append_encoded(&[], self.integers);
        let (bytes, integers) = writer.finish_with_integer_types();
        Ok((
            bytes,
            crate::ClosedTypeCatalog::from_encoded_integers(integers),
        ))
    }
}

pub(crate) fn encode_raw_closed(
    module: &TerminalModule,
) -> Result<(Vec<u8>, crate::ClosedTypeCatalog), CodecError> {
    const STREAM_WAVE_MACHINES: usize = 512;
    let mut encoder = StreamingModuleEncoder::new(module)?;
    if module.wave_bodies.is_empty() {
        for wave in module.machines.chunks(STREAM_WAVE_MACHINES) {
            encoder.push_machines_slice(wave)?;
        }
    } else {
        for (wave_index, wave) in module.machines.chunks(STREAM_WAVE_MACHINES).enumerate() {
            encoder.push_machines_slice_with_wave_bodies(
                wave,
                &module.wave_bodies,
                wave_index * STREAM_WAVE_MACHINES,
            )?;
        }
    }
    let result = encoder.finish(module)?;
    Ok(result)
}

/// Consumes `module.machines` wave-by-wave into `StreamingModuleEncoder`,
/// serializing and freeing each wave's unpacked machine bodies in parallel so
/// publication never retains whole-module bodies.
pub(crate) fn encode_raw_closed_consuming(
    mut module: TerminalModule,
) -> Result<
    (
        Vec<u8>,
        crate::ClosedTypeCatalog,
        terminal_psi::TerminalPsiIdentity,
    ),
    CodecError,
> {
    const STREAM_WAVE_MACHINES: usize = 256;
    const CHUNK_MACHINES: usize = 32;
    let machines = std::mem::take(&mut module.machines);
    let wave_bodies = std::mem::take(&mut module.wave_bodies);
    let total_machines = machines.len();
    let mut encoder = StreamingModuleEncoder::with_count(&module, total_machines)?;
    let mut drain = machines.into_iter();
    {
        let mut next_slot = 0usize;
        loop {
            let mut wave_chunks: Vec<(usize, Vec<terminal_psi::TerminalMachine>)> =
                Vec::with_capacity(STREAM_WAVE_MACHINES / CHUNK_MACHINES);
            let mut wave_count = 0usize;
            while wave_count < STREAM_WAVE_MACHINES {
                let chunk: Vec<terminal_psi::TerminalMachine> =
                    drain.by_ref().take(CHUNK_MACHINES).collect();
                if chunk.is_empty() {
                    break;
                }
                let chunk_start = next_slot;
                next_slot += chunk.len();
                wave_count += chunk.len();
                wave_chunks.push((chunk_start, chunk));
            }
            if wave_count == 0 {
                break;
            }
            encoder.push_owned_machines_wave_with_wave_bodies(
                wave_chunks,
                wave_count,
                &wave_bodies,
            )?;
        }
    }
    drop(drain);
    drop(wave_bodies);
    let (bytes, mut types) = encoder.finish(&module)?;
    types.record_callables(&module);
    let identity = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: module.vocabulary_marker,
        program_fingerprint: crate::semantic_module::encoded_fingerprint(&module, &bytes),
    };
    Ok((bytes, types, identity))
}

fn table_reader(bytes: &[u8]) -> Result<Reader<'_>, CodecError> {
    let mut reader = Reader::new(bytes);
    if reader.take(MAGIC.len())? != MAGIC {
        return Err(CodecError::InvalidMagic);
    }
    let format_marker = reader.u16()?;
    if format_marker != WIRE_FORMAT_MARKER {
        return Err(CodecError::UnsupportedFormatMarker(format_marker));
    }
    Vocabulary::read(&mut reader)?;
    Ok(reader)
}

/// Replace the declarations of an already sealed image. The caller owns the
/// invariant that only folded constants changed. Each table restarts packing,
/// so even a change in page count leaves the following tables byte-identical.
pub fn rebind_folded_declarations(
    bytes: &[u8],
    module: &TerminalModule,
) -> Result<Vec<u8>, CodecError> {
    let mut reader = table_reader(bytes)?;
    let mut account = crate::LoadAccount::open(
        crate::PsiLoadLimits {
            max_input_bytes: None,
            work_units: u64::MAX,
        },
        bytes.len(),
    )?;
    packed::EncodedPsiTable::frame(&mut reader, &mut account)?;
    let start = bytes.len() - reader.remaining();
    packed::EncodedPsiTable::frame(&mut reader, &mut account)?;
    let end = bytes.len() - reader.remaining();

    let (declarations, _) = Module::write_column(module, columns::DECLARATIONS)?;
    let mut writer = Writer::default();
    packed::write(&mut writer, &declarations)?;
    let packed = writer.finish();
    let mut rebound = Vec::with_capacity(start + packed.len() + reader.remaining());
    rebound.extend_from_slice(&bytes[..start]);
    rebound.extend_from_slice(&packed);
    rebound.extend_from_slice(&bytes[end..]);
    Ok(rebound)
}

/// The six independent wire ranges following the semantic header.
/// Opening the directory checks extents without decompressing any page.
/// Read one table without allocating space for any other table's rows.
pub struct EncodedPsiTables<'input> {
    pub identities: packed::EncodedPsiTable<'input>,
    pub declarations: packed::EncodedPsiTable<'input>,
    pub proofs: packed::EncodedPsiTable<'input>,
    pub machines: packed::EncodedPsiTable<'input>,
    pub blocks: packed::EncodedPsiTable<'input>,
    pub operations: packed::EncodedPsiTable<'input>,
}

impl<'input> EncodedPsiTables<'input> {
    pub fn parse(
        bytes: &'input [u8],
        account: &mut crate::LoadAccount,
    ) -> Result<Self, CodecError> {
        account.charge_bytes("parse semantic module", bytes.len())?;
        let mut reader = table_reader(bytes)?;
        let mut next = || packed::EncodedPsiTable::frame(&mut reader, account);
        let ranges = Self {
            identities: next()?,
            declarations: next()?,
            proofs: next()?,
            machines: next()?,
            blocks: next()?,
            operations: next()?,
        };
        if reader.remaining() != 0 {
            return Err(CodecError::TrailingBytes(reader.remaining()));
        }
        Ok(ranges)
    }
    /// Decodes a semantic module directly into `Psi.wave_bodies`
    /// without allocating or materializing per-machine `Vec<Block>`.
    pub fn decode_module_to_wave_bodies(
        bytes: &'input [u8],
        account: &mut crate::LoadAccount,
    ) -> Result<(TerminalModule, crate::ClosedTypeCatalog), CodecError> {
        let ranges = Self::parse(bytes, account)?;
        let storage: Tables<_> = [
            ranges.identities.expand()?,
            ranges.declarations.expand()?,
            ranges.proofs.expand()?,
            ranges.machines.expand()?,
            ranges.blocks.expand()?,
            ranges.operations.expand()?,
        ];
        let mut tables = storage.each_ref().map(|table| Reader::new(table));
        let mut module =
            Module::read_into_wave_bodies(&mut tables, VocabularyMarker::CURRENT, account)?;
        let mut integers = psi_declaration_encoding::EncodedIntegerTypes::default();
        for table in tables {
            if table.remaining() != 0 {
                return Err(CodecError::TrailingBytes(table.remaining()));
            }
            integers.merge(table.finish_integer_types());
        }
        drop(storage);
        module.pack_machine_columns();
        Ok((
            module,
            crate::ClosedTypeCatalog::from_encoded_integers(integers),
        ))
    }
}

pub(crate) fn decode_module_body(
    bytes: &[u8],
    account: &mut crate::LoadAccount,
) -> Result<(TerminalModule, crate::ClosedTypeCatalog), CodecError> {
    let ranges = EncodedPsiTables::parse(bytes, account)?;
    let storage: Tables<_> = [
        ranges.identities.expand()?,
        ranges.declarations.expand()?,
        ranges.proofs.expand()?,
        ranges.machines.expand()?,
        ranges.blocks.expand()?,
        ranges.operations.expand()?,
    ];
    let mut tables = storage.each_ref().map(|table| Reader::new(table));
    let mut module = Module::read(&mut tables, VocabularyMarker::CURRENT, account)?;
    let mut integers = psi_declaration_encoding::EncodedIntegerTypes::default();
    for table in tables {
        if table.remaining() != 0 {
            return Err(CodecError::TrailingBytes(table.remaining()));
        }
        integers.merge(table.finish_integer_types());
    }
    // No table reader survives this point. Release the expanded pages
    // before the owning representation freezes its machine columns.
    drop(storage);
    module.pack_machine_columns();
    Ok((
        module,
        crate::ClosedTypeCatalog::from_encoded_integers(integers),
    ))
}

/// Encode the shared proof inputs with local machine names represented by
/// their dense slots. Only the proof ledger uses this projection.
pub fn encode_module_declarations_for_digest(
    module: &TerminalModule,
    output_bytes: &mut Vec<u8>,
) -> Result<(), CodecError> {
    output_bytes.clear();
    let mut writer = Writer::checking_identity_with_bytes(std::mem::take(output_bytes));
    let result = Module::write_declarations(&mut writer, module);
    *output_bytes = writer.finish();
    result
}

#[cfg(test)]
mod wave_body_parity_tests {
    use super::*;
    use crate::semantic_module::entry_tests::{
        identity_table, plain_value, u32_type, unit_machine,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerValue, MachineId, OperationId, ValueId};
    use terminal_psi::{Block, Operation, OperationKind, OperationResult, Terminator};

    fn sample_multi_block_module() -> TerminalModule {
        let entry_id = MachineId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(entry_id);
        module.identities = identity_table(4);
        let mut machine = unit_machine(entry_id);
        let scalar = u32_type();
        let block1 = BlockId::new(1).unwrap();
        let block2 = BlockId::new(2).unwrap();
        let op1 = OperationId::new(1).unwrap();
        let val1 = ValueId::new(1).unwrap();
        let val2 = ValueId::new(2).unwrap();
        let edge1 = EdgeId::new(1).unwrap();
        let edge2 = EdgeId::new(2).unwrap();
        machine.entry = block1;
        machine.blocks = vec![
            Block {
                id: block1,
                parameters: Vec::new().into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Vec::new().into(),
                operations: vec![Operation {
                    id: op1,
                    static_reach_binding: None,
                    result: OperationResult::Scalar(plain_value(val1.get(), scalar)),
                    required_contract: None,
                    suspension_crossing: None,
                    kind: OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(7),
                    },
                }]
                .into(),
                terminator: Terminator::Jump {
                    edge: edge1,
                    target: block2,
                    arguments: vec![val1].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            },
            Block {
                id: block2,
                parameters: vec![plain_value(val2.get(), scalar)].into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Vec::new().into(),
                operations: Vec::new().into(),
                terminator: Terminator::ReturnUnit {
                    edge: edge2,
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            },
        ]
        .into();
        module.machines.push(machine);
        module
    }

    #[test]
    fn wave_body_encode_decode_and_checks_match_block_path_bit_for_bit() {
        let original = sample_multi_block_module();
        let (expected_bytes, expected_types) = encode_raw_closed(&original).unwrap();
        let expected_positions = crate::loading::module_positions(&original);
        let expected_identity = crate::terminal_psi_identity(&original).unwrap();
        let expected_profile = crate::derive_observation_profile(&original).unwrap();

        let mut packed = original.clone();
        packed.pack_wave_bodies_and_clear_blocks();
        assert!(!packed.wave_bodies.is_empty());
        assert!(
            packed
                .machines
                .iter()
                .all(|machine| machine.blocks.is_empty())
        );

        // Bit-identical wire bytes across encode_raw_closed, close_types, and consuming encode.
        let (slab_bytes, slab_types) = encode_raw_closed(&packed).unwrap();
        assert_eq!(slab_bytes, expected_bytes);
        assert_eq!(slab_types, expected_types);
        assert_eq!(close_types(&packed).unwrap(), expected_types);

        let (consuming_bytes, consuming_types, consuming_identity) =
            encode_raw_closed_consuming(packed.clone()).unwrap();
        assert_eq!(consuming_bytes, expected_bytes);
        assert_eq!(consuming_types, expected_types);
        assert_eq!(consuming_identity, expected_identity);

        // Direct decode into wave_bodies leaves machine.blocks empty and round-trips bit-identically.
        let mut account =
            crate::LoadAccount::open(Default::default(), expected_bytes.len()).unwrap();
        let (decoded, decoded_types) =
            EncodedPsiTables::decode_module_to_wave_bodies(&expected_bytes, &mut account).unwrap();
        assert_eq!(decoded_types, expected_types);
        assert!(!decoded.wave_bodies.is_empty());
        assert!(
            decoded
                .machines
                .iter()
                .all(|machine| machine.blocks.is_empty())
        );
        let (slab, span) = decoded.machine_body(0).unwrap();
        assert_eq!(
            slab.materialize_blocks(span),
            original.machines[0].blocks.as_slice()
        );
        assert_eq!(encode_raw_closed(&decoded).unwrap().0, expected_bytes);

        // Downstream wire passes over cleared-blocks slab module match block path.
        assert_eq!(
            crate::loading::module_positions(&decoded),
            expected_positions
        );
        crate::semantic_module::canonical_order::validate_canonical_order(&decoded).unwrap();
        assert_eq!(
            crate::derive_observation_profile(&decoded).unwrap(),
            expected_profile
        );
        crate::theorem_citations::validate_received_theorems(&decoded).unwrap();
        crate::EvidenceSealValidator::validate_all_seals(&decoded, &[], false).unwrap();
        let mut budget = mathematical_kernel::Budget::new(10_000);
        crate::verify_module_mathematical_actuals(
            &decoded,
            &original,
            |_| Ok(Vec::new()),
            &mut budget,
        )
        .unwrap();

        // Debug map subject validation covers Block, Operation, Edge, and Value on slab modules.
        let file_id = crate::DebugFileId::new(1).unwrap();
        let span = crate::DebugSourceSpan {
            file: file_id,
            start: 0,
            end: 4,
        };
        let mut sites = vec![
            crate::DebugSite {
                subject: crate::DebugSubject::Block(BlockId::new(1).unwrap()),
                span,
            },
            crate::DebugSite {
                subject: crate::DebugSubject::Operation(OperationId::new(1).unwrap()),
                span,
            },
            crate::DebugSite {
                subject: crate::DebugSubject::Edge(EdgeId::new(1).unwrap()),
                span,
            },
            crate::DebugSite {
                subject: crate::DebugSubject::Value(ValueId::new(2).unwrap()),
                span,
            },
        ];
        sites.sort_unstable_by_key(|site| site.subject);
        let debug_map = crate::TerminalDebugMap {
            semantic: expected_identity,
            files: vec![crate::DebugSourceFile {
                id: file_id,
                origin: crate::DebugSourceOrigin::User,
                byte_len: 16,
                digest: crate::source_digest(b"machine main() {}"),
                path: "test.omg".into(),
            }],
            sites,
        };
        crate::validate_debug_map(&decoded, &debug_map).unwrap();
    }
}
