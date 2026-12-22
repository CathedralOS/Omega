// Stage 05 additive side-table translation cliff: lowers frozen `SyntaxTrees`
// alongside Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables (`DenseSyntaxIndex`, `ResolvedSideTable`,
// `TypedSideTable`, `PreparedSideTable`) directly into canonical Terminal Psi
// (`Elaboration`) without cloning AST trees or allocating `TypedTrees`.
//
// `lower_from_side_tables_internal` drives the cliff in order:
// 1. Validate that Stages 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 recorded no refusals (fail closed).
// 2. Plan declarations, signatures, trait-bound contracts, and theorem parameters
//    (`declarations`, `contracts`).
// 3. Lower machine bodies (`bodies`), plus a synthetic caller body when checking a
//    standalone `Item::Const` initializer.
// 4. Emit canonical Terminal Psi via `elaboration::lower_side_table_program`, then run
//    post-emission publication passes: activation metadata, disambiguated boundary
//    specializations, layout observations, opaque representation cloning (allocating
//    fresh field/case IDs), finite callable family storage, target layout realizations,
//    fixed-point termination / service-reach / synchronous-invocation propagation,
//    service declarations, numeric and hosted primitives, prepared provider contracts
//    and calling policies, and closed-reach callback applications.
// 5. Drop all frontend side-tables when `Elaboration` is returned.

// Scope boundary: this module never re-resolves names, re-typechecks source, or
// proves obligations. It translates Stage 04's closed specializations and folded
// constants into canonical Terminal Psi and leaves all semantic verification to
// Stage 06 (`06_lowered-program-to-checked-program`).

// Provenance: mirrors `source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower/lower_syntax.omg`
// and `wiki/drafts/designs/compiler_pipeline_architecture.md`. Unit tests live in the
// sibling `tests` submodule.

pub(crate) mod access;
mod activation;
mod authored_assembly;
mod bodies;
mod build_ops;
mod context;
mod contracts;
pub mod declaration_identities;
mod declarations;
mod native_services;
mod wasm_providers;
pub use native_services::complete_receiver;
pub use native_services::{
    BoundaryRequirement, BoundaryServiceFact, ClosedNativeSpecialization, DeclaredBoundaryMethod,
    LoweredRequirement, NativeServiceInput, SideTableCallingPolicySpec, attach_native_services,
    calling_policy_spec_for_trait, native_calling_policy,
};
#[path = "indexed/indexed.rs"]
mod indexed;
mod structural_laws;
mod target;
mod views;
pub use target::{SideTableOpaqueRepresentationInput, SideTableTarget};
use terminal_check_tables::mathematics::MathematicalSignature;

fn publish_boundary_declaration_contracts(
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    let diagnostic = MachineId::new(1).expect("entry machine id");
    let mut next_contract_id = module
        .execution
        .declaration_contracts
        .iter()
        .map(|contract| contract.id.get())
        .chain(
            module
                .machines
                .iter()
                .map(|machine| machine.contract.id.get()),
        )
        .max()
        .unwrap_or(0);
    let mut published_contracts = Vec::new();
    let mut published_envelopes = Vec::new();
    for boundary in &module.interfaces.boundary_machines {
        if boundary.content_guarantees.is_empty() {
            continue;
        }
        let Some(boundary_decl) = boundary.declaration.as_ref() else {
            continue;
        };
        if boundary_decl.source.contract == [0; 32] {
            continue;
        }
        next_contract_id += 1;
        let contract_id =
            semantic_vocabulary::ContractId::new(next_contract_id).expect("nonzero contract id");
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: structural.qualifications.clone(),
                        projected_qualifications: structural.projected_qualifications.clone(),
                        reference_sources: Vec::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let mut contract = terminal_psi::MachineContract {
            id: contract_id,
            declaration: Some(boundary_decl.source.clone()),
            selected_application: None,
            parameters: scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary_decl.source.published_may_suspend,
            published_may_block: boundary_decl.source.published_may_block,
            closed_reach_application: None,
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        terminal_semantics::plain_affine::publish_contract_claims(
            &mut contract,
            &module.types.structural_types,
        )
        .map_err(|error| {
            let refusal = crate::lower::machine_order::WalkRefusal::new(&error);
            refuse(
                diagnostic,
                Construct::Machine,
                Unserved::Contract(refusal.detail),
            )
        })?;
        terminal_semantics::content_transformations::entry_claims::publish_declared_entry_contents(
            &module.types.structural_types,
            &module.types.structural_domains,
            &module.identities,
            &mut contract,
        )
        .map_err(|error| refuse(diagnostic, Construct::Machine, Unserved::Contract(error)))?;
        let invocations = module
            .execution
            .callables
            .boundary_envelope(boundary.id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = terminal_psi::TerminalDeclarationEnvelope {
            contract: contract_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach: boundary.published_service_ceiling.clone(),
                invocations,
                suspends: boundary_decl.source.published_may_suspend,
                blocks: boundary_decl.source.published_may_block,
                termination: if boundary.unconditional_termination {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                },
            },
        };
        published_contracts.push(contract);
        published_envelopes.push(envelope);
    }
    module
        .execution
        .declaration_contracts
        .extend(published_contracts);
    module
        .execution
        .callables
        .declaration_envelopes
        .extend(published_envelopes);
    Ok(())
}

#[cfg(test)]
mod tests;

use prepared_source::side_table::{PreparedSideTable, SpecId};
use semantic_vocabulary::{IntegerType, MachineId};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypedSideTable;

use crate::{Unserved, refuse};

use self::bodies::lower_machine_bodies;
pub use self::bodies::{SideTableCallSite, SideTableScratchStats};
use self::context::SideTableContext;
use self::declarations::lower_declarations_and_signatures;

/// Borrowed read-only inputs for Stage 05 additive side-table lowering.
///
/// All frontend tables are dropped at the translation cliff once [`lower_from_side_tables`]
/// returns canonical Terminal Psi (`Elaboration`).
pub struct SideTableLoweringInput<'a> {
    pub syntax: &'a SyntaxTrees, // Frozen Stage 01 syntax trees; never mutated or cloned.
    pub dense_index: &'a DenseSyntaxIndex, // Dense handle-to-slot lookup shared by Stages 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“05.
    pub resolved: &'a ResolvedSideTable, // Stage 02 name, symbol, and call-route resolutions; must be refusal-free.
    pub typed: &'a TypedSideTable, // Stage 03 type pool and expression types; must be refusal-free.
    pub prepared: &'a PreparedSideTable, // Stage 04 folded constants, specializations, and fixed layouts; must be refusal-free.
    /// Optional entry specialization override; defaults to the first lowered machine (`MachineId(1)`).
    pub entry_specialization: Option<SpecId>,
}

/// The published type spelling and its Stage 03 identity.
pub type PhysicalEntryType = (String, typed_trees::side_table::TypeId);

/// Target entry-contract metadata attached to a side-table [`Elaboration`] so
/// `TerminalModule::program_entry_contract`, `TerminalModule::service_schema`,
/// and `CallingPolicyRequest` resolve the bound entry schema and target calling
/// policy without reopening `TypedTrees`.
pub struct SideTableEntryContractInput<'a> {
    pub calling_origin: Option<terminal_check_tables::program::CallingOrigin>,
    pub target_name: &'a str, // Deduplicated target profile name (e.g. `linux_x86_64`).
    pub entry_machine: Option<MachineId>, // Bound entry machine for this target, defaulting to module.entry.
    pub boundary_schema: &'a str, // Non-empty schema trait identity; empty string is rejected.
    pub entry_schema: semantic_vocabulary::ProgramEntrySchema,
    pub semantic_arrival_requirement: &'a str, // Qualified requirement name for the semantic program entry.
    pub physical_arrival_requirement: Option<&'a str>, // Optional distinct physical entry requirement when hosted ABI differs.
    pub physical_parameters: &'a [PhysicalEntryType], // Surface type names for `physical_arrival_requirement` parameters.
    pub physical_result: Option<&'a PhysicalEntryType>, // Surface type name for `physical_arrival_requirement` result, or `None` for Unit.
    pub physical_source_digest: [u8; 32], // Must be non-zero; anchors the physical entry declaration.
    pub policy_machine: Option<MachineId>, // Lowered calling-policy machine, when this target binds a custom policy.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Package or toolchain custody for proof-scope attribution.
}

impl SideTableEntryContractInput<'_> {
    /// Keep the authenticated declaration distinct from its source-facing application.
    pub fn schema_identity(&self) -> String {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        match self.custody {
            DeclarationCustody::ToolchainContract => {
                format!("toolchain-contract::{}", self.boundary_schema)
            }
            DeclarationCustody::Package(owner) => {
                application_identity::type_identity::package_declaration_identity(
                    owner,
                    self.boundary_schema,
                )
            }
            DeclarationCustody::Toolchain
            | DeclarationCustody::UnownedUser
            | DeclarationCustody::Missing => self.boundary_schema.to_owned(),
        }
    }
}

fn ensure_side_table_structural_scalar(
    structural_types: &mut Vec<terminal_psi::StructuralTypeDeclaration>,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    scalar: semantic_vocabulary::ScalarType,
    name: &str,
) -> semantic_vocabulary::StructuralTypeId {
    if let Some(existing) = structural_types
        .iter()
        .find(|row| row.shape == terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar))
    {
        return existing.id;
    }
    let next_id = semantic_vocabulary::StructuralTypeId::new((structural_types.len() as u64) + 1)
        .expect("nonzero structural type id");
    let identity = identities.intern(name);
    structural_types.push(terminal_psi::StructuralTypeDeclaration {
        declaration_identity: terminal_psi::TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id: next_id,
        identity,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar),
        scalar_restriction: None,
        requires: Vec::new(),
    });
    next_id
}

/// Nominal declarations for Core records and layout-backed storage.
pub(crate) struct RecordDeclarationIdentity {
    pub record_id: semantic_vocabulary::StructuralTypeId, // Lowered structural type ID in `TerminalModule`.
    pub declaration: String,
    pub field_names: Vec<String>, // Authored record field names in declaration order.
    pub case_names: Vec<String>,  // Authored sum-case names in declaration order.
    pub case_field_names: context::CaseFieldNames, // Per-case payload field names aligned with `case_names`.
}

fn collect_record_declaration_identities(
    context: &context::SideTableContext<'_>,
) -> Vec<RecordDeclarationIdentity> {
    let Some(sources) = context.sources else {
        return Vec::new();
    };
    let mut rows = Vec::new();
    for (record_id, _) in context.records.iter() {
        let layout = context
            .layout_storage_records
            .iter()
            .find(|layout| layout.record_id == record_id);
        let schema_id = layout.map_or(record_id, |layout| layout.schema_record_id);
        let Some(metadata) = context.record_metadata_for(schema_id) else {
            continue;
        };
        let Some(owner) = metadata.owner else {
            continue;
        };
        let Some(item_handle) = context.item_for_symbol(owner.raw()) else {
            continue;
        };
        let syntax_trees::item::Item::Data(data) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let source_id = data.name.source_span().source_id;
        let name = data.name.as_str(context.syntax);
        if !sources.source_is_selected(source_id) {
            continue;
        }
        let (declaration, field_names) = if layout.is_some() {
            let Ok((file, path)) =
                declaration_identities::source_path(sources, data.name.source_span(), name)
            else {
                continue;
            };
            let Ok(owner) = declaration_identities::declaration_identity(file, &path) else {
                continue;
            };
            let Ok(fields) = metadata
                .field_names
                .iter()
                .map(|field| {
                    declaration_identities::declaration_identity(file, &format!("{path}::{field}"))
                })
                .collect::<Result<Vec<_>, _>>()
            else {
                continue;
            };
            (owner, fields)
        } else if sources.bundled_core_file(source_id).is_some() {
            (
                format!("toolchain::{name}"),
                metadata
                    .field_names
                    .iter()
                    .map(|field| format!("toolchain::{name}::{field}"))
                    .collect(),
            )
        } else {
            continue;
        };
        rows.push(RecordDeclarationIdentity {
            record_id,
            declaration,
            field_names,
            case_names: metadata.case_names.clone(),
            case_field_names: metadata.case_field_names.clone(),
        });
    }
    rows
}

fn ensure_side_table_extent_structural_type(
    types: &mut Vec<terminal_psi::StructuralTypeDeclaration>,
    layouts: &mut terminal_psi::NativeLayoutCatalog,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    address_type: IntegerType,
) -> semantic_vocabulary::StructuralTypeId {
    use semantic_vocabulary::{IntegerSign, ScalarType, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    // ProgramStorageEntry consumes two core.memory.Extent values. Only the base
    // follows the target address model. The byte length is always a u64.
    let identity = identities.intern("Extent");
    let fields = [
        (identities.intern("base"), address_type),
        (
            identities.intern("length"),
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
        ),
    ];
    if let Some(existing) = types.iter().find(|row| {
        row.identity == identity && row.multiplicity == StructuralMultiplicity::Linear &&
        matches!(&row.shape, StructuralTypeShape::Record {fields: actual, ..}
            if actual.len() == fields.len() && actual.iter().zip(fields).all(|(field, (name, ty))|
                field.identity == name && field.field_type == StructuralFieldType::Scalar(ScalarType::Integer(ty))))
    }) {
        return existing.id;
    }

    let id = StructuralTypeId::new(types.len() as u64 + 1).expect("nonzero structural type id");
    // Activation paths resolve fields by module-wide id. The entry arrives
    // after source records have already consumed their field ids.
    let last_field = types
        .iter()
        .flat_map(|record| record.shape.fields())
        .map(|field| field.id.get())
        .max()
        .unwrap_or(0);
    let fields = fields
        .into_iter()
        .enumerate()
        .map(|(index, (identity, ty))| StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: StructuralFieldId::new(last_field + index as u64 + 1).expect("nonzero field"),
            identity,
            relevance: language_core::BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(ty)),
            storage: None,
        })
        .collect();
    types.push(terminal_psi::StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id,
        identity,
        owns_linear_claim: true,
        multiplicity: StructuralMultiplicity::Linear,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: crate::lower::places::natural_record(layouts, id, fields),
        scalar_restriction: None,
        requires: Vec::new(),
    });
    id
}

/// Publish the checked callable associations needed by native roots, including
/// exported machines in a library that has no program entry contract.
pub fn populate_side_table_proof_scope(
    elaboration: &mut Elaboration,
    policy_custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    origins: Option<(
        &SideTableLoweredRoots,
        &source_symbol_table::source_inputs::SourceMap,
    )>,
) {
    use proof_applications::{ProofApplicationCall, ProofApplicationMachine, ProofCallMachine};
    use semantic_vocabulary::compiler_evaluation::{
        CompilerEvaluationDeclaration, CompilerEvaluationEffects,
    };
    use terminal_psi::{
        ProofApplicationScope, ProofCallableAssociation, ProofCallableHeader, ProofDeclarationId,
        ProofScopeDeclaration, TargetMachineCallable, TerminalAffineCleanupAction, Terminator,
    };

    if elaboration.module.scalars.scalar_applications.proof_scope
        != ProofApplicationScope::default()
    {
        return;
    }

    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    use source_admission::SourceOrigin;
    let source_custody = |source| {
        let Some((_, sources)) = origins else {
            return policy_custody;
        };
        let Some(file) = sources.get(source) else {
            return DeclarationCustody::Missing;
        };
        match file.origin {
            SourceOrigin::ToolchainContract => DeclarationCustody::ToolchainContract,
            SourceOrigin::Toolchain | SourceOrigin::ToolchainLibrary => {
                DeclarationCustody::Toolchain
            }
            SourceOrigin::User => file
                .package_identity
                .map_or(policy_custody, DeclarationCustody::Package),
        }
    };
    let mut scope = ProofApplicationScope::default();
    let mut declarations: Vec<(MachineId, ProofDeclarationId)> =
        Vec::with_capacity(elaboration.module.machines.len());

    // Emit each header with its declaration so the wire order follows
    // declaration IDs. Only call edges need both declaration tables.
    for machine in &elaboration.module.machines {
        let Some(saved) = machine.declaration.as_ref() else {
            continue;
        };
        let Some(id) = u32::try_from(scope.declarations.len())
            .ok()
            .and_then(|pos| pos.checked_add(1))
            .map(ProofDeclarationId)
        else {
            return;
        };
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(saved.clone()));
        let local_terminates = terminal_semantics::control_graph::control_cycle_members(machine)
            .map(|cycles| cycles.is_empty())
            .unwrap_or(false);
        let name = elaboration
            .module
            .identities
            .text(saved.callable)
            .unwrap_or("side_table_machine")
            .to_owned();
        let custody = origins
            .and_then(|(roots, _)| *roots.machine_sources.get(machine.id)?)
            .map_or(policy_custody, source_custody);
        let evaluation = Ok(CompilerEvaluationDeclaration {
            name,
            custody,
            effects: CompilerEvaluationEffects {
                services: Vec::new(),
                may_suspend: saved.published_may_suspend,
                may_block: saved.published_may_block,
            },
            local_terminates,
            entry_requires: !machine.contract.requires.is_empty()
                || !machine.contract.source_checked_requires.is_empty(),
            linear_carrier: None,
            invocation_refusal: None,
            selections: Ok(Vec::new()),
        });
        scope.callable_headers.insert(ProofCallableHeader {
            declaration: id,
            callable: Ok(saved.callable),
            package: custody.package_identity(),
            product_eligible: true,
            supplies_checked_body: false,
            type_parameter_count: 0,
            compiler_evaluation: evaluation,
            synchronous_invocations: Ok(Vec::new()),
        });
        declarations.push((machine.id, id));
    }

    let mut boundary_declarations: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        ProofDeclarationId,
    )> = Vec::with_capacity(elaboration.module.interfaces.boundary_machines.len());
    for boundary in &elaboration.module.interfaces.boundary_machines {
        let Some(saved) = boundary.declaration.as_ref() else {
            continue;
        };
        let Some(id) = u32::try_from(scope.declarations.len())
            .ok()
            .and_then(|pos| pos.checked_add(1))
            .map(ProofDeclarationId)
        else {
            return;
        };
        scope
            .declarations
            .insert(ProofScopeDeclaration::Callable(saved.source.clone()));
        let base_name = elaboration
            .module
            .identities
            .text(saved.source.callable)
            .unwrap_or("side_table_boundary");
        let name = origins
            .and_then(|(roots, sources)| {
                let source = roots.boundary_source(boundary.id)?;
                let file = sources.get(source)?;
                let file_name = file.path.file_name()?.to_str()?;
                Some(format!("{file_name}::{base_name}"))
            })
            .unwrap_or_else(|| base_name.to_owned());
        let boundary_custody = origins
            .and_then(|(roots, _)| roots.boundary_source(boundary.id))
            .map_or(policy_custody, source_custody);
        let evaluation = Ok(CompilerEvaluationDeclaration {
            name,
            custody: boundary_custody,
            effects: CompilerEvaluationEffects {
                services: Vec::new(),
                may_suspend: saved.source.published_may_suspend,
                may_block: saved.source.published_may_block,
            },
            local_terminates: boundary.unconditional_termination,
            entry_requires: !boundary.scalar_requires.is_empty(),
            linear_carrier: None,
            invocation_refusal: None,
            selections: Ok(Vec::new()),
        });
        scope.callable_headers.insert(ProofCallableHeader {
            declaration: id,
            callable: Ok(saved.source.callable),
            package: boundary_custody.package_identity(),
            product_eligible: true,
            supplies_checked_body: false,
            type_parameter_count: 0,
            compiler_evaluation: evaluation,
            synchronous_invocations: Ok(Vec::new()),
        });
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Boundary(boundary.id),
        });
        boundary_declarations.push((boundary.id, id));
    }
    boundary_declarations.sort_unstable_by_key(|(id, _)| *id);

    let declaration_for = |machine_id: MachineId| -> Option<ProofDeclarationId> {
        declarations
            .binary_search_by_key(&machine_id, |(id, _)| *id)
            .ok()
            .map(|pos| declarations[pos].1)
    };
    let boundary_declaration_for =
        |boundary_id: semantic_vocabulary::BoundaryMachineId| -> Option<ProofDeclarationId> {
            boundary_declarations
                .binary_search_by_key(&boundary_id, |(id, _)| *id)
                .ok()
                .map(|pos| boundary_declarations[pos].1)
        };

    for &(machine_id, id) in &declarations {
        let Some(machine) = elaboration.module.machine(machine_id) else {
            continue;
        };
        let mut calls = Vec::new();
        let mut cleanup = Vec::new();
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee()
                    && let Some(callee_decl) = declaration_for(callee)
                {
                    calls.push(ProofApplicationCall {
                        callee: callee_decl,
                        ..ProofApplicationCall::default()
                    });
                } else if let Some(terminal_psi::ExternalReach::Boundary(boundary_id)) =
                    operation.kind.external_reach()
                    && let Some(callee_decl) = boundary_declaration_for(boundary_id)
                {
                    calls.push(ProofApplicationCall {
                        callee: callee_decl,
                        ..ProofApplicationCall::default()
                    });
                }
            }
            if let Terminator::InvokeNoNormal { callee, .. } = &block.terminator
                && let Some(callee_decl) = declaration_for(*callee)
            {
                calls.push(ProofApplicationCall {
                    callee: callee_decl,
                    ..ProofApplicationCall::default()
                });
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let TerminalAffineCleanupAction::InvokeOwned(action) = action
                        && let Some(target_decl) = declaration_for(action.cleanup_machine)
                    {
                        cleanup.push(target_decl);
                    }
                }
            }
        }
        scope.callables.insert(ProofCallableAssociation::Callable {
            declaration: id,
            callable: TargetMachineCallable::Machine(machine_id),
        });
        scope.plan.machines.insert(ProofApplicationMachine {
            machine: id,
            product_selected: true,
            ..ProofApplicationMachine::default()
        });
        let calls = scope.calls.calls.insert_many(calls);
        let cleanup = scope.calls.cleanup.insert_many(cleanup);
        scope.calls.insert_machine(ProofCallMachine {
            machine: id,
            calls,
            cleanup,
        });
    }
    scope.calls.index_machines();
    scope.plan.declarations = scope
        .plan
        .symbols
        .insert_many(declarations.iter().map(|(_, declaration)| *declaration));
    scope.plan.obligation_owners = scope
        .plan
        .symbols
        .insert_many(declarations.iter().filter_map(|(machine, declaration)| {
            elaboration
                .tables
                .machines
                .get(*machine)
                .filter(|table| !table.obligations.is_empty())
                .map(|_| *declaration)
        }));
    scope.plan.has_obligations = !scope.plan.obligation_owners.is_empty();
    elaboration.module.scalars.scalar_applications.proof_scope = scope;
}

fn arrival_integer(
    ty: typed_trees::side_table::TypeId,
    address: IntegerType,
) -> Option<IntegerType> {
    use semantic_vocabulary::IntegerSign;
    use typed_trees::side_table::TypeId;
    match ty {
        TypeId::ADDRESS => Some(address),
        TypeId::I32 => IntegerType::new(IntegerSign::Signed, 32).ok(),
        TypeId::I64 => IntegerType::new(IntegerSign::Signed, 64).ok(),
        TypeId::U32 => IntegerType::new(IntegerSign::Unsigned, 32).ok(),
        TypeId::U64 => IntegerType::new(IntegerSign::Unsigned, 64).ok(),
        _ => None,
    }
}

// An omitted result is the canonical Unit type. An explicitly empty
// type identity is malformed and must be rejected by the encoder.
fn declared_service_signature(
    parameters: &[&str],
    result: Option<&str>,
) -> Result<[u8; 32], &'static str> {
    service_surface::declared_type_signature(parameters.iter().copied(), result.unwrap_or("unit"))
}

/// Attach canonical [`terminal_psi::TerminalProgramEntryContract`], matching
/// [`terminal_psi::TerminalServiceSchema`], [`terminal_psi::CallingAbiDeclaration`],
/// [`terminal_psi::CallingPolicyRequest`], and proof-scope rows to a side-table
/// [`Elaboration`] for each bound target deployment.
pub fn attach_side_table_program_entry_contracts(
    elaboration: &mut Elaboration,
    entries: &[SideTableEntryContractInput<'_>],
    address_type: IntegerType,
) -> Result<(), &'static str> {
    let Some(terminal_psi::TargetMachineCallable::Machine(entry_machine)) =
        elaboration.module.entry
    else {
        return Ok(());
    };
    if entries.is_empty()
        || !elaboration
            .module
            .interfaces
            .program_entry_contracts
            .is_empty()
    {
        return Ok(());
    }

    let first_custody = entries[0].custody;
    let has_any_policy = entries.iter().any(|entry| entry.policy_machine.is_some());
    if has_any_policy {
        populate_side_table_proof_scope(elaboration, first_custody, None);
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut seen_targets: Vec<&str> = Vec::new();
    for entry in entries {
        if entry.boundary_schema.is_empty() || entry.physical_source_digest == [0; 32] {
            return Err("program entry lost its boundary schema or physical source digest");
        }
        if seen_targets.contains(&entry.target_name) {
            continue;
        }
        // The service surface and calling storage describe the same arrivals.
        // A shared physical/semantic requirement has only one declaration.
        let is_linux_cli =
            entry.entry_schema == semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication;
        let existing_cli_type = is_linux_cli
            .then(|| {
                elaboration
                    .module
                    .types
                    .structural_types
                    .iter()
                    .find_map(|decl| {
                        let terminal_psi::StructuralTypeShape::ElementView {
                            element,
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                        } = decl.shape
                        else {
                            return None;
                        };
                        let elem = elaboration
                            .module
                            .types
                            .structural_types
                            .iter()
                            .find(|row| row.id == element)?;
                        if elem.shape.is_shared_readable_byte_view() {
                            let text = identities.text(decl.identity)?.to_owned();
                            Some((decl.id, text))
                        } else {
                            None
                        }
                    })
            })
            .flatten();
        let cli_arg_type = is_linux_cli.then(|| {
            existing_cli_type
                .as_ref()
                .map(|(_, text)| text.clone())
                .unwrap_or_else(|| "@[@[u8]]".to_owned())
        });
        let target_entry_id = entry.entry_machine.unwrap_or(entry_machine);
        let is_direct_physical =
            entry.physical_arrival_requirement == Some(entry.semantic_arrival_requirement);
        let visible_entry_signature = elaboration
            .module
            .machines
            .iter()
            .find(|machine| machine.id == target_entry_id)
            .and_then(|machine| {
                if !is_direct_physical
                    && (machine.structural_parameters.is_empty() || !machine.parameters.is_empty())
                {
                    return None;
                }
                let checked = machine.declaration.as_ref()?;
                if checked.parameter_types.len() != machine.parameter_order.len() {
                    return None;
                }
                let param_names: Option<Vec<String>> = checked
                    .parameter_types
                    .iter()
                    .map(|&ty| identities.text(ty).map(str::to_owned))
                    .collect();
                let param_names = param_names?;
                let result_name = match machine.result {
                    terminal_psi::TerminalMachineResult::Unit => None,
                    _ => Some(identities.text(checked.result_type)?.to_owned()),
                };
                let mut scalar_storage = |scalar| {
                    ensure_side_table_structural_scalar(
                        &mut elaboration.module.types.structural_types,
                        &mut identities,
                        scalar,
                        &contracts::format_scalar_carrier_name(scalar),
                    )
                };
                let mut scalars = machine.parameters.iter();
                let mut records = machine.structural_parameters.iter();
                let mut abi_params = Vec::with_capacity(machine.parameter_order.len());
                for kind in &machine.parameter_order {
                    abi_params.push(match kind {
                        terminal_psi::BoundaryParameterKind::Scalar => (
                            scalar_storage(scalars.next()?.scalar_type),
                            terminal_psi::StructuralAccess::Owned,
                        ),
                        terminal_psi::BoundaryParameterKind::Structural => {
                            let parameter = records.next()?;
                            (parameter.structural_type, parameter.access)
                        }
                    });
                }
                if scalars.next().is_some() || records.next().is_some() {
                    return None;
                }
                let abi_result = match &machine.result {
                    terminal_psi::TerminalMachineResult::Structural(value) => {
                        Some(value.structural_type)
                    }
                    terminal_psi::TerminalMachineResult::Scalar(value) => {
                        Some(scalar_storage(value.scalar_type))
                    }
                    terminal_psi::TerminalMachineResult::Unit => None,
                };
                Some((param_names, result_name, abi_params, abi_result))
            });
        let (semantic_param_names, semantic_result_name, semantic_abi_override): (
            Vec<String>,
            Option<String>,
            Option<(
                Vec<(
                    semantic_vocabulary::StructuralTypeId,
                    terminal_psi::StructuralAccess,
                )>,
                Option<semantic_vocabulary::StructuralTypeId>,
            )>,
        ) = if is_direct_physical {
            if let Some((param_names, result_name, abi_params, abi_result)) =
                visible_entry_signature
                    .as_ref()
                    .filter(|(params, _, _, _)| params.len() == entry.physical_parameters.len())
            {
                (
                    param_names.clone(),
                    result_name.clone(),
                    Some((abi_params.clone(), *abi_result)),
                )
            } else {
                (
                    entry
                        .physical_parameters
                        .iter()
                        .map(|(name, _)| name.clone())
                        .collect(),
                    entry.physical_result.map(|(name, _)| name.clone()),
                    None,
                )
            }
        } else if is_linux_cli {
            (vec![cli_arg_type.clone().unwrap_or_default()], None, None)
        } else if let Some((param_names, result_name, abi_params, abi_result)) =
            visible_entry_signature
                .as_ref()
                .filter(|(params, result, _, _)| params.len() == 2 && result.is_none())
        {
            (
                param_names.clone(),
                result_name.clone(),
                Some((abi_params.clone(), *abi_result)),
            )
        } else {
            (vec!["Extent".to_owned(), "Extent".to_owned()], None, None)
        };
        let mut storage_grant_carrier_key: Option<String> = None;
        let mut semantic_param_names = semantic_param_names;
        if !is_direct_physical
            && !is_linux_cli
            && let Some((ref abi_params, None)) = semantic_abi_override
            && abi_params.len() == 2
            && abi_params[0].0 == abi_params[1].0
        {
            let extent_type_id = abi_params[0].0;
            let is_extent_carrier = elaboration
                .module
                .types
                .structural_types
                .iter()
                .find(|row| row.id == extent_type_id)
                .is_some_and(|row| {
                    row.owns_linear_claim
                        && row.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                        && matches!(row.shape, terminal_psi::StructuralTypeShape::Record { ref fields, .. } if fields.len() == 2)
                });
            if is_extent_carrier {
                use application_identity::type_identity::{
                    encoding::{CoordinateTag, atom, bare, byte_atom, compound},
                    vocabulary::{ConstraintForm, Label, NameForm, OwnerForm, TypeForm},
                };
                let nominal = |path: &str| {
                    compound(
                        NameForm::Nominal,
                        [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
                    )
                };
                let bundled_extent = |path: &str| {
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(
                                OwnerForm::ToolchainSource,
                                &language_core::bundled_files::core_revision::EXTENT,
                            ),
                            atom(Label::Path, path),
                        ],
                    )
                };
                let carrier_key =
                    compound(TypeForm::Named, [atom(Label::Name, &nominal("Extent"))]);
                let owned = compound(
                    CoordinateTag::Declaration,
                    [
                        atom(CoordinateTag::Path, "Extent::Granted"),
                        compound(CoordinateTag::Owner, [carrier_key.clone()]),
                    ],
                );
                let domain_key = bundled_extent(&owned);
                let owner_key = bundled_extent("ProgramStorageEntry::enter");
                let inner_domain = compound(
                    ConstraintForm::DeclaredDomain,
                    [atom(Label::Name, &nominal("Extent::Granted"))],
                );
                let outer_domain = compound(
                    ConstraintForm::DeclaredDomain,
                    [atom(Label::Name, &inner_domain)],
                );
                let checked_key =
                    compound(TypeForm::Constrained, [carrier_key.clone(), outer_domain]);

                let carrier_decl_id = identities.intern("toolchain::Extent");
                let carrier_key_id = identities.intern(&carrier_key);
                let domain_key_id = identities.intern(&domain_key);
                let owner_key_id = identities.intern(&owner_key);
                let req_key_id = identities.intern(entry.semantic_arrival_requirement);
                let checked_key_id = identities.intern(&checked_key);

                let mut extent_field_ids = None;
                if let Some(carrier_row) = elaboration
                    .module
                    .types
                    .structural_types
                    .iter_mut()
                    .find(|row| row.id == extent_type_id)
                {
                    carrier_row.declaration_identity = carrier_decl_id;
                    carrier_row.identity = carrier_key_id;
                    if let terminal_psi::StructuralTypeShape::Record { ref fields, .. } =
                        carrier_row.shape
                        && fields.len() == 2
                    {
                        extent_field_ids = Some((fields[0].id, fields[1].id));
                    }
                }
                if let Some(domain_row) = elaboration
                    .module
                    .types
                    .structural_domains
                    .iter_mut()
                    .find(|row| {
                        row.carrier == extent_type_id
                            && identities
                                .text(row.identity)
                                .is_some_and(|text| text.contains("Granted"))
                    })
                {
                    domain_row.identity = domain_key_id;
                    domain_row.subject_identity = carrier_key_id;
                    domain_row.complete_predicate_theory = true;
                    let route = terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                        requirement_identity: req_key_id,
                        declaration: terminal_psi::NominalDeclarationIdentity::new(owner_key_id),
                    };
                    let routes = domain_row.establishment_routes.get_or_insert_with(Vec::new);
                    if !routes.contains(&route) {
                        routes.push(route);
                    }
                    if let Some((base_field, length_field)) = extent_field_ids {
                        let subject = domain_row
                            .predicate
                            .as_ref()
                            .map(|pred| pred.subject)
                            .unwrap_or(
                                semantic_vocabulary::PlaceId::new(1).expect("nonzero place"),
                            );
                        let field_term = |field, scalar_type| {
                            Box::new(semantic_vocabulary::IntegerMathTerm::Embed(Box::new(
                                semantic_vocabulary::ScalarTerm::IntegerField {
                                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                                    root: subject,
                                    path: vec![
                                        semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                            field,
                                        ),
                                    ],
                                    scalar_type,
                                },
                            )))
                        };
                        let no_wrap = semantic_vocabulary::Proposition::IntegerMathLessOrEqual(
                            semantic_vocabulary::IntegerMathTerm::Add(
                                field_term(
                                    base_field,
                                    IntegerType::address(64).expect("address64"),
                                ),
                                field_term(
                                    length_field,
                                    IntegerType::new(
                                        semantic_vocabulary::IntegerSign::Unsigned,
                                        64,
                                    )
                                    .expect("u64"),
                                ),
                            ),
                            semantic_vocabulary::IntegerMathTerm::IntegerLiteral(
                                semantic_vocabulary::IntegerMathLiteral::from_integer_value(
                                    semantic_vocabulary::IntegerValue::Unsigned(1u128 << 64),
                                ),
                            ),
                        );
                        domain_row.predicate = Some(terminal_psi::StructuralDomainPredicate {
                            subject,
                            proposition: no_wrap,
                        });
                    }
                }
                if let Some(entry_tm) = elaboration
                    .module
                    .machines
                    .iter_mut()
                    .find(|machine| machine.id == target_entry_id)
                    && let Some(checked) = entry_tm.declaration.as_mut()
                {
                    checked.parameter_types = vec![checked_key_id, checked_key_id];
                    let matching_handles: Vec<_> = elaboration
                        .module
                        .scalars
                        .scalar_applications
                        .proof_scope
                        .declarations
                        .iter()
                        .filter_map(|(handle, scope_entry)| {
                            if let terminal_psi::ProofScopeDeclaration::Callable(scope_decl) =
                                scope_entry
                                && scope_decl.callable == checked.callable
                                && scope_decl.semantic_declaration == checked.semantic_declaration
                            {
                                Some(handle)
                            } else {
                                None
                            }
                        })
                        .collect();
                    for handle in matching_handles {
                        if let terminal_psi::ProofScopeDeclaration::Callable(scope_decl) =
                            elaboration
                                .module
                                .scalars
                                .scalar_applications
                                .proof_scope
                                .declarations
                                .get_mut(handle)
                        {
                            scope_decl.parameter_types = vec![checked_key_id, checked_key_id];
                        }
                    }
                }
                semantic_param_names = vec![checked_key.clone(), checked_key];
                storage_grant_carrier_key = Some(carrier_key);
            }
        }
        use typed_trees::side_table::TypeId;
        fn physical_type((name, ty): &(String, TypeId)) -> (&str, Option<TypeId>) {
            (name, Some(*ty))
        }
        let physical_params: Vec<_> = entry
            .physical_parameters
            .iter()
            .map(physical_type)
            .collect();
        let semantic_params: Vec<_> = semantic_param_names
            .iter()
            .map(|name| (name.as_str(), None))
            .collect();
        let arrivals = std::iter::once((
            entry.semantic_arrival_requirement,
            semantic_params.as_slice(),
            semantic_result_name.as_deref().map(|name| (name, None)),
        ))
        .chain(
            entry
                .physical_arrival_requirement
                .filter(|&name| name != entry.semantic_arrival_requirement)
                .map(|name| {
                    (
                        name,
                        physical_params.as_slice(),
                        entry.physical_result.map(physical_type),
                    )
                }),
        );
        let declaration_id = identities.intern(&entry.schema_identity());
        let application_id = identities.intern(entry.boundary_schema);
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == declaration_id && row.application == application_id)
        {
            let owner_package = entry.custody.package_identity();
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(entry.boundary_schema);
            surface.trait_name = trait_name;
            surface.trait_package_identity = owner_package;
            for (requirement, params, result) in arrivals.clone() {
                let semantic_vocabulary::RequirementName {
                    owner,
                    method: name,
                } = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?;
                let req_id = surface.identities.intern(requirement);
                if surface
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == req_id)
                {
                    continue;
                }
                let format_surface_type = |(raw, ty): (&str, Option<TypeId>)| {
                    if !raw.is_empty()
                        && ty
                            .and_then(|ty| arrival_integer(ty, address_type))
                            .is_some()
                    {
                        format!("named(name({raw}))")
                    } else {
                        raw.to_owned()
                    }
                };
                let formatted_params: Vec<String> =
                    params.iter().copied().map(format_surface_type).collect();
                let formatted_result = result.map(format_surface_type);
                let parameter_type_identities: Vec<_> = formatted_params
                    .iter()
                    .map(|param| surface.identities.intern(param))
                    .collect();
                let param_refs: Vec<&str> = formatted_params.iter().map(String::as_str).collect();
                let declared_type_signature =
                    declared_service_signature(&param_refs, formatted_result.as_deref())?;
                let result_type_identity = formatted_result
                    .as_deref()
                    .map(|name| surface.identities.intern(name))
                    .unwrap_or_default();
                let entry_claims = if requirement == entry.semantic_arrival_requirement
                    && let Some(ref carrier_key) = storage_grant_carrier_key
                {
                    let carrier_id = surface.identities.intern(carrier_key);
                    (0..params.len())
                        .map(|parameter_index| service_surface::ServiceEntryClaim {
                            parameter_index,
                            carrier_identity: carrier_id,
                            domain: terminal_semantics::program_storage_entry::SURFACE_GRANT
                                .to_owned(),
                            predicate_presence: language_core::DomainPredicatePresence::Present,
                            effective_carry: language_core::CarryPolicy::default(),
                            authority_flow: service_surface::ServiceEntryAuthorityFlow::Accepts,
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.to_owned(),
                    requirement_owner: owner.to_owned(),
                    requirement_identity: req_id,
                    parameter_count: params.len(),
                    has_result: result.is_some(),
                    parameter_type_identities,
                    result_type_identity,
                    declared_type_signature,
                    entry_claims,
                    ..Default::default()
                });
            }
            let surface = native_services::complete_receiver(surface)?;
            elaboration.module.interfaces.service_schemas.push(
                terminal_psi::TerminalServiceSchema {
                    declaration: declaration_id,
                    application: application_id,
                    surface: std::sync::Arc::new(surface),
                },
            );
        }

        if let Some(policy_machine) = entry.policy_machine
            && let Some(policy_decl_id) = elaboration
                .module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Machine(policy_machine))
        {
            let mut signature_ids = Vec::new();
            for (requirement, names, result) in arrivals {
                let declaring_owner = semantic_vocabulary::RequirementName::parse(requirement)
                    .ok_or("program entry lost its declared requirement identity")?
                    .owner;
                let id = semantic_vocabulary::CallingAbiIdentity {
                    requirement_identity: requirement.to_owned(),
                    declaring_application: declaring_owner.to_owned(),
                    operands: Vec::new(),
                }
                .id();
                signature_ids.push(id);
                if elaboration
                    .module
                    .interfaces
                    .calling_abi_signatures
                    .iter()
                    .any(|row| row.id == id)
                {
                    continue;
                }
                let declaring_application_id = identities.intern(declaring_owner);
                let req_id_for_abi = identities.intern(requirement);
                let matching_boundaries: Vec<_> = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter(|row| row.identity == req_id_for_abi)
                    .map(|row| row.id)
                    .collect();
                let physical_boundary_abi =
                    if Some(requirement) == entry.physical_arrival_requirement {
                        matching_boundaries
                            .first()
                            .and_then(|&bid| {
                                elaboration
                                    .module
                                    .interfaces
                                    .boundary_machines
                                    .iter()
                                    .find(|row| row.id == bid)
                            })
                            .cloned()
                    } else {
                        None
                    };
                let (parameters, result, formals) = if requirement
                    == entry.semantic_arrival_requirement
                    && let Some((ref abi_params, abi_result)) = semantic_abi_override
                {
                    let parameters = abi_params
                        .iter()
                        .map(
                            |&(structural_type, access)| terminal_psi::CallingAbiParameter {
                                structural_type,
                                callback_backing: Some(structural_type),
                                access,
                            },
                        )
                        .collect();
                    let formals = (0..abi_params.len())
                        .map(|idx| terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new((idx as u64) + 1)
                                .expect("nonzero param"),
                            native_ordinal: idx as u32,
                        })
                        .collect();
                    (parameters, abi_result, formals)
                } else if let Some(ref b) = physical_boundary_abi {
                    let mut intern_scalar_type = |scalar: semantic_vocabulary::ScalarType| {
                        let name = contracts::format_scalar_carrier_name(scalar);
                        ensure_side_table_structural_scalar(
                            &mut elaboration.module.types.structural_types,
                            &mut identities,
                            scalar,
                            &name,
                        )
                    };
                    let mut scalar_idx = 0usize;
                    let mut struct_idx = 0usize;
                    let mut parameters = Vec::with_capacity(b.parameter_order.len());
                    let mut formals = Vec::with_capacity(b.parameter_order.len());
                    for (idx, kind) in b.parameter_order.iter().enumerate() {
                        let (structural_type, access) = match kind {
                            terminal_psi::BoundaryParameterKind::Scalar => {
                                let scalar = b.scalar_parameters[scalar_idx];
                                scalar_idx += 1;
                                (
                                    intern_scalar_type(scalar),
                                    terminal_psi::StructuralAccess::Owned,
                                )
                            }
                            terminal_psi::BoundaryParameterKind::Structural => {
                                let param = &b.structural_parameters[struct_idx];
                                struct_idx += 1;
                                (param.structural_type, param.access)
                            }
                        };
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new((idx as u64) + 1)
                                .expect("nonzero param"),
                            native_ordinal: idx as u32,
                        });
                    }
                    let result = match &b.result {
                        terminal_psi::BoundaryMachineResult::Unit => None,
                        terminal_psi::BoundaryMachineResult::Scalar(q) => {
                            Some(intern_scalar_type(q.scalar_type))
                        }
                        terminal_psi::BoundaryMachineResult::Structural(s) => {
                            Some(s.structural_type)
                        }
                    };
                    (parameters, result, formals)
                } else {
                    if is_direct_physical {
                        return Err("direct program arrival has no typed machine signature");
                    }
                    let mut storage_type_with_access =
                        |(name, ty): (&str, Option<TypeId>)| -> Result<_, &'static str> {
                            if let Some(ty) = ty {
                                let integer = arrival_integer(ty, address_type)
                                    .ok_or("physical arrival has no supported scalar storage")?;
                                let storage = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    semantic_vocabulary::ScalarType::Integer(integer),
                                    name,
                                );
                                return Ok((storage, terminal_psi::StructuralAccess::Owned));
                            }
                            if !is_linux_cli {
                                let storage = ensure_side_table_extent_structural_type(
                                    &mut elaboration.module.types.structural_types,
                                    &mut elaboration.module.layouts.native_layouts,
                                    &mut identities,
                                    address_type,
                                );
                                return Ok((storage, terminal_psi::StructuralAccess::Owned));
                            }
                            use semantic_vocabulary::{IntegerSign, ScalarType};
                            let storage = if let Some((existing_id, _)) = existing_cli_type {
                                existing_id
                            } else {
                                let byte_ty = ensure_side_table_structural_scalar(
                                    &mut elaboration.module.types.structural_types,
                                    &mut identities,
                                    ScalarType::Integer(
                                        IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
                                    ),
                                    "u8",
                                );
                                let inner_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: inner_id,
                                        identity: identities.intern("@[u8]"),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: byte_ty,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                let outer_id = semantic_vocabulary::StructuralTypeId::new(
                                    (elaboration.module.types.structural_types.len() as u64) + 1,
                                )
                                .expect("non-zero structural type id");
                                elaboration.module.types.structural_types.push(
                                    terminal_psi::StructuralTypeDeclaration {
                                        declaration_identity:
                                            terminal_psi::TerminalIdentityIndex::ABSENT,
                                        quotient_carrier: None,
                                        id: outer_id,
                                        identity: identities.intern(name),
                                        owns_linear_claim: false,
                                        multiplicity:
                                            terminal_psi::StructuralMultiplicity::Unrestricted,
                                        no_code_affine_cleanup: true,
                                        descriptor_cleanup: true,
                                        has_erased_lifetimes: false,
                                        nominal_cleanup: None,
                                        shape: terminal_psi::StructuralTypeShape::ElementView {
                                            element: inner_id,
                                            access: Some(
                                                terminal_psi::StructuralAccess::SharedBorrow,
                                            ),
                                        },
                                        scalar_restriction: None,
                                        requires: Vec::new(),
                                    },
                                );
                                outer_id
                            };
                            Ok((storage, terminal_psi::StructuralAccess::SharedBorrow))
                        };
                    let result = result
                        .map(&mut storage_type_with_access)
                        .transpose()?
                        .map(|(storage, _)| storage);
                    let mut parameters = Vec::with_capacity(names.len());
                    let mut formals = Vec::with_capacity(names.len());
                    for (idx, &name) in names.iter().enumerate() {
                        let (structural_type, access) = storage_type_with_access(name)?;
                        parameters.push(terminal_psi::CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access,
                        });
                        formals.push(terminal_psi::CallingRuntimeFormal {
                            identity: semantic_vocabulary::NativeParameterId::new((idx as u64) + 1)
                                .expect("nonzero param"),
                            native_ordinal: idx as u32,
                        });
                    }
                    (parameters, result, formals)
                };
                for matched_boundary in matching_boundaries {
                    if !elaboration
                        .module
                        .interfaces
                        .calling_signatures
                        .iter()
                        .any(|row| row.boundary == matched_boundary)
                    {
                        elaboration.module.interfaces.calling_signatures.push(
                            terminal_psi::CallingSignatureDeclaration {
                                boundary: matched_boundary,
                                application: Ok(id),
                            },
                        );
                    }
                }
                elaboration
                    .module
                    .interfaces
                    .calling_signatures
                    .sort_unstable_by_key(|row| row.boundary);
                elaboration.module.interfaces.calling_abi_signatures.push(
                    terminal_psi::CallingAbiDeclaration {
                        id,
                        requirement_identity: req_id_for_abi,
                        declaring_application: declaring_application_id,
                        operands: Vec::new(),
                        formals: Vec::new(),
                        default_eligible: true,
                        physical_owner: Ok(
                            semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                        ),
                        storage: Ok(terminal_psi::CallingAbiStorage {
                            parameters,
                            result,
                            telescope: terminal_psi::CallingSignatureTelescope {
                                parameters: formals,
                                binders: Vec::new(),
                                direct_callbacks: Vec::new(),
                            },
                        }),
                    },
                );
            }

            elaboration
                .module
                .interfaces
                .calling_abi_signatures
                .sort_unstable_by_key(|row| row.id);
            elaboration.calling_policy_requests.push(
                terminal_check_tables::program::LoweredCallingPolicyRequest {
                    origin: entry.calling_origin.clone(),
                    request: terminal_psi::CallingPolicyRequest {
                        declaration: Ok(declaration_id),
                        display_name: entry.boundary_schema.to_owned(),
                        instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                            declaring_application: application_id,
                            policy_declaration: Ok(policy_decl_id),
                            policy: Ok(terminal_psi::TargetMachineCallable::Machine(
                                policy_machine,
                            )),
                            signatures: Ok(signature_ids),
                        }]),
                    },
                },
            );
        }

        elaboration.module.interfaces.program_entry_contracts.push(
            terminal_psi::TerminalProgramEntryContract {
                target: entry.target_name.to_owned(),
                entry: entry.entry_machine.unwrap_or(entry_machine),
                schema_declaration: declaration_id,
                schema_application: application_id,
                physical_source_digest: entry.physical_source_digest,
            },
        );
        seen_targets.push(entry.target_name);
    }
    elaboration
        .module
        .interfaces
        .calling_abi_signatures
        .sort_unstable_by_key(|row| row.id);
    elaboration.module.identities = identities.build();
    Ok(())
}

/// Builds Stage 06 [`terminal_check_tables::compilation::CallableArrivalWitness`]
/// checks for every bound program entry whose lowered machine carries entry
/// `requires` clauses. Each witness constructs a minimal arrival caller that
/// invokes the bound entry with no extra premises so Stage 06 discharges its
/// `CallRequirement` obligations through the ordinary kernel.
pub fn build_side_table_entry_arrival_witnesses(
    elaboration: &Elaboration,
    entries: &[(String, MachineId, source_admission::RetainedDeclaration)],
) -> Vec<Checked<terminal_check_tables::compilation::CallableArrivalWitness>> {
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId};
    use terminal_check_tables::compilation::CallableArrivalWitness;
    use terminal_check_tables::edges::{Actual, Callee, Destination, EdgeRow, InvocationRow};
    use terminal_check_tables::names::MachineNames;
    use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
    use terminal_check_tables::program::{MachineSources, SourceOrigin, Unpositioned};
    use terminal_check_tables::values::{ValueOrigin, ValueRow};
    use terminal_check_tables::{MachineTables, ProgramPoint};

    let mut witnesses = Vec::new();
    let mut seen_callees: Vec<MachineId> = Vec::new();
    for (slot, callee_id, retained) in entries {
        if seen_callees.contains(callee_id) {
            continue;
        }
        let Some(callee_machine) = elaboration
            .module
            .machines
            .iter()
            .find(|machine| machine.id == *callee_id)
        else {
            continue;
        };
        let clause_count = callee_machine.contract.requires.len();
        if clause_count == 0 {
            continue;
        }
        if !callee_machine.contract.structural_parameters.is_empty()
            || !callee_machine.contract.erased_scalar_formals.is_empty()
            || !callee_machine.contract.erased_proof_formals.is_empty()
            || matches!(
                callee_machine.contract.result,
                terminal_psi::TerminalMachineResult::Structural(_)
            )
        {
            continue;
        }
        seen_callees.push(*callee_id);

        let mut witness_elab = elaboration.clone();
        let old_count = witness_elab.module.machines.len();
        let Some(caller_id) = MachineId::new((old_count + 1) as u64) else {
            continue;
        };
        for idx in 1..=old_count {
            if let Some(id) = MachineId::new(idx as u64)
                && !witness_elab.requirements.contains(&id)
            {
                witness_elab.requirements.push(id);
            }
        }

        let block_id = BlockId::new(1).expect("nonzero block id");
        let op_id = OperationId::new(1).expect("nonzero operation id");
        let edge_id = EdgeId::new(1).expect("nonzero edge id");
        let mut caller_tables = MachineTables::default();
        let mut formal_decls = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut arg_values = Vec::with_capacity(callee_machine.contract.parameters.len());
        let mut actuals = Vec::with_capacity(callee_machine.contract.parameters.len());
        for (position, param_decl) in callee_machine.contract.parameters.iter().enumerate() {
            let val = caller_tables.values.push(ValueRow {
                scalar_type: param_decl.scalar_type,
                origin: ValueOrigin::MachineParameter {
                    position: position as u32,
                },
                rigid: None,
            });
            formal_decls.push(terminal_psi::ValueDeclaration {
                id: val,
                scalar_type: param_decl.scalar_type,
                qualifications: param_decl.qualifications,
            });
            arg_values.push(val);
            actuals.push(Actual::Value(val));
        }

        let invocation_id = caller_tables.invocations.push(InvocationRow {
            required_contract: None,
            site: InvocationSite::Operation(op_id),
            callee: Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                *callee_id,
            )),
            actuals,
            requirements: Vec::new(),
        });
        let mut req_obligations = Vec::with_capacity(clause_count);
        for clause in 0..clause_count {
            let ob = caller_tables.obligations.push(ObligationRow {
                kind: ObligationKind::CallRequirement {
                    invocation: invocation_id,
                    clause: clause as u32,
                },
                created_at: ProgramPoint::BlockEntry(block_id),
            });
            req_obligations.push(ob);
        }
        if let Some(row) = caller_tables.invocations.get_mut(invocation_id) {
            row.requirements = req_obligations.clone();
        }
        let _ = caller_tables.edges.push(EdgeRow {
            source: block_id,
            destination: Destination::Return,
            dispositions: Vec::new(),
        });

        let (op_result, op_kind) = match callee_machine.contract.result {
            terminal_psi::TerminalMachineResult::Scalar(ret_decl) => {
                let ret_val = caller_tables.values.push(ValueRow {
                    scalar_type: ret_decl.scalar_type,
                    origin: ValueOrigin::Operation(op_id),
                    rigid: None,
                });
                (
                    terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
                        id: ret_val,
                        scalar_type: ret_decl.scalar_type,
                        qualifications: ret_decl.qualifications,
                    }),
                    terminal_psi::OperationKind::Call {
                        callee: *callee_id,
                        arguments: arg_values,
                        erased_arguments: Vec::new(),
                        erased_proof_arguments: Vec::new(),
                        requirement_obligations: req_obligations,
                        crash_continuations: Vec::new(),
                    },
                )
            }
            terminal_psi::TerminalMachineResult::Unit
            | terminal_psi::TerminalMachineResult::Structural(_) => (
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::CallUnit {
                    callee: *callee_id,
                    arguments: arg_values,
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: req_obligations,
                    crash_continuations: Vec::new(),
                },
            ),
        };

        let mut block = terminal_psi::Block::plain(
            block_id,
            formal_decls,
            terminal_psi::Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        );
        block.operations.push(terminal_psi::Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: op_id,
            result: op_result,
            kind: op_kind,
        });

        let mut caller_contract = callee_machine.contract.clone();
        caller_contract.result = terminal_psi::TerminalMachineResult::Unit;
        caller_contract.requires.clear();
        caller_contract.ensures.clear();

        let caller_machine = terminal_psi::TerminalMachine {
            call_formations: vec![terminal_psi::CallFormation {
                site: terminal_psi::CallSite::Operation(op_id),
                acknowledgement: terminal_psi::CallAcknowledgement::default(),
                tail_callee: None,
            }],
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::default(),
            id: caller_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: block_id,
            blocks: vec![block],
            contract: caller_contract,
        };

        let declared = elaboration
            .names
            .get(*callee_id)
            .and_then(|names| names.declared);
        let origin = declared
            .map(SourceOrigin::Authored)
            .unwrap_or(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent));
        let mut caller_sources = MachineSources::default();
        caller_sources.blocks.push(origin);
        caller_sources.operations.push(origin);
        caller_sources.edges.push(origin);
        for _ in 0..clause_count {
            caller_sources.obligations.push(origin);
        }
        let caller_names = MachineNames {
            machine: slot.clone(),
            declared,
            ..MachineNames::default()
        };

        witness_elab.module.machines.push(caller_machine);
        witness_elab.tables.machines.push(caller_tables);
        witness_elab.sources.push(caller_sources);
        witness_elab.names.push(caller_names);
        witness_elab.module.entry = Some(semantic_vocabulary::TargetMachineCallable::Machine(
            caller_id,
        ));

        witnesses.push(Ok(CallableArrivalWitness {
            slot: slot.clone(),
            semantic_schema: retained.clone(),
            requirement: retained.clone(),
            implementation: retained.clone(),
            callee_requirement: None,
            elaboration: witness_elab,
            required_inputs: Vec::new(),
            supplied_inputs: Vec::new(),
            nominal_premises: Vec::new(),
            members: arena::Arena::default(),
            address_model: None,
        }));
    }
    witnesses
}

/// Lowered member machine of a conformance item emitted on the side-table path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableLoweredConformanceMember {
    pub conformance_symbol_id: u32, // Stage 02 symbol ID of the owning conformance item.
    pub requirement: Option<BoundaryRequirement>, // Matched boundary trait requirement, if this member fulfills one.
    pub machine_id: MachineId,                    // Entry state's lowered `MachineId`.
    pub boundary_id: Option<semantic_vocabulary::BoundaryMachineId>, // Set when planned for a specific specialized boundary instance.
}

#[derive(Clone)]
pub struct PhysicalEntry {
    pub method: BoundaryRequirement,
    pub owner: String,
    pub requirement: String,
}

pub struct PreparedProviderSelection {
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: String, // Target profile name when `selected` is true.
    pub schema_name: String, // Boundary service schema identity.
    pub schema_application: Option<String>, // Canonical applied service identity when parameterized.
    pub trait_symbol_id: u32,               // Stage 02 symbol ID of the boundary trait.
    pub provider_name: String,              // Display identity of the provider conformance.
    pub provider_application: Option<String>, // Canonical applied provider identity when parameterized.
    pub conformance_symbol_id: u32,           // Stage 02 symbol ID of the provider conformance.
    pub subject_type_args: Vec<u32>, // Resolved Stage 03 TypeIds for applied generic boundary trait arguments.
    pub subject_type_arg_domains: Vec<Vec<u32>>, // Sorted domain SymbolIds constraining each subject type argument.
    pub provider_type_args: Vec<u32>, // Resolved Stage 03 TypeIds for applied generic conformance arguments.
    pub provider_type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle>, // Domain-bearing alias targets for provider type arguments.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>, // Owning package identity, or `None` for toolchain/local items.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Custody attached to the published provider selection.
    pub selected: bool, // True for Build-selected providers; false for unselected conformances checked statically.
    pub physical_entry: Option<PhysicalEntry>,
    pub exported: bool, // True when the supplier publishes this closed provider record.
    pub methods: Vec<DeclaredBoundaryMethod>, // Declared trait methods paired against lowered conformance members.
    pub member_overrides: Vec<(String, u32)>, // Computed provider-constant `(method_name, target_machine_symbol)` bindings.
}

/// One boundary trait method realized by a side-table provider conformance.
pub struct SideTableProviderMethodInput<'a> {
    pub physical_entry: Option<&'a PhysicalEntry>,
    pub method_name: &'a str, // Unqualified method name on the provider conformance.
    pub requirement_owner: &'a str, // Qualified owning boundary trait identity.
    pub requirement_name: &'a str, // Qualified requirement identity (`Owner::method`).
    pub candidate_machine: MachineId, // Lowered implementation machine to verify against the boundary contract.
    pub boundary_id: Option<semantic_vocabulary::BoundaryMachineId>, // `None` when the requirement is unreachable in the current Product.
    pub parameter_types: &'a [&'a str], // Surface parameter type identities for `ServiceSurface`.
    pub result_type: Option<&'a str>,   // Surface result type identity, or `None` for Unit.
}

/// Build-selected provider binding (or unselected user conformance for static
/// contract checking when `selected == false`) attached to a side-table
/// [`Elaboration`] before Stage 06 checking so `static_contracts::publish`
/// verifies every conformance and emits canonical `provider_candidates`
/// alongside `service_schemas`, `provider_selections`, and `calling_policy_requests`.
pub struct SideTableProviderSelectionInput<'a> {
    pub calling_origin: Option<terminal_check_tables::program::CallingOrigin>,
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode,
    pub target_name: &'a str, // Target profile name; required non-empty when `selected` is true.
    pub schema_name: &'a str, // Boundary schema identity; empty entries are skipped.
    pub schema_application: Option<&'a str>, // Canonical applied schema identity, if parameterized.
    pub trait_symbol_id: u32, // Stage 02 symbol ID of the boundary trait.
    pub provider_name: &'a str, // Provider conformance identity; empty entries are skipped.
    pub provider_application: Option<&'a str>, // Canonical applied provider identity, if parameterized.
    pub conformance_symbol_id: u32,            // Stage 02 symbol ID of the provider conformance.
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>, // Owning package identity, if any.
    pub custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody, // Provider declaration custody.
    pub calling_policy: Option<MachineId>, // Specialized calling-policy machine for this schema, when selected.
    pub selected: bool, // When false, only queues static conformance checks without publishing a selection.
    pub exported: bool, // Publish the checked operation record independently of a static slot.
    pub methods: &'a [SideTableProviderMethodInput<'a>], // Lowered method realizations for this conformance.
}

fn attach_prepared_providers(
    entry: MachineId,
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    conformance_members: &[SideTableLoweredConformanceMember],
    lowered_requirements: &[LoweredRequirement],
    native_services: &[NativeServiceInput<'_>],
    roots: &SideTableLoweredRoots,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<()> {
    let param_slices: Vec<Vec<Vec<&str>>> = prepared_provider_selections
        .iter()
        .map(|sel| {
            sel.methods
                .iter()
                .map(|method| method.parameter_types.iter().map(String::as_str).collect())
                .collect()
        })
        .collect();
    let boundary_identity_strings: Vec<(semantic_vocabulary::BoundaryMachineId, String)> =
        elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .filter_map(|row| {
                elaboration
                    .module
                    .identities
                    .text(row.identity)
                    .map(|text| (row.id, text.to_owned()))
            })
            .collect();
    let method_inputs: Vec<Vec<SideTableProviderMethodInput<'_>>> = prepared_provider_selections
        .iter()
        .zip(param_slices.iter())
        .map(|(sel, sel_params)| {
            sel.methods
                .iter()
                .zip(sel_params.iter())
                .flat_map(|(method, params)| {
                    let applied_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> =
                        if !sel.subject_type_args.is_empty() {
                            roots
                                .specialized_boundary_methods
                                .iter()
                                .filter(|entry| {
                                    (entry.requirement == method.requirement
                                        || entry.requirement.signature
                                            == method.requirement.signature)
                                        && entry.type_args.len() >= sel.subject_type_args.len()
                                        && entry.type_args[..sel.subject_type_args.len()]
                                            == sel.subject_type_args[..]
                                        && (sel.subject_type_arg_domains.len()
                                            != sel.subject_type_args.len()
                                            || entry.type_arg_domains.len()
                                                >= sel.subject_type_arg_domains.len()
                                                && entry.type_arg_domains
                                                    [..sel.subject_type_arg_domains.len()]
                                                    == sel.subject_type_arg_domains[..])
                                })
                                .map(|entry| entry.boundary_id)
                                .collect()
                        } else {
                            Vec::new()
                        };
                    let boundary = if !sel.subject_type_args.is_empty() {
                        applied_boundaries.first().copied()
                    } else {
                        lowered_requirements
                            .iter()
                            .find(|row| row.requirement == method.requirement)
                            .map(|row| row.boundary)
                    };
                    let has_specialized_boundary_members =
                        conformance_members.iter().any(|member| {
                            member.conformance_symbol_id == sel.conformance_symbol_id
                                && member.requirement.is_some_and(|req| {
                                    req == method.requirement
                                        || req.signature == method.requirement.signature
                                })
                                && member.boundary_id.is_some()
                        });
                    let boundary_identity_strings = &boundary_identity_strings;
                    conformance_members
                        .iter()
                        .filter(move |member| {
                            member.conformance_symbol_id == sel.conformance_symbol_id
                                && member.requirement.is_some_and(|req| {
                                    req == method.requirement
                                        || req.signature == method.requirement.signature
                                })
                                && (!has_specialized_boundary_members
                                    || member.boundary_id.is_some())
                                && (sel.subject_type_args.is_empty()
                                    || member
                                        .boundary_id
                                        .is_none_or(|bid| applied_boundaries.contains(&bid)))
                        })
                        .map(move |member| {
                            let resolved_boundary = member.boundary_id.or(boundary);
                            let requirement_name = if (!sel.subject_type_args.is_empty()
                                || member.boundary_id.is_some())
                                && let Some(bid) = resolved_boundary
                                && let Some((_, id_text)) = boundary_identity_strings
                                    .iter()
                                    .find(|(candidate, _)| *candidate == bid)
                            {
                                id_text.as_str()
                            } else {
                                method.requirement_name.as_str()
                            };
                            SideTableProviderMethodInput {
                                physical_entry: sel
                                    .physical_entry
                                    .as_ref()
                                    .filter(|entry| entry.method == method.requirement),
                                method_name: method.method_name.as_str(),
                                requirement_owner: method.requirement_owner.as_str(),
                                requirement_name,
                                candidate_machine: member.machine_id,
                                boundary_id: resolved_boundary,
                                parameter_types: params.as_slice(),
                                result_type: method.result_type.as_deref(),
                            }
                        })
                })
                .collect()
        })
        .collect();
    let provider_inputs: Vec<SideTableProviderSelectionInput<'_>> = prepared_provider_selections
        .iter()
        .zip(method_inputs.iter())
        .filter(|(_, methods)| !methods.is_empty())
        .map(|(sel, methods)| SideTableProviderSelectionInput {
            target_name: sel.target_name.as_str(),
            composition_mode: sel.composition_mode,
            schema_name: sel.schema_name.as_str(),
            schema_application: sel.schema_application.as_deref(),
            trait_symbol_id: sel.trait_symbol_id,
            provider_name: sel.provider_name.as_str(),
            provider_application: sel.provider_application.as_deref(),
            conformance_symbol_id: sel.conformance_symbol_id,
            package: sel.package,
            custody: sel.custody,
            selected: sel.selected,
            exported: sel.exported,
            calling_policy: sel
                .selected
                .then(|| roots.policy_machine_for_trait(sel.trait_symbol_id))
                .flatten(),
            calling_origin: roots
                .policy_machines
                .iter()
                .find(|(owner, _, _)| *owner == sel.trait_symbol_id)
                .and_then(|(_, _, origin)| origin.clone()),
            methods: methods.as_slice(),
        })
        .collect();
    let unsupported = |reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason));
    // Storage needs provisional candidates, while policy evidence needs the
    // completed declarations, including the inferred write frames.
    attach_provider_contracts(elaboration, &provider_inputs).map_err(unsupported)?;
    attach_side_table_fixed_image_providers(
        elaboration,
        prepared_provider_selections,
        lowered_requirements,
    );
    crate::elaboration::finish_side_table_storage(entry, elaboration)?;
    if !roots.policy_machines.is_empty() {
        populate_side_table_proof_scope(
            elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::Missing,
            sources.map(|files| (roots, files)),
        );
    }
    // Match the same resolved requirements as attach_native_services. A package
    // may supply only some methods natively, even within a single receiver.
    let native_boundaries: Vec<_> = lowered_requirements
        .iter()
        .filter(|binding| {
            native_services
                .iter()
                .any(|service| service.selected.contains(&binding.requirement))
        })
        .map(|binding| binding.boundary)
        .collect();
    attach_provider_policies(elaboration, &provider_inputs, &native_boundaries)
        .map_err(unsupported)?;
    Ok(())
}

fn attach_side_table_fixed_image_providers(
    elaboration: &mut Elaboration,
    prepared_provider_selections: &[PreparedProviderSelection],
    lowered_requirements: &[LoweredRequirement],
) {
    use application_identity::type_identity::{
        compiler_type_identity,
        encoding::{CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use language_core::bundled_files::core_revision;
    use language_core::sealed_intrinsics::FixedImageOperation;
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryRequirementKind, ExternalBindingIdentity, IntegerType,
        ScalarType,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineResult, CheckedBoundaryExecution,
        CheckedMachineDeclaration, ExternalProviderConformance, ExternalProviderOwner,
        NominalDeclarationIdentity, TerminalCallableEnvelope, TerminalCallableTermination,
        TerminalMachineResult, TerminalProviderSelection, TerminalSealedNativeIntrinsic,
    };

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    for sel in prepared_provider_selections {
        if !sel.selected
            || sel.target_name != FixedImageOperation::TARGET
            || sel.schema_name != "ProgramImage"
            || sel.provider_name != "ProgramImageNativeProvider"
        {
            continue;
        }
        let Some(method_decl) = sel
            .methods
            .iter()
            .find(|m| m.requirement_name == "ProgramImage::retained_suffix_start")
        else {
            continue;
        };
        let Some(boundary_id) = lowered_requirements
            .iter()
            .find(|row| row.requirement == method_decl.requirement)
            .map(|row| row.boundary)
        else {
            continue;
        };
        let Some(boundary_index) = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter()
            .position(|row| row.id == boundary_id)
        else {
            continue;
        };

        let service = "ProgramImage";
        let name = "retained_suffix_start";
        let method = "ProgramImage::retained_suffix_start";
        let provider = "ProgramImageNativeProvider";
        let member = "ProgramImageNativeProvider::ProgramImage::retained_suffix_start";
        let revision = core_revision::PROGRAM_IMAGE;
        let exact = |path: &str| {
            compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::ToolchainSource, &revision),
                    atom(Label::Path, path),
                ],
            )
        };
        let callable = |path: &str| {
            compound(
                CoordinateTag::NamedCallable,
                [
                    atom(
                        CoordinateTag::Path,
                        &compound(
                            NameForm::Nominal,
                            [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
                        ),
                    ),
                    atom(CoordinateTag::Parameters, ""),
                    atom(CoordinateTag::ResultDispatch, ""),
                ],
            )
        };
        let required_callable = callable(method);
        let supplied_callable = callable(member);
        let service_owner_id = identities.intern(&exact(service));
        let method_state_id = identities.intern(&exact(method));
        let required_callable_id = identities.intern(&required_callable);
        let required_semantic_id = identities.intern(&format!(
            "toolchain::{}",
            callable_declaration_path(method, &required_callable)
        ));
        let provider_decl_id = identities.intern(&exact(provider));
        let provider_identity_id =
            identities.intern(&format!("toolchain::conformance({provider})"));
        let member_machine_id = identities.intern(&exact(member));
        let member_state_id = identities.intern(&exact(&format!("{member}::{name}")));
        let supplied_callable_id = identities.intern(&supplied_callable);
        let supplied_semantic_id = identities.intern(&format!(
            "toolchain::{}",
            callable_declaration_path(member, &supplied_callable)
        ));
        let schema_decl_id = identities.intern(&format!("toolchain::{service}"));
        let address_type_id = identities.intern(&compiler_type_identity("address"));

        let service_id = if let Some(existing_id) =
            elaboration.module.interfaces.boundary_machines[boundary_index].owning_service
            && let Some(row) = elaboration
                .module
                .interfaces
                .services
                .iter()
                .find(|row| row.id == existing_id && row.parents.is_empty())
        {
            (row.id, row.identity)
        } else {
            let service_identity = identities.intern(service);
            if let Some(row) = elaboration
                .module
                .interfaces
                .services
                .iter()
                .find(|row| row.identity == service_identity && row.parents.is_empty())
            {
                (row.id, row.identity)
            } else {
                let next_id = semantic_vocabulary::ServiceId::new(
                    (elaboration.module.interfaces.services.len() as u64) + 1,
                )
                .expect("nonzero service id");
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: next_id,
                        identity: service_identity,
                        parents: Vec::new(),
                    });
                (next_id, service_identity)
            }
        };

        let address = IntegerType::address(64).expect("address64");
        {
            let boundary = &mut elaboration.module.interfaces.boundary_machines[boundary_index];
            boundary.owner = NominalDeclarationIdentity::new(service_owner_id);
            boundary.identity = required_callable_id;
            boundary.owning_service = Some(service_id.0);
            boundary.kind = BoundaryRequirementKind::Trait;
            boundary.role = BoundaryDeclarationRole::Callable;
            boundary.completion = BoundaryCompletion::NormalReturn;
            boundary.result = BoundaryMachineResult::Scalar(ScalarType::Integer(address).into());
            if let Some(declaration) = boundary.declaration.as_mut() {
                declaration.execution = CheckedBoundaryExecution::Provider;
                declaration.method_arguments.clear();
                declaration.source.machine = NominalDeclarationIdentity::new(service_owner_id);
                declaration.source.state = NominalDeclarationIdentity::new(method_state_id);
                declaration.source.semantic_declaration = required_semantic_id;
                declaration.source.callable = required_callable_id;
                declaration.source.parameter_types.clear();
                declaration.source.result_type = address_type_id;
                declaration.source.specialization = None;
                declaration.source.published_may_suspend = false;
                declaration.source.published_may_block = false;
            }
        }

        let contract = side_table_machine_contract_commitment(
            MachineId::new(boundary_id.get()).expect("nonzero machine"),
            member,
            name,
            0,
            false,
            false,
        );
        let realization = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(member_machine_id),
            state: NominalDeclarationIdentity::new(member_state_id),
            semantic_declaration: supplied_semantic_id,
            parameter_types: Vec::new(),
            callable: supplied_callable_id,
            result_type: address_type_id,
            contract,
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let owner = ExternalProviderOwner {
            declaration: NominalDeclarationIdentity::new(provider_decl_id),
            identity: provider_identity_id,
            package: None,
        };
        let conformance = ExternalProviderConformance {
            requirement: NominalDeclarationIdentity::new(service_owner_id),
            requirement_identity: required_callable_id,
            requirement_package: None,
            numeric_intrinsic: None,
            sealed_intrinsic: Some(TerminalSealedNativeIntrinsic::FixedImage(
                FixedImageOperation::ProgramImageRetainedSuffixStart,
            )),
            requirement_schema: None,
            target: Some(FixedImageOperation::TARGET.to_owned()),
            realization,
            realization_package: None,
            provider: Some(owner),
            binding: ExternalBindingIdentity::CompilerIntrinsic,
        };
        let header = terminal_check_tables::contracts::CallableHeader {
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new(1).expect("nonzero result value id"),
                scalar_type: ScalarType::Integer(address),
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            }),
            proof: terminal_psi::MachineContract::empty(
                semantic_vocabulary::ContractId::new(1).expect("nonzero contract"),
            ),
            crash_policy:
                terminal_semantics::calls::callable_refinement::CallableCrashPolicy::Closed,
        };
        let envelope = TerminalCallableEnvelope {
            service_reach: Vec::new(),
            invocations: Vec::new(),
            suspends: false,
            blocks: false,
            termination: TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            },
        };
        if !elaboration
            .external_provider_candidates
            .iter()
            .any(|candidate| candidate.requirement == boundary_id)
        {
            elaboration.external_provider_candidates.push(
                terminal_check_tables::contracts::ExternalProviderCandidate {
                    source: symbols::SymbolHandle::invalid(),
                    state: symbols::SymbolHandle::invalid(),
                    requirement: boundary_id,
                    required: header.clone(),
                    supplied: header,
                    required_envelope: envelope.clone(),
                    supplied_envelope: envelope,
                    conformance,
                    completion: BoundaryCompletion::NormalReturn,
                    native_boundary: None,
                },
            );
        }
        if !elaboration
            .module
            .interfaces
            .service_schemas
            .iter()
            .any(|row| row.declaration == schema_decl_id && row.application == service_id.1)
        {
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name_text = identities.text(service_id.1).unwrap_or(service).to_owned();
            surface.trait_name = surface.identities.intern(&trait_name_text);
            let req_id = surface.identities.intern(&required_callable);
            let res_text = compiler_type_identity("address");
            let result_type_identity = surface.identities.intern(&res_text);
            if let Ok(declared_type_signature) =
                service_surface::declared_type_signature(std::iter::empty::<&str>(), &res_text)
            {
                surface.methods.push(service_surface::ServiceMethod {
                    name: name.to_owned(),
                    requirement_owner: service.to_owned(),
                    requirement_identity: req_id,
                    parameter_count: 0,
                    has_result: true,
                    parameter_type_identities: Vec::new(),
                    result_type_identity,
                    declared_type_signature,
                    terminates_guarantee: true,
                    ..Default::default()
                });
                if let Ok(surface) = native_services::complete_receiver(surface) {
                    elaboration.module.interfaces.service_schemas.push(
                        terminal_psi::TerminalServiceSchema {
                            declaration: schema_decl_id,
                            application: service_id.1,
                            surface: std::sync::Arc::new(surface),
                        },
                    );
                }
            }
        }
        let selection = TerminalProviderSelection {
            target: FixedImageOperation::TARGET.to_owned(),
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            schema_declaration: schema_decl_id,
            schema_application: service_id.1,
            provider_declaration: provider_decl_id,
            provider_identity: provider_identity_id,
            provider_application: None,
            provider_package: None,
            provider_custody:
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain,
        };
        if !elaboration
            .module
            .interfaces
            .provider_selections
            .contains(&selection)
        {
            elaboration
                .module
                .interfaces
                .provider_selections
                .push(selection);
        }
    }
    elaboration.module.identities = identities.build();
}

/// Attaches Build-selected `TerminalServiceSchema`, `TerminalProviderSelection`,
/// custom `CallingPolicyRequest`s, and Stage 06 `StaticConformanceQuestion` rows
/// to a side-table [`Elaboration`].
pub fn attach_side_table_provider_selections(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
) -> Result<(), &'static str> {
    attach_provider_contracts(elaboration, selections)?;
    attach_provider_policies(elaboration, selections, &[])
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CheckedNumericImplementation {
    requirement: u32,
    implementation: u32,
    expected: language_core::float_operations::CheckedFloatMachine,
}

fn queue_checked_numeric(
    context: &SideTableContext<'_>,
    elaboration: &mut Elaboration,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<(), &'static str> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use terminal_check_tables::contracts::{
        StaticConformanceQuestion, StaticImplementation, StaticProviderCandidate,
    };
    for row in &context.checked_numeric {
        let Some(boundary_id) = context.boundary_for_symbol(row.requirement) else {
            continue;
        };
        let Some(implementation) = context.machine_for_symbol(row.implementation) else {
            return Err("checked numeric operation has no lowered implementation");
        };
        let boundary = elaboration
            .module
            .boundary_machine(boundary_id)
            .ok_or("numeric boundary disappeared")?;
        let meaning = boundary
            .numeric_intrinsic
            .ok_or("numeric operation has no checked meaning")?;
        let operation = terminal_semantics::numeric_primitives::float_declaration(meaning)?;
        let (required, envelope) = provider_contract(elaboration, boundary_id)?;
        let revision = row
            .expected
            .file
            .core_revision_digest()
            .ok_or("numeric implementation has no Core revision")?;
        let owner = identities.intern(&compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, revision),
                atom(Label::Path, row.expected.machine),
            ],
        ));
        let declaration = elaboration
            .module
            .machines
            .iter_mut()
            .find(|machine| machine.id == implementation)
            .and_then(|machine| machine.declaration.as_mut())
            .ok_or("checked numeric machine has no declaration")?;
        declaration.machine = terminal_psi::NominalDeclarationIdentity::new(owner);
        let callable = identities
            .text(declaration.callable)
            .ok_or("checked numeric machine has no callable identity")?;
        elaboration
            .supplied
            .push(terminal_check_tables::program::SuppliedRequirement {
                provider: symbols::SymbolHandle::from_parts(row.implementation, 1),
                requirement: symbols::SymbolHandle::from_parts(row.requirement, 1),
                machine: implementation,
                numeric: Some(row.expected),
            });
        elaboration
            .static_conformances
            .push(StaticConformanceQuestion {
                declaration: symbols::SymbolHandle::from_parts(row.implementation, 1),
                requirement: symbols::SymbolHandle::from_parts(row.requirement, 1),
                application: operation.owner_name.to_owned(),
                implementation: StaticImplementation::Machine(implementation),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: terminal_psi::NominalDeclarationIdentity::new(owner),
                    provider_identity: row.expected.machine.to_owned(),
                    source_requirement: operation.name.to_owned(),
                    source_candidate: callable.to_owned(),
                    package: None,
                }),
            });
    }
    Ok(())
}

fn provider_contract(
    elaboration: &Elaboration,
    boundary_id: semantic_vocabulary::BoundaryMachineId,
) -> Result<
    (
        terminal_check_tables::contracts::CallableHeader,
        terminal_check_tables::contracts::StaticCallableEnvelope,
    ),
    &'static str,
> {
    let boundary = elaboration
        .module
        .boundary_machine(boundary_id)
        .ok_or("provider method lost its lowered boundary")?;
    let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
        .scalar_parameters
        .iter()
        .enumerate()
        .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
            id: semantic_vocabulary::ValueId::new((index as u64) + 1).expect("nonzero value id"),
            scalar_type,
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        })
        .collect();
    let result = match &boundary.result {
        terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
        terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
            terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                    .expect("nonzero result value id"),
                scalar_type: qualified_scalar.scalar_type,
                qualifications: qualified_scalar.qualifications,
            })
        }
        terminal_psi::BoundaryMachineResult::Structural(structural) => {
            terminal_psi::TerminalMachineResult::Structural(
                terminal_psi::StructuralResultDeclaration {
                    place: semantic_vocabulary::PlaceId::new(
                        (boundary.structural_parameters.len() as u64) + 1,
                    )
                    .expect("nonzero result place id"),
                    structural_type: structural.structural_type,
                    multiplicity: structural.multiplicity,
                    qualifications: structural.qualifications.clone(),
                    projected_qualifications: structural.projected_qualifications.clone(),
                    reference_sources: Vec::new(),
                },
            )
        }
    };
    let mut ensures: Vec<terminal_psi::ContractClause> = boundary
        .scalar_ensures
        .iter()
        .enumerate()
        .map(|(index, proposition)| terminal_psi::ContractClause {
            obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                .expect("nonzero obligation id"),
            proposition: proposition.clone(),
        })
        .collect();
    for guarantee in &boundary.content_guarantees {
        if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
            let next_id = (ensures.len() as u64) + 1;
            ensures.push(terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new(next_id)
                    .expect("nonzero obligation id"),
                proposition: semantic_vocabulary::Proposition::ContentConservation(
                    conservation.conservation.clone(),
                ),
            });
        }
    }
    let proof = terminal_psi::MachineContract {
        id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
        declaration: None,
        selected_application: None,
        parameters: scalar_parameters.clone(),
        parameter_order: boundary.parameter_order.clone(),
        structural_parameters: boundary.structural_parameters.clone(),
        result: result.clone(),
        result_lifetimes: None,
        entry_claims: Vec::new(),
        declared_service_reach: None,
        declared_synchronous_entries: None,
        declared_crash_routes: None,
        declared_suspension: None,
        declared_blocking: None,
        declared_must_suspend: false,
        declared_must_block: false,
        declared_must_crash: false,
        published_may_suspend: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_suspend),
        published_may_block: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_block),
        closed_reach_application: None,
        published_service_ceiling: boundary.published_service_ceiling.clone(),
        published_synchronous_entries: boundary.published_synchronous_entries.clone(),
        published_writes: None,
        termination: if boundary.unconditional_termination {
            semantic_vocabulary::Termination::Terminates
        } else {
            semantic_vocabulary::Termination::NoGuarantee
        },
        content_entry_claims: Vec::new(),
        crash_routes: boundary.crash_routes.clone(),
        erased_scalar_formals: Vec::new(),
        erased_proof_formals: Vec::new(),
        membership_requires: boundary.membership_requires.clone(),
        membership_ensures: boundary.membership_ensures.clone(),
        termination_premises: Vec::new(),
        requires: boundary.scalar_requires.clone(),
        source_checked_requires: Vec::new(),
        ensures,
        outcome_specific_ensures: Vec::new(),
    };
    let required = terminal_check_tables::contracts::CallableHeader {
        scalar_parameters,
        parameter_order: boundary.parameter_order.clone(),
        structural_parameters: boundary.structural_parameters.clone(),
        result,
        proof,
        crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
    };
    let invocations = elaboration
        .module
        .execution
        .callables
        .boundary_envelope(boundary_id)
        .map(|envelope| envelope.invocations.clone())
        .unwrap_or_else(|| {
            boundary
                .published_synchronous_entries
                .iter()
                .copied()
                .map(terminal_psi::TerminalCallableInvocation::Service)
                .collect()
        });
    let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
        service_reach: terminal_check_tables::contracts::StaticServiceCeiling::Closed(
            boundary.published_service_ceiling.clone(),
        ),
        invocations,
        suspends: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_suspend),
        blocks: boundary
            .declaration
            .as_ref()
            .is_some_and(|decl| decl.source.published_may_block),
        termination: if boundary.unconditional_termination {
            terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        },
    };
    Ok((required, envelope))
}

fn attach_provider_contracts(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
) -> Result<(), &'static str> {
    if selections.is_empty() {
        return Ok(());
    }
    let boundary_memberships: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Vec<service_surface::ServiceDomainMembership>,
    )> = elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            !boundary.membership_requires.is_empty() || !boundary.membership_ensures.is_empty()
        })
        .filter_map(|boundary| {
            terminal_semantics::service_memberships(&elaboration.module, boundary)
                .ok()
                .map(|memberships| (boundary.id, memberships))
        })
        .collect();
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();

    // Repeated target selections of one conformance share a declaration.
    // Different modules can also give distinct conformances the same name.
    let mut providers: Vec<_> = selections
        .iter()
        .map(|selection| (selection.provider_name, selection.conformance_symbol_id))
        .collect();
    providers.sort_unstable();
    providers.dedup();
    for selection in selections {
        if selection.schema_name.is_empty()
            || selection.provider_name.is_empty()
            || selection.methods.is_empty()
        {
            continue;
        }
        if selection.selected && selection.target_name.is_empty() {
            continue;
        }
        let (
            owning_service_text,
            schema_application_text,
            schema_application,
            existing_by_application,
            schema_declaration,
        ) = resolve_selection_schema_identities(elaboration, &mut identities, selection);
        let needs_schema = match existing_by_application {
            Some(index) => elaboration.module.interfaces.service_schemas[index]
                .surface
                .methods
                .is_empty(),
            None => !elaboration
                .module
                .interfaces
                .service_schemas
                .iter()
                .any(|row| {
                    row.declaration == schema_declaration && row.application == schema_application
                }),
        };
        if (selection.selected || selection.exported) && needs_schema {
            let mut surface = service_surface::ServiceSurface::default();
            let trait_name = surface.identities.intern(selection.schema_name);
            surface.trait_name = trait_name;
            surface.trait_package_identity = selection.package;
            for method in selection.methods {
                let req_id = surface.identities.intern(method.requirement_name);
                if surface
                    .methods
                    .iter()
                    .any(|method| method.requirement_identity == req_id)
                {
                    continue;
                }
                let parameter_type_identities: Vec<_> = method
                    .parameter_types
                    .iter()
                    .map(|param| surface.identities.intern(param))
                    .collect();
                let declared_type_signature =
                    declared_service_signature(method.parameter_types, method.result_type)?;
                let result_type_identity = method
                    .result_type
                    .map(|name| surface.identities.intern(name))
                    .unwrap_or_default();
                let matched_boundary = match method.boundary_id {
                    Some(target_boundary_id) => elaboration
                        .module
                        .interfaces
                        .boundary_machines
                        .iter()
                        .find(|row| row.id == target_boundary_id),
                    None => elaboration
                        .module
                        .interfaces
                        .boundary_machines
                        .iter()
                        .find(|row| identities.text(row.identity) == Some(method.requirement_name)),
                };
                if matched_boundary.is_none()
                    && selection.methods.iter().any(|m| m.boundary_id.is_some())
                {
                    continue;
                }
                let domain_memberships = matched_boundary
                    .and_then(|boundary| {
                        boundary_memberships
                            .iter()
                            .find(|(id, _)| *id == boundary.id)
                            .map(|(_, memberships)| memberships.clone())
                    })
                    .unwrap_or_default();
                let (
                    service_reach,
                    synchronous_invocations,
                    may_suspend,
                    may_block,
                    terminates_guarantee,
                    completion,
                ) = if let Some(boundary) = matched_boundary {
                    let resolve_service_name = |service_id: semantic_vocabulary::ServiceId| {
                        elaboration
                            .module
                            .service(service_id)
                            .and_then(|service| identities.text(service.identity))
                            .map(str::to_owned)
                    };
                    let mut reach: Vec<String> = boundary
                        .published_service_ceiling
                        .iter()
                        .copied()
                        .map(|service| {
                            resolve_service_name(service).ok_or("unknown service in provider reach")
                        })
                        .collect::<Result<_, _>>()?;
                    reach.sort_unstable();
                    let mut invokes = elaboration
                        .module
                        .execution
                        .callables
                        .boundary_envelope(boundary.id)
                        .ok_or("provider requirement has no callable envelope")?
                        .invocations
                        .iter()
                        .map(|entry| {
                            entry.try_map_service(|service| {
                                resolve_service_name(*service)
                                    .ok_or("unknown invoked service in provider requirement")
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    // Boundary envelopes are ordered by ServiceId, which need not match
                    // lexicographical service-identity order required by ServiceSurface.
                    invokes.sort_unstable();
                    invokes.dedup();
                    let suspends = boundary
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.source.published_may_suspend);
                    let blocks = boundary
                        .declaration
                        .as_ref()
                        .is_some_and(|decl| decl.source.published_may_block);
                    (
                        reach,
                        invokes,
                        suspends,
                        blocks,
                        boundary.unconditional_termination,
                        boundary.completion,
                    )
                } else {
                    (
                        Vec::new(),
                        Vec::new(),
                        false,
                        false,
                        false,
                        semantic_vocabulary::BoundaryCompletion::NormalReturn,
                    )
                };
                surface.methods.push(service_surface::ServiceMethod {
                    name: method.method_name.to_owned(),
                    requirement_owner: method.requirement_owner.to_owned(),
                    requirement_owner_package_identity: surface.trait_package_identity,
                    requirement_identity: req_id,
                    parameter_count: method.parameter_types.len(),
                    has_result: method.result_type.is_some(),
                    parameter_type_identities,
                    result_type_identity,
                    declared_type_signature,
                    domain_memberships,
                    service_reach,
                    synchronous_invocations,
                    may_suspend,
                    may_block,
                    terminates_guarantee,
                    completion,
                    ..Default::default()
                });
            }
            let mut surface = native_services::complete_receiver(surface)?;
            if let Some(root_app) = surface.receiver_applications.first_mut() {
                let receiver_app = owning_service_text
                    .as_deref()
                    .unwrap_or(&schema_application_text);
                root_app.application = surface.identities.intern(receiver_app);
            }
            if let Some(index) = existing_by_application {
                if elaboration.module.interfaces.service_schemas[index]
                    .surface
                    .trait_package_identity
                    .is_none()
                {
                    surface.trait_package_identity = None;
                    for method in &mut surface.methods {
                        method.requirement_owner_package_identity = None;
                    }
                    for row in &mut surface.receiver_applications {
                        row.trait_package_identity = None;
                    }
                }
                elaboration.module.interfaces.service_schemas[index].surface =
                    std::sync::Arc::new(surface);
            } else {
                elaboration.module.interfaces.service_schemas.push(
                    terminal_psi::TerminalServiceSchema {
                        declaration: schema_declaration,
                        application: schema_application,
                        surface: std::sync::Arc::new(surface),
                    },
                );
            }
        }

        let name = selection.provider_name;
        let first = providers.partition_point(|&(provider, _)| provider < name);
        let provider_declaration = if providers.get(first + 1).is_some_and(|row| row.0 == name) {
            identities.intern(&format!(
                "side_table::provider::{name}#{}",
                selection.conformance_symbol_id
            ))
        } else {
            identities.intern(&format!("side_table::provider::{name}"))
        };
        let provider_identity = identities.intern(selection.provider_name);
        if selection.selected
            && !elaboration
                .module
                .interfaces
                .provider_selections
                .iter()
                .any(|row| {
                    row.target == selection.target_name
                        && row.schema_declaration == schema_declaration
                        && row.schema_application == schema_application
                })
        {
            elaboration.module.interfaces.provider_selections.push(
                terminal_psi::TerminalProviderSelection {
                    target: selection.target_name.to_owned(),
                    composition_mode: selection.composition_mode,
                    schema_declaration,
                    schema_application,
                    provider_declaration,
                    provider_identity,
                    provider_application: selection
                        .provider_application
                        .map(|app| identities.intern(app)),
                    provider_package: selection.package,
                    provider_custody: selection.custody,
                },
            );
        }

        if selection.exported {
            let mut members = selection
                .methods
                .iter()
                .filter_map(|method| {
                    method
                        .boundary_id
                        .map(|boundary| terminal_psi::ProviderExportMember {
                            boundary,
                            machine: method.candidate_machine,
                        })
                })
                .collect::<Vec<_>>();
            members.sort_unstable();
            let existing = elaboration
                .module
                .interfaces
                .provider_exports
                .iter()
                .find(|row| {
                    row.schema_declaration == schema_declaration
                        && row.schema_application == schema_application
                });
            if let Some(existing) = existing {
                if existing.provider_declaration != provider_declaration
                    || existing.provider_identity != provider_identity
                    || existing.members != members
                {
                    return Err("conflicting exported providers for one closed schema");
                }
            } else {
                elaboration.module.interfaces.provider_exports.push(
                    terminal_psi::TerminalProviderExport {
                        schema_declaration,
                        schema_application,
                        provider_declaration,
                        provider_identity,
                        members,
                    },
                );
                elaboration
                    .module
                    .interfaces
                    .provider_exports
                    .sort_unstable_by_key(|row| (row.schema_declaration, row.schema_application));
            }
        }

        for method in selection.methods {
            let boundary_id = if let Some(boundary_id) = method.boundary_id {
                if selection.selected
                    && let Some(entry) = method.physical_entry
                {
                    let req_identity = identities.intern(&entry.requirement);
                    if let Some(boundary) = elaboration
                        .module
                        .interfaces
                        .boundary_machines
                        .iter_mut()
                        .find(|row| row.id == boundary_id)
                    {
                        boundary.identity = req_identity;
                        if let Some(decl) = boundary.declaration.as_mut() {
                            decl.source.callable = req_identity;
                            decl.source.semantic_declaration = req_identity;
                        }
                    }
                }
                boundary_id
            } else if selection.selected
                && let Some(entry) = method.physical_entry
            {
                let Some(candidate_tm) = elaboration
                    .module
                    .machines
                    .iter()
                    .find(|m| m.id == method.candidate_machine)
                    .cloned()
                else {
                    continue;
                };
                let service_identity = identities.intern(selection.schema_name);
                let owning_service =
                    if let Some(existing) = elaboration
                        .module
                        .interfaces
                        .services
                        .iter()
                        .find(|row| row.identity == service_identity)
                    {
                        existing.id
                    } else {
                        let next_svc = semantic_vocabulary::ServiceId::new(
                            (elaboration.module.interfaces.services.len() as u64) + 1,
                        )
                        .expect("nonzero service id");
                        elaboration.module.interfaces.services.push(
                            terminal_psi::ServiceDeclaration {
                                id: next_svc,
                                identity: service_identity,
                                parents: Vec::new(),
                            },
                        );
                        next_svc
                    };
                let next_boundary_raw = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .map(|row| row.id.get())
                    .max()
                    .unwrap_or(0)
                    + 1;
                let synth_id = semantic_vocabulary::BoundaryMachineId::new(next_boundary_raw)
                    .expect("nonzero boundary id");
                let req_identity = identities.intern(&entry.requirement);
                let owner_identity = identities.intern(selection.schema_name);
                let scalar_parameters: Vec<_> = candidate_tm
                    .parameters
                    .iter()
                    .map(|p| p.scalar_type)
                    .collect();
                let result = match &candidate_tm.result {
                    terminal_psi::TerminalMachineResult::Unit => {
                        terminal_psi::BoundaryMachineResult::Unit
                    }
                    terminal_psi::TerminalMachineResult::Scalar(value) => {
                        terminal_psi::BoundaryMachineResult::Scalar(
                            semantic_vocabulary::QualifiedScalarType {
                                scalar_type: value.scalar_type,
                                qualifications: value.qualifications,
                            },
                        )
                    }
                    terminal_psi::TerminalMachineResult::Structural(value) => {
                        let multiplicity = elaboration
                            .module
                            .structural_type(value.structural_type)
                            .map(|ty| ty.multiplicity)
                            .unwrap_or(terminal_psi::StructuralMultiplicity::Affine);
                        terminal_psi::BoundaryMachineResult::Structural(
                            terminal_psi::BoundaryStructuralResultDeclaration {
                                structural_type: value.structural_type,
                                multiplicity,
                                qualifications: value.qualifications.clone(),
                                projected_qualifications: value.projected_qualifications.clone(),
                            },
                        )
                    }
                };
                let declaration = candidate_tm.declaration.as_ref().map(|checked| {
                    let mut source = checked.clone();
                    source.machine = terminal_psi::NominalDeclarationIdentity::new(owner_identity);
                    source.state = terminal_psi::NominalDeclarationIdentity::new(req_identity);
                    source.callable = req_identity;
                    source.semantic_declaration = req_identity;
                    let service_declaration = source.contract;
                    terminal_psi::CheckedBoundaryCallable {
                        service_declaration,
                        execution: terminal_psi::CheckedBoundaryExecution::Provider,
                        method_arguments: Vec::new(),
                        source,
                    }
                });
                let requires = terminal_psi::StructuralDomainRequirement::declared_roots(
                    &candidate_tm.structural_parameters,
                );
                let candidate_envelope = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelope(method.candidate_machine)
                    .cloned()
                    .unwrap_or(terminal_psi::TerminalCallableEnvelope {
                        service_reach: Vec::new(),
                        invocations: Vec::new(),
                        suspends: candidate_tm.published_may_suspend,
                        blocks: candidate_tm.published_may_block,
                        termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                    });
                let service_reach = candidate_envelope.service_reach.clone();
                let sync_entries: Vec<_> = candidate_envelope
                    .invocations
                    .iter()
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Service(svc) => Some(*svc),
                        _ => None,
                    })
                    .collect();
                let unconditional_termination = matches!(
                    candidate_envelope.termination,
                    terminal_psi::TerminalCallableTermination::Terminates { ref premises }
                        if premises.is_empty()
                );
                elaboration.module.interfaces.boundary_machines.push(
                    terminal_psi::BoundaryMachineDeclaration {
                        id: synth_id,
                        owner: terminal_psi::NominalDeclarationIdentity::new(owner_identity),
                        identity: req_identity,
                        owning_service: Some(owning_service),
                        kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
                        role: terminal_psi::BoundaryDeclarationRole::Callable,
                        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
                        attachment: None,
                        numeric_intrinsic: None,
                        parameter_order: candidate_tm.parameter_order.clone(),
                        scalar_parameters,
                        structural_parameters: candidate_tm.structural_parameters.clone(),
                        requires: requires.collect(),
                        normal_qualifications: Vec::new(),
                        scalar_requires: Vec::new(),
                        scalar_ensures: Vec::new(),
                        scalar_domain_requirements: Vec::new(),
                        membership_requires: Vec::new(),
                        membership_ensures: Vec::new(),
                        reference_outputs: Vec::new(),
                        program_local_root_introductions: Vec::new(),
                        content_guarantees: Vec::new(),
                        result,
                        result_reference_regions: Vec::new(),
                        result_lifetimes: Some(Vec::new()),
                        service_reach_is_installation_bound: false,
                        fixed_service_reach: service_reach.clone(),
                        published_service_ceiling: service_reach,
                        published_synchronous_entries: sync_entries,
                        crash_routes: candidate_tm.crash_routes.clone(),
                        unconditional_termination,
                        declaration,
                    },
                );
                elaboration
                    .module
                    .execution
                    .callables
                    .boundary_envelopes
                    .push(Some(terminal_psi::TerminalBoundaryEnvelope {
                        boundary: synth_id,
                        envelope: candidate_envelope,
                    }));
                synth_id
            } else {
                // A declared method can be absent from the reachable Product.
                continue;
            };
            let already_queued = elaboration.static_conformances.iter().any(|question| {
                question.implementation
                    == terminal_check_tables::contracts::StaticImplementation::Machine(
                        method.candidate_machine,
                    )
                    && question.provider.as_ref().is_some_and(|provider| {
                        provider.boundary == boundary_id
                            && provider.declaration.identity() == provider_declaration
                    })
            });
            if already_queued {
                continue;
            }
            let (required, envelope) = provider_contract(elaboration, boundary_id)?;
            let declaration_handle =
                symbols::SymbolHandle::from_parts(selection.conformance_symbol_id.max(1), 1);
            let requirement_handle =
                symbols::SymbolHandle::from_parts(selection.trait_symbol_id.max(1), 1);
            elaboration.static_conformances.push(
                terminal_check_tables::contracts::StaticConformanceQuestion {
                    declaration: declaration_handle,
                    requirement: requirement_handle,
                    application: if method.requirement_owner == selection.schema_name {
                        schema_application_text.clone()
                    } else {
                        method.requirement_owner.to_owned()
                    },
                    implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                        method.candidate_machine,
                    ),
                    captured_scalars: Vec::new(),
                    required,
                    envelope,
                    provider: Some(terminal_check_tables::contracts::StaticProviderCandidate {
                        boundary: boundary_id,
                        declaration: terminal_psi::NominalDeclarationIdentity::new(
                            provider_declaration,
                        ),
                        provider_identity: selection.provider_name.to_owned(),
                        source_requirement: method.requirement_name.to_owned(),
                        // Specialized instances share a source declaration. Monomorphic
                        // adapters are identified by their checked callable header.
                        source_candidate: elaboration
                            .module
                            .machines
                            .iter()
                            .find(|m| m.id == method.candidate_machine)
                            .and_then(|m| m.declaration.as_ref())
                            .and_then(|decl| {
                                identities.text(if decl.specialization.is_some() {
                                    decl.machine.identity()
                                } else {
                                    decl.callable
                                })
                            })
                            .map(str::to_owned)
                            .unwrap_or_else(|| {
                                format!("{}::{}", selection.provider_name, method.method_name)
                            }),
                        package: selection.package,
                    }),
                },
            );
        }
    }
    elaboration
        .module
        .interfaces
        .service_schemas
        .sort_unstable_by_key(|row| (row.declaration, row.application));
    elaboration.module.identities = identities.build();
    Ok(())
}

fn resolve_selection_schema_identities(
    elaboration: &Elaboration,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    selection: &SideTableProviderSelectionInput<'_>,
) -> (
    Option<String>,
    String,
    terminal_psi::TerminalIdentityIndex,
    Option<usize>,
    terminal_psi::TerminalIdentityIndex,
) {
    // Only inspect boundaries directly owned by this trait schema; inherited parent-trait
    // boundaries carry the parent's `owning_service` and must not overwrite a child schema's
    // application identity (otherwise selected `Calling<Policy>` requests diverge from the
    // child's `service_schema` and `provider_selection` application).
    let owning_service_text = selection
        .methods
        .iter()
        .filter(|method| method.requirement_owner == selection.schema_name)
        .find_map(|method| {
            let boundary_id = method.boundary_id?;
            let owning_service = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter()
                .find(|row| row.id == boundary_id)
                .and_then(|row| row.owning_service)?;
            elaboration
                .module
                .service(owning_service)
                .and_then(|service| identities.text(service.identity))
                .map(str::to_owned)
        });
    let schema_application_text = owning_service_text
        .as_deref()
        .or(selection.schema_application)
        .unwrap_or(selection.schema_name)
        .to_owned();
    let schema_application = identities.intern(&schema_application_text);
    let existing_by_application = elaboration
        .module
        .interfaces
        .service_schemas
        .iter()
        .position(|row| {
            row.application == schema_application
                && row.surface.identity_text(row.surface.trait_name) == selection.schema_name
        });
    let schema_declaration = existing_by_application
        .map(|index| elaboration.module.interfaces.service_schemas[index].declaration)
        .unwrap_or_else(|| identities.intern(selection.schema_name));
    (
        owning_service_text,
        schema_application_text,
        schema_application,
        existing_by_application,
        schema_declaration,
    )
}

fn attach_provider_policies(
    elaboration: &mut Elaboration,
    selections: &[SideTableProviderSelectionInput<'_>],
    native_boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> Result<(), &'static str> {
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut updated_calling = false;
    // Attach selected custom calling policies before default ABI fallbacks so an unselected
    // conformance appearing earlier in `selections` cannot pre-populate a default-eligible ABI
    // on a shared inherited boundary.
    for selection in selections {
        if selection.selected
            && let Some(policy_machine) = selection.calling_policy
        {
            let (_, schema_application_text, schema_application, _, _) =
                resolve_selection_schema_identities(elaboration, &mut identities, selection);
            let schema_declaration = identities.intern(selection.schema_name);
            let policy = terminal_psi::TargetMachineCallable::Machine(policy_machine);
            let policy_declaration = elaboration
                .module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(policy)
                .ok_or("calling policy lost its plan proof declaration")?;
            let mut signature_ids = Vec::new();
            for method in selection.methods {
                let Some(boundary_id) = method.boundary_id else {
                    continue;
                };
                if let Some(existing) = elaboration
                    .module
                    .interfaces
                    .calling_signatures
                    .iter()
                    .find(|row| row.boundary == boundary_id)
                {
                    if let Ok(abi_id) = existing.application
                        && !signature_ids.contains(&abi_id)
                    {
                        signature_ids.push(abi_id);
                    }
                    continue;
                }
                let abi_id = semantic_vocabulary::CallingSignatureId::for_application(
                    method.requirement_name,
                    &schema_application_text,
                    std::iter::empty::<(u32, semantic_vocabulary::CallingOperandKind, &str)>(),
                );
                if !elaboration
                    .module
                    .interfaces
                    .calling_abi_signatures
                    .iter()
                    .any(|row| row.id == abi_id)
                {
                    let boundary_decl = elaboration
                        .module
                        .boundary_machine(boundary_id)
                        .ok_or("calling policy method lost its lowered boundary")?
                        .clone();
                    let abi_storage = native_services::build_calling_abi_storage_from_boundary(
                        &mut elaboration.module,
                        &mut identities,
                        &boundary_decl,
                    )?;
                    let requirement_identity = identities.intern(method.requirement_name);
                    elaboration.module.interfaces.calling_abi_signatures.push(
                        terminal_psi::CallingAbiDeclaration {
                            id: abi_id,
                            requirement_identity,
                            declaring_application: schema_application,
                            operands: Vec::new(),
                            formals: Vec::new(),
                            default_eligible: false,
                            physical_owner: Ok(
                                semantic_vocabulary::CallingDeclarationOwner::TopLevelRequirement,
                            ),
                            storage: Ok(abi_storage),
                        },
                    );
                }
                elaboration.module.interfaces.calling_signatures.push(
                    terminal_psi::CallingSignatureDeclaration {
                        boundary: boundary_id,
                        application: Ok(abi_id),
                    },
                );
                signature_ids.push(abi_id);
                updated_calling = true;
            }
            if !signature_ids.is_empty()
                && !elaboration
                    .calling_policy_requests
                    .iter()
                    .any(|row| row.request.declaration.as_ref().ok() == Some(&schema_declaration))
            {
                signature_ids.sort_unstable();
                signature_ids.dedup();
                elaboration.calling_policy_requests.push(
                    terminal_check_tables::program::LoweredCallingPolicyRequest {
                        origin: selection.calling_origin.clone(),
                        request: terminal_psi::CallingPolicyRequest {
                            declaration: Ok(schema_declaration),
                            display_name: selection.schema_name.to_owned(),
                            instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                                declaring_application: schema_application,
                                policy_declaration: Ok(policy_declaration),
                                policy: Ok(policy),
                                signatures: Ok(signature_ids),
                            }]),
                        },
                    },
                );
            }
        }
    }
    for selection in selections {
        if (!selection.selected
            || selection.exported
            || selection.package.is_some()
            || selection.composition_mode
                == semantic_vocabulary::source_selections::CompositionMode::Independent)
            && selection.calling_policy.is_none()
        {
            // Native publication owns its complete ABI, including static operands
            // and callback binders. Only other boundaries need the fallback.
            for method in selection.methods {
                let Some(boundary) = method
                    .boundary_id
                    .filter(|boundary| !native_boundaries.contains(boundary))
                else {
                    continue;
                };
                let owner = method
                    .physical_entry
                    .filter(|_| selection.selected)
                    .map_or_else(
                        || {
                            selection
                                .schema_application
                                .unwrap_or(selection.schema_name)
                        },
                        |entry| entry.owner.as_str(),
                    );
                native_services::ensure_default_calling_abi(
                    &mut elaboration.module,
                    &mut identities,
                    boundary,
                    owner,
                    &mut updated_calling,
                )?;
            }
        }
    }
    if updated_calling {
        elaboration
            .module
            .interfaces
            .calling_abi_signatures
            .sort_unstable_by_key(|row| row.id);
        elaboration
            .module
            .interfaces
            .calling_signatures
            .sort_unstable_by_key(|row| row.boundary);
    }
    elaboration.module.identities = identities.build();
    Ok(())
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside explicitly seeded extra root
/// symbols (such as target entry calling-policy conformance machines), returning
/// the `(symbol_id, MachineId)` mapping for every lowered extra root.
pub fn lower_from_side_tables_with_extra_roots(
    input: SideTableLoweringInput<'_>,
    extra_root_symbols: &[u32],
    address_type: IntegerType,
) -> Checked<(Elaboration, Vec<(u32, MachineId)>)> {
    let (elaboration, _, _, extra_roots, ..) = lower_from_side_tables_internal(
        input,
        None,
        SideTableTarget {
            address_type,
            ..Default::default()
        },
        extra_root_symbols,
        &[],
        &[],
        &[],
        &[],
        terminal_codec::TerminalPublication::Portable,
        None,
        EntryScope::PrimaryFile,
    )?;
    Ok((elaboration, extra_roots.into_machines()))
}

/// A plan and the helper machines it invokes may come from different packages.
/// Keep their declaration origins until the proof scope has been published.
pub struct SideTableLoweredRoots {
    private_helpers: Vec<MachineId>, // Private non-conformance machines transferred to `Elaboration` during package review.
    indexed_helpers: Vec<IndexedHelper>, // Private generic/indexed helpers and conformances tracked for review coverage.
    erased_private_machines: Vec<u32>,   // Private machines erased before body emission.
    specializations: Vec<Option<MachineId>>, // Indexed by `SpecId::zero_based_index()` -> lowered `MachineId`.
    service_aliases: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        semantic_vocabulary::ServiceId,
    )>, // Duplicate toolchain marker symbols aliased to the canonical `ServiceId`.
    service_owners: Vec<Option<symbol_resolved_trees::side_table::SymbolId>>, // 0-based table aligned with 1-based `ServiceId`s; `None` for intrinsic/unresolved services.
    machines: Vec<(u32, MachineId)>, // `(symbol_id, MachineId)` for explicitly seeded extra root symbols.
    policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )>, // `(owner_trait_symbol, MachineId)` for planned calling-policy conformances.
    machine_sources: arena::IdTable<MachineId, Option<source_text::SourceId>>, // 1:1 with `MachineId`; populated whenever sources, extra roots, or policies exist.
    boundary_sources: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        source_text::SourceId,
    )>, // Source file of each lowered boundary requirement signature.
    specialized_boundary_operands: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        Vec<(semantic_vocabulary::CallingOperandKind, String)>,
    )>, // Concrete calling-ABI operands for specialized boundary methods.
    native_callbacks: Vec<context::LoweredNativeCallback>, // Direct native callbacks bound at specialized registrar boundary methods.
    specialized_boundary_methods: Vec<context::SpecializedBoundaryMethod>, // Lowered specialized generic boundary method instances.
}

/// A private helper with erased indexed arguments is internal to the checked
/// implementation. Review every closed instance, including those reached only
/// through calls. An unused template has no executable instance.
pub struct IndexedHelper {
    pub symbol: u32, // Stage 02 symbol ID of the helper machine or conformance item.
    pub instances: Vec<MachineId>, // All lowered `MachineId`s instantiated from this item.
    pub member_instances: Vec<(usize, MachineId)>, // `(member_index, MachineId)` for entry states of conformance members; empty for plain machines.
}

fn indexed_helpers(context: &SideTableContext<'_>) -> Vec<IndexedHelper> {
    let mut helpers = Vec::new();
    if context.sources.is_none() {
        return helpers;
    }
    let syntax = context.syntax;
    for &handle in syntax.root_item_handles() {
        match syntax.root_item(handle) {
            syntax_trees::item::Item::Machine(machine) => {
                if machine.is_public || machine.boundary || machine.bodyless {
                    continue;
                }
                let has_erased_indexed_parameter = !context.indexed.records.is_empty()
                    && matches!(
                        syntax.items.state_handles(machine.states),
                        [state] if syntax
                            .items
                            .state_parameters(syntax.items.state(*state).parameters)
                            .iter()
                            .any(|&parameter| {
                                let formal = syntax.items.state_parameter(parameter);
                                formal.relevance == language_core::BindingRelevance::Erased
                                    && indexed::family(context, formal.type_reference).is_some()
                            })
                    );
                if machine.type_parameters.is_empty() && !has_erased_indexed_parameter {
                    continue;
                }
                let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
                    continue;
                };
                let instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| plan.source == context::MachineSource::Item(handle))
                    .map(|plan| plan.machine_id)
                    .collect();
                // Stage 04 can register an open declaration or a compile-time-folded
                // specialization (e.g. a generic helper called only in a `const`
                // initializer) with no lowered runtime body. Only require a body when
                // the declaration is monomorphic or a closed specialization is still
                // demanded by a lowered machine or initializer callback.
                let has_demanded_closed_spec = !machine.type_parameters.is_empty()
                    && context
                        .prepared
                        .specs
                        .iter()
                        .enumerate()
                        .any(|(slot, spec)| {
                            if spec.declaration_symbol_id != symbol.raw()
                                || spec.type_args.is_empty()
                            {
                                return false;
                            }
                            let target_spec =
                                prepared_source::side_table::SpecId::from_zero_based(slot);
                            context.prepared.closed_calls.iter().any(|call| {
                                call.target
                                    == prepared_source::side_table::PreparedCallTarget::Machine {
                                        spec_id: target_spec,
                                    }
                                    && context.machine_for_spec(call.caller_spec).is_some()
                            }) || context.prepared.initializer_callbacks.iter().any(
                                |&(callee, _, callback)| {
                                    callback == target_spec
                                        && context.machine_for_spec(callee).is_some()
                                },
                            )
                        });
                if instances.is_empty()
                    && (machine.type_parameters.is_empty() || has_demanded_closed_spec)
                {
                    continue;
                }
                helpers.push(IndexedHelper {
                    symbol: symbol.raw(),
                    instances,
                    member_instances: Vec::new(),
                });
            }
            syntax_trees::item::Item::Conformance(_) => {
                let Some(symbol) = context.resolved.item_symbol(context.dense_index, handle) else {
                    continue;
                };
                let instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter(|plan| {
                        matches!(
                            plan.source,
                            context::MachineSource::ConformanceMember {
                                conformance_item,
                                ..
                            } | context::MachineSource::TraitDefault {
                                conformance_item,
                                ..
                            } if conformance_item == handle
                        )
                    })
                    .map(|plan| plan.machine_id)
                    .collect();
                let member_instances: Vec<_> = context
                    .machine_plans
                    .iter()
                    .filter_map(|plan| match plan.source {
                        context::MachineSource::ConformanceMember {
                            conformance_item,
                            member_index,
                        } if conformance_item == handle && plan.state_index == 0 => {
                            Some((member_index, plan.machine_id))
                        }
                        _ => None,
                    })
                    .collect();
                helpers.push(IndexedHelper {
                    symbol: symbol.raw(),
                    instances,
                    member_instances,
                });
            }
            _ => {}
        }
    }
    helpers
}

impl SideTableLoweredRoots {
    /// The implicit free machine anchors lowering diagnostics only. Review
    /// checks all declarations without installing an executable entry.
    pub fn prepare_inventory(&mut self, elaboration: &mut Elaboration) {
        elaboration.purpose = terminal_check_tables::program::PublicationPurpose::PackageReview;
        elaboration.clear_program_entry();
        elaboration.private_helpers = std::mem::take(&mut self.private_helpers);
    }

    /// A generic adapter has one entry per concrete test in the same module.
    pub fn machine_for_spec(&self, spec: SpecId) -> Option<MachineId> {
        self.specializations
            .get(spec.zero_based_index())
            .copied()
            .flatten()
    }

    pub fn service_owners(&self) -> &[Option<symbol_resolved_trees::side_table::SymbolId>] {
        &self.service_owners
    }

    pub fn service_for_symbol(
        &self,
        owner: symbol_resolved_trees::side_table::SymbolId,
    ) -> Option<semantic_vocabulary::ServiceId> {
        if let Some((_, id)) = self
            .service_aliases
            .iter()
            .find(|(alias, _)| *alias == owner)
        {
            return Some(*id);
        }
        let index = self
            .service_owners
            .iter()
            .position(|candidate| *candidate == Some(owner))?;
        semantic_vocabulary::ServiceId::new(index as u64 + 1)
    }

    pub(super) fn specialized_boundary_operands(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&[(semantic_vocabulary::CallingOperandKind, String)]> {
        self.specialized_boundary_operands
            .iter()
            .find_map(|(id, operands)| (*id == boundary).then_some(operands.as_slice()))
    }

    pub(super) fn native_callbacks(&self) -> &[context::LoweredNativeCallback] {
        &self.native_callbacks
    }

    pub(super) fn native_callbacks_for_registrar(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Vec<&context::LoweredNativeCallback> {
        self.native_callbacks
            .iter()
            .filter(|callback| callback.registrar_boundary == boundary)
            .collect()
    }

    /// Once proof scopes have their source identities, consumers that only
    /// need declaration-to-body bindings can release the source table.
    pub fn into_machines(self) -> Vec<(u32, MachineId)> {
        self.machines
    }

    pub fn into_review_bindings(
        self,
    ) -> (
        Vec<(u32, MachineId)>,
        Vec<IndexedHelper>,
        Vec<u32>,
        Vec<Option<u32>>,
    ) {
        let service_owners = self
            .service_owners
            .into_iter()
            .map(|owner| owner.map(|symbol| symbol.raw()))
            .collect();
        (
            self.machines,
            self.indexed_helpers,
            self.erased_private_machines,
            service_owners,
        )
    }

    pub fn machine_for_symbol(&self, symbol: u32) -> Option<MachineId> {
        let mut targets = self
            .machines
            .iter()
            .filter_map(|&(candidate, machine)| (candidate == symbol).then_some(machine));
        let selected = targets.next()?;
        targets.all(|other| other == selected).then_some(selected)
    }

    fn application_ordinal(
        &self,
        requirement: BoundaryRequirement,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<usize> {
        let index = self
            .specialized_boundary_methods
            .iter()
            .position(|row| row.boundary_id == boundary)?;
        self.specialized_boundary_methods[..index]
            .iter()
            .any(|row| row.requirement == requirement)
            .then_some(index + 1)
    }

    pub fn policy_machine_for_trait(&self, owner_trait_symbol: u32) -> Option<MachineId> {
        self.policy_machines
            .iter()
            .find_map(|&(owner, machine, _)| (owner == owner_trait_symbol).then_some(machine))
    }

    pub fn boundary_source(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<source_text::SourceId> {
        self.boundary_sources
            .iter()
            .find_map(|&(id, source)| (id == boundary).then_some(source))
    }
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside explicitly seeded extra root
/// symbols and Build-selected provider conformances. Resolve the selected
/// methods before storage planning and retain the lowered requirements for native services.
/// Keep the proof signature with its elaboration until Stage 06 judges the compilation.
pub fn lower_from_side_tables_with_extra_roots_and_conformances(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    target: SideTableTarget<'_>,
) -> Checked<(
    Elaboration,
    MathematicalSignature,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
)> {
    let (elaboration, mathematics, extra_roots, requirements, _) =
        lower_from_side_tables_with_extra_roots_conformances_and_calls(
            input,
            sources,
            extra_root_symbols,
            provider_conformance_symbols,
            calling_policy_specs,
            prepared_provider_selections,
            &[],
            target,
        )?;
    Ok((elaboration, mathematics, extra_roots, requirements))
}

pub fn lower_from_side_tables_with_extra_roots_conformances_and_calls(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    closed_native_specializations: &[ClosedNativeSpecialization],
    target: SideTableTarget<'_>,
) -> Checked<(
    Elaboration,
    MathematicalSignature,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
    Vec<SideTableCallSite>,
)> {
    let mut mathematics = MathematicalSignature::default();
    let has_user_build_source = sources.files().any(|file| {
        file.origin == source_admission::SourceOrigin::User
            && input.resolved.build_sources.contains(&file.source_id)
    });
    let scope = if !has_user_build_source {
        EntryScope::PrimaryFile
    } else {
        input.entry_scope()
    };
    let (elaboration, calls, _, extra_roots, requirements) = lower_from_side_tables_internal(
        input,
        Some(sources),
        target,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        closed_native_specializations,
        terminal_codec::TerminalPublication::Portable,
        Some(&mut mathematics),
        scope,
    )?;
    Ok((elaboration, mathematics, extra_roots, requirements, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]).
pub fn lower_from_side_tables(input: SideTableLoweringInput<'_>) -> Checked<Elaboration> {
    let (elaboration, _) = lower_from_side_tables_with_calls(input)?;
    Ok(elaboration)
}

/// Lowers a single compile-time entry specialization rooted strictly at
/// `input.entry_specialization` without seeding uncalled peer machines in the
/// primary source file.
pub fn lower_from_side_tables_entry_only(
    input: SideTableLoweringInput<'_>,
) -> Checked<Elaboration> {
    lower_invocation(input, EntryScope::Specialization, &[])
}

pub fn lower_from_side_tables_entry_only_with_providers(
    input: SideTableLoweringInput<'_>,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    lower_invocation_with_providers(
        input,
        EntryScope::Specialization,
        &[],
        provider_conformance_symbols,
        prepared_provider_selections,
    )
}

/// Check the initializer as a caller. Entering the helper directly would
/// assume its preconditions instead of proving them for the authored arguments.
pub fn lower_from_side_tables_initializer(
    input: SideTableLoweringInput<'_>,
    item: syntax_trees::item::ItemHandle,
) -> Checked<Elaboration> {
    lower_from_side_tables_initializer_with_providers(input, item, &[], &[])
}

pub fn lower_from_side_tables_initializer_with_providers(
    input: SideTableLoweringInput<'_>,
    item: syntax_trees::item::ItemHandle,
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    let entry = MachineId::new(1).expect("entry machine id");
    let symbol = input
        .resolved
        .item_symbol(input.dense_index, item)
        .ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("missing constant symbol"),
            )
        })?;
    let mut roots = Vec::new();
    for target in input.prepared.initializer_callees(symbol.raw()) {
        let declaration = input.prepared.specialization(target).ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("missing initializer specialization"),
            )
        })?;
        roots.push(declaration.declaration_symbol_id);
    }
    // Even a call-free aggregate may have obligations (for example a
    // domain introduction). Root only its declaration, never an unrelated main.
    if roots.is_empty() {
        roots.push(symbol.raw());
    }
    lower_invocation_with_providers(
        input,
        EntryScope::Initializer(item),
        &roots,
        provider_conformance_symbols,
        prepared_provider_selections,
    )
}

enum EntryScope {
    PrimaryFile,
    Specialization,
    Initializer(syntax_trees::item::ItemHandle),
}

fn lower_invocation(
    input: SideTableLoweringInput<'_>,
    scope: EntryScope,
    roots: &[u32],
) -> Checked<Elaboration> {
    lower_invocation_with_providers(input, scope, roots, &[], &[])
}

fn lower_invocation_with_providers(
    input: SideTableLoweringInput<'_>,
    scope: EntryScope,
    roots: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    prepared_provider_selections: &[PreparedProviderSelection],
) -> Checked<Elaboration> {
    let (elaboration, ..) = lower_from_side_tables_internal(
        input,
        None,
        SideTableTarget::default(),
        roots,
        provider_conformance_symbols,
        &[],
        prepared_provider_selections,
        &[],
        terminal_codec::TerminalPublication::Portable,
        None,
        scope,
    )?;
    Ok(elaboration)
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) for an explicit [`terminal_codec::TerminalPublication`]
/// mode (e.g. [`terminal_codec::TerminalPublication::Invocation`] for Build stages).
pub fn lower_from_side_tables_with_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    let (elaboration, _, _) =
        lower_from_side_tables_with_metrics_and_publication(input, publication)?;
    Ok(elaboration)
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) with explicit provider selections and an
/// explicit [`terminal_codec::TerminalPublication`] mode (e.g. Build invocations with
/// interpreted provider overrides or defaults).
pub fn lower_from_side_tables_with_providers_and_publication(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    let scope = input.entry_scope();
    let (elaboration, ..) = lower_from_side_tables_internal(
        input,
        Some(sources),
        SideTableTarget::default(),
        &[],
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        &[],
        publication,
        None,
        scope,
    )?;
    Ok(elaboration)
}

pub fn lower_from_side_tables_with_providers_publication_and_calls(
    input: SideTableLoweringInput<'_>,
    sources: &source_symbol_table::source_inputs::SourceMap,
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    publication: terminal_codec::TerminalPublication,
) -> Checked<(Elaboration, Vec<SideTableCallSite>)> {
    let scope = input.entry_scope();
    let (elaboration, calls, ..) = lower_from_side_tables_internal(
        input,
        Some(sources),
        SideTableTarget::default(),
        &[],
        provider_conformance_symbols,
        calling_policy_specs,
        prepared_provider_selections,
        &[],
        publication,
        None,
        scope,
    )?;
    Ok((elaboration, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) alongside extracted source call-site metadata
/// `(machine, path, span)` for downstream Stage 07 dependency reach publication.
pub fn lower_from_side_tables_with_calls(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>)> {
    let (elaboration, calls, _) = lower_from_side_tables_with_metrics(input)?;
    Ok((elaboration, calls))
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]), returning extracted call-site metadata and
/// Stage 05 reset-and-reuse scratch buffer watermarks.
pub fn lower_from_side_tables_with_metrics(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    lower_from_side_tables_with_metrics_and_publication(
        input,
        terminal_codec::TerminalPublication::Portable,
    )
}

/// Lowers frozen [`SyntaxTrees`] and Stage 02ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Å“04 additive side-tables directly into
/// canonical Terminal Psi ([`Elaboration`]) with an explicit publication mode, returning
/// extracted call-site metadata and Stage 05 scratch buffer watermarks.
pub fn lower_from_side_tables_with_metrics_and_publication(
    input: SideTableLoweringInput<'_>,
    publication: terminal_codec::TerminalPublication,
) -> Checked<(Elaboration, Vec<SideTableCallSite>, SideTableScratchStats)> {
    let scope = input.entry_scope();
    let (elaboration, calls, stats, ..) = lower_from_side_tables_internal(
        input,
        None,
        SideTableTarget::default(),
        &[],
        &[],
        &[],
        &[],
        &[],
        publication,
        None,
        scope,
    )?;
    Ok((elaboration, calls, stats))
}

/// Lower a compilation with its proof-only declarations. A bare module cannot
/// carry the induction and constructor laws that Stage 06 must judge.
pub fn lower_with_mathematics(
    input: SideTableLoweringInput<'_>,
) -> Checked<(Elaboration, MathematicalSignature)> {
    let scope = input.entry_scope();
    lower_with_scoped_mathematics(input, None, scope)
}

pub fn lower_with_mathematics_and_sources(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<(Elaboration, MathematicalSignature)> {
    lower_with_scoped_mathematics(input, sources, EntryScope::PrimaryFile)
}

impl SideTableLoweringInput<'_> {
    fn entry_scope(&self) -> EntryScope {
        if self.entry_specialization.is_some() {
            EntryScope::Specialization
        } else {
            EntryScope::PrimaryFile
        }
    }
}

fn lower_with_scoped_mathematics(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    scope: EntryScope,
) -> Checked<(Elaboration, MathematicalSignature)> {
    let mut mathematics = MathematicalSignature::default();
    let (elaboration, ..) = lower_from_side_tables_internal(
        input,
        sources,
        SideTableTarget::default(),
        &[],
        &[],
        &[],
        &[],
        &[],
        terminal_codec::TerminalPublication::Portable,
        Some(&mut mathematics),
        scope,
    )?;
    Ok((elaboration, mathematics))
}

fn resolve_side_table_numeric_intrinsic(
    result_policy: Option<crate::body::Policy>,
    declaration: language_core::float_operations::FloatDeclaration,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Option<numerics::intrinsics::NumericIntrinsic> {
    use language_core::float_operations::FloatCarrier;
    use numerics::integer_carrier::FixedInteger;
    use numerics::intrinsics::{
        FloatBuiltin, NumericIntrinsic, NumericResult, NumericType, PrimitiveFloatBinaryOperation,
    };
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let scalar_to_numeric = |scalar: ScalarType| -> Option<NumericType> {
        match scalar {
            ScalarType::Integer(carrier) => semantic_vocabulary::fixed_integer_type(carrier)
                .ok()
                .map(NumericType::Integer),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some(NumericType::F32),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some(NumericType::F64),
            ScalarType::BooleanBits(_) | ScalarType::Callable(_) => None,
        }
    };

    if !boundary.structural_parameters.is_empty()
        || boundary.parameter_order.len() != boundary.scalar_parameters.len()
    {
        return None;
    }
    let validate_signature = |meaning: NumericIntrinsic| {
        let signature = meaning.signature()?;
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => match qualified.scalar_type {
                ScalarType::BooleanBits(_) => Some(NumericResult::Boolean),
                other => scalar_to_numeric(other).map(NumericResult::Primitive),
            },
            terminal_psi::BoundaryMachineResult::Structural(_) => Some(NumericResult::FloatClass),
            terminal_psi::BoundaryMachineResult::Unit => None,
        };
        (signature.accepts(
            boundary
                .scalar_parameters
                .iter()
                .copied()
                .map(scalar_to_numeric),
            result,
        ) && terminal_semantics::numeric_primitives::float_declaration(meaning).ok()?
            == declaration)
            .then_some(meaning)
    };
    if let Some(operation) = match declaration.name {
        "Float::add" => Some(PrimitiveFloatBinaryOperation::Add),
        "Float::subtract" => Some(PrimitiveFloatBinaryOperation::Subtract),
        "Float::multiply" => Some(PrimitiveFloatBinaryOperation::Multiply),
        "Float::divide" => Some(PrimitiveFloatBinaryOperation::Divide),
        "Float::equal" => Some(PrimitiveFloatBinaryOperation::Equal),
        "Float::not_equal" => Some(PrimitiveFloatBinaryOperation::NotEqual),
        "Float::less" => Some(PrimitiveFloatBinaryOperation::Less),
        "Float::less_or_equal" => Some(PrimitiveFloatBinaryOperation::LessOrEqual),
        "Float::greater" => Some(PrimitiveFloatBinaryOperation::Greater),
        "Float::greater_or_equal" => Some(PrimitiveFloatBinaryOperation::GreaterOrEqual),
        _ => None,
    } {
        let format = match boundary.scalar_parameters.first() {
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)) => {
                numeric_literals::FloatFormat::F32
            }
            Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64)) => {
                numeric_literals::FloatFormat::F64
            }
            _ => return None,
        };
        return validate_signature(NumericIntrinsic::FloatBinary { operation, format });
    }

    let numeric_type = |carrier| {
        Some(match carrier {
            FloatCarrier::Float => return None,
            FloatCarrier::F32 => NumericType::F32,
            FloatCarrier::F64 => NumericType::F64,
            FloatCarrier::I8 => NumericType::Integer(FixedInteger::signed(8)),
            FloatCarrier::I16 => NumericType::Integer(FixedInteger::signed(16)),
            FloatCarrier::I32 => NumericType::Integer(FixedInteger::signed(32)),
            FloatCarrier::I64 => NumericType::Integer(FixedInteger::signed(64)),
            FloatCarrier::U8 => NumericType::Integer(FixedInteger::unsigned(8)),
            FloatCarrier::U16 => NumericType::Integer(FixedInteger::unsigned(16)),
            FloatCarrier::U32 => NumericType::Integer(FixedInteger::unsigned(32)),
            FloatCarrier::U64 => NumericType::Integer(FixedInteger::unsigned(64)),
        })
    };
    let target = numeric_type(declaration.owner)?;
    let method_name = declaration.member;
    let meaning = if let Some(source) = declaration.conversion_source {
        let source = numeric_type(source)?;
        NumericIntrinsic::Conversion {
            source,
            target,
            domain: crate::body::Policy::domain(result_policy),
        }
    } else {
        let format = match target {
            NumericType::F32 => numeric_literals::FloatFormat::F32,
            NumericType::F64 => numeric_literals::FloatFormat::F64,
            _ => return None,
        };
        if method_name == "negate" {
            NumericIntrinsic::Negation(format)
        } else {
            FloatBuiltin::from_name(method_name)?.intrinsic(format)
        }
    };
    validate_signature(meaning)
}

// A type argument contributes its identity even when no value of that
// type crosses the boundary. Keep all width bits in the compiler atom.
fn boundary_boolean_identity(
    pool: &typed_trees::side_table::TypePool,
    ty: typed_trees::side_table::TypeId,
) -> Option<String> {
    if pool.kind(ty)? != typed_trees::side_table::TypeKind::Bool {
        return None;
    }
    Some(application_identity::type_identity::compiler_type_identity(
        &pool.scalar_name(ty)?,
    ))
}

fn boundary_method_operands(
    pool: &typed_trees::side_table::TypePool,
    type_args: &[u32],
    const_overrides: &[(usize, u64)],
) -> Option<Vec<(semantic_vocabulary::CallingOperandKind, String)>> {
    use application_identity::type_identity::{
        compiler_type_identity,
        encoding::{atom, compound},
        vocabulary::{IndexForm, TypeForm},
    };
    use semantic_vocabulary::CallingOperandKind;
    use typed_trees::side_table::TypeId;

    let total = type_args.len().max(
        const_overrides
            .iter()
            .map(|&(slot, _)| slot + 1)
            .max()
            .unwrap_or(0),
    );
    if total == 0 {
        return None;
    }
    let mut operands = Vec::with_capacity(total);
    for slot in 0..total {
        let ty = type_args.get(slot).copied().and_then(TypeId::new);
        let constant = const_overrides
            .iter()
            .find_map(|&(index, value)| (index == slot).then_some(value))
            .or_else(|| pool.const_u64_value(ty?));
        if let Some(value) = constant {
            operands.push((
                CallingOperandKind::Const,
                compound(
                    TypeForm::IndexExpression,
                    [atom(IndexForm::Integer, &value.to_string())],
                ),
            ));
            continue;
        }
        let ty = ty?;
        let identity = match ty {
            TypeId::I8 => compiler_type_identity("i8"),
            TypeId::I16 => compiler_type_identity("i16"),
            TypeId::I32 => compiler_type_identity("i32"),
            TypeId::I64 => compiler_type_identity("i64"),
            TypeId::U8 => compiler_type_identity("u8"),
            TypeId::U16 => compiler_type_identity("u16"),
            TypeId::U32 => compiler_type_identity("u32"),
            TypeId::U64 => compiler_type_identity("u64"),
            _ => boundary_boolean_identity(pool, ty)?,
        };
        operands.push((CallingOperandKind::Type, identity));
    }
    Some(operands)
}

fn lower_from_side_tables_internal(
    input: SideTableLoweringInput<'_>,
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    target: SideTableTarget<'_>,
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[SideTableCallingPolicySpec],
    prepared_provider_selections: &[PreparedProviderSelection],
    closed_native_specializations: &[ClosedNativeSpecialization],
    publication: terminal_codec::TerminalPublication,
    mathematics: Option<&mut MathematicalSignature>,
    scope: EntryScope,
) -> Checked<(
    Elaboration,
    Vec<SideTableCallSite>,
    SideTableScratchStats,
    SideTableLoweredRoots,
    Vec<LoweredRequirement>,
)> {
    let entry_fallback = MachineId::new(1).expect("entry machine id");

    // Fail closed if any upstream stage recorded a refusal.
    if !input.resolved.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 02 ResolvedSideTable contains refusals"),
        ));
    }
    if !input.typed.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Typing("upstream Stage 03 TypedSideTable contains refusals"),
        ));
    }
    if !input.prepared.is_ok() {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Declaration("upstream Stage 04 PreparedSideTable contains refusals"),
        ));
    }

    let defaults =
        self::context::trait_defaults(input.syntax, input.dense_index, input.resolved, input.typed);
    let mut context = SideTableContext::new(
        input.syntax,
        input.dense_index,
        input.resolved,
        input.typed,
        input.prepared,
    );
    context.defaults = &defaults;
    context.prepared_provider_selections = prepared_provider_selections;
    context.target = target;
    context.publication = publication;
    context.bind_contract_sources(sources);

    if let Some(source_map) = context.sources {
        for item in context.syntax.root_items() {
            if let syntax_trees::item::Item::Machine(machine) = item
                && machine.bodyless
                && !machine.boundary
                && source_map
                    .get(machine.name.source_span().source_id)
                    .is_some_and(|file| file.origin != source_admission::SourceOrigin::Toolchain)
            {
                let name = machine.name.as_str(context.syntax);
                return Err(crate::reject(
                    entry_fallback,
                    crate::SourceOrigin::of(machine.name.source_span()),
                    format!(
                        "`{name}` has no body and is neither a boundary signature nor a compiler-catalog primitive"
                    ),
                ));
            }
        }
    }

    let mut signatures = lower_declarations_and_signatures(
        &mut context,
        input.entry_specialization,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        closed_native_specializations,
        matches!(scope, EntryScope::PrimaryFile),
    )?;
    let wasm_members =
        wasm_providers::lower_members(&mut context, entry_fallback, prepared_provider_selections)?;
    contracts::propagate_conformance_trait_bound_contracts(&context, &mut signatures)?;
    contracts::collect_theorem_parameters(&mut context)?;
    let is_declaration_product = publication == terminal_codec::TerminalPublication::Portable
        && input.entry_specialization.is_none()
        && (!extra_root_symbols.is_empty()
            || !provider_conformance_symbols.is_empty()
            || context.sources.is_some_and(|sources| {
                sources.files().any(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                }) && context
                    .resolved
                    .build_sources
                    .contains(&context.syntax.source_id)
            }));
    if context.machine_plans.is_empty()
        && !matches!(scope, EntryScope::Initializer(_))
        && !is_declaration_product
    {
        return Err(refuse(
            entry_fallback,
            Construct::Machine,
            Unserved::Machine("no machines available to lower from side-tables"),
        ));
    }

    let program_entry = if let Some(entry_spec) = input.entry_specialization {
        Some(context.machine_for_spec(entry_spec).ok_or_else(|| {
            refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("requested entry specialization was not lowered"),
            )
        })?)
    } else {
        // Conformance members are planned to implement selected requirements.
        // Only an authored free machine may become an implicit program entry.
        context.machine_plans.iter().find_map(|plan| {
            let context::MachineSource::Item(handle) = plan.source else {
                return None;
            };
            input
                .syntax
                .root_item_handles()
                .contains(&handle)
                .then_some(plan.machine_id)
        })
    };
    // Declaration products can contain only conformance methods or generic/type
    // declarations. They need a diagnostic anchor while checking bodies but have
    // no executable entry.
    let entry = match program_entry {
        Some(entry) => entry,
        None if matches!(scope, EntryScope::Initializer(_)) => entry_fallback,
        None if is_declaration_product => entry_fallback,
        None => {
            return Err(refuse(
                entry_fallback,
                Construct::Machine,
                Unserved::Machine("no free machine available as a program entry"),
            ));
        }
    };

    context.build_entry_span = program_entry.and_then(|entry| {
        let plan = context.machine_plan(entry)?;
        Some(context.machine_decl(plan.source)?.name.source_span())
    });
    let mut collected_calls = Vec::new();
    let mut names = terminal_check_tables::CheckingRows::default();
    let (mut bodies, scratch_stats) = lower_machine_bodies(
        &mut context,
        &mut signatures,
        &mut collected_calls,
        &mut names,
    )?;

    let mut deferred_const_declarations = Vec::new();
    let deferred_consts = std::mem::take(&mut context.deferred_const_initializers);
    for (_, const_item, obs_index) in deferred_consts {
        use crate::body::{Ceiling, CrashCeiling, Signature, Termination};
        let syntax_trees::item::Item::Const(constant) = input.syntax.items.item(const_item) else {
            continue;
        };
        let u64_type = crate::body::ValueType::plain(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        ));
        let mut signature = Signature::unread();
        signature.result = Some(u64_type);
        signature.crashes = CrashCeiling::DeclaredNone;
        signature.reaches = Ceiling::Authored(Vec::new());
        signature.invokes = Ceiling::Authored(Vec::new());
        signature.operational.suspension = Some(false);
        signature.operational.blocking = Some(false);
        signature.termination = Termination::Promised;
        let init_id = signatures.push(signature);
        let body = bodies::lower_const_initializer_body(
            &mut context,
            &signatures,
            init_id,
            const_item,
            constant.value(),
            u64_type,
        )?;
        bodies.push(body);
        let name = constant.name.as_str(input.syntax);
        names.push(crate::MachineNames {
            machine: name.to_owned(),
            state: String::from("initializer"),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        if let Some(slot) = context.layout_observations.get_mut(obs_index) {
            *slot = context::ScalarAppEntry::Evaluate(init_id);
        }
        deferred_const_declarations.push((init_id, name, constant.name.source_span()));
    }

    let (entry, initializer_name) = if let EntryScope::Initializer(item) = scope {
        use crate::body::{Ceiling, CrashCeiling, Signature, Termination};
        let syntax_trees::item::Item::Const(constant) = input.syntax.items.item(item) else {
            return Err(refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("expected a constant initializer"),
            ));
        };
        // A nested helper can return only one part of an aggregate. The
        // initializer's caller returns the type of the entire constant.
        let result_type = context
            .type_reference_type(constant.type_reference)
            .or_else(|| context.effective_expression_type(None, constant.value()))
            .ok_or_else(|| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("missing constant type"),
                )
            })?;
        let result = context
            .lower_type_for_reference(entry, constant.type_reference, result_type, &[])?
            .ok_or_else(|| {
                refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Type("constant has no result type"),
                )
            })?;
        let mut signature = Signature::unread();
        signature.result = Some(result);
        signature.crashes = CrashCeiling::DeclaredNone;
        signature.reaches = Ceiling::Authored(Vec::new());
        signature.invokes = Ceiling::Authored(Vec::new());
        signature.operational.suspension = Some(false);
        signature.operational.blocking = Some(false);
        signature.termination = Termination::Promised;
        let caller = signatures.push(signature);
        let body = bodies::lower_const_initializer_body(
            &mut context,
            &signatures,
            caller,
            item,
            constant.value(),
            result,
        )?;
        bodies.push(body);
        let name = constant.name.as_str(input.syntax);
        names.push(crate::MachineNames {
            machine: name.to_owned(),
            declared: Some(constant.name.source_span()),
            ..Default::default()
        });
        (caller, Some(name))
    } else {
        (entry, None)
    };

    if !context.indexed.records.is_empty() || !context.structural_laws.is_empty() {
        let output = mathematics.ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Type(
                    "indexed evidence requires a compilation-wide mathematical signature",
                ),
            )
        })?;
        if !context.indexed.records.is_empty() {
            for (theorem_id, _, theorem_names, _) in &mut context.indexed.theorems {
                if let Some(machine_names) = names.get(*theorem_id) {
                    if theorem_names.formals.is_empty() {
                        theorem_names.formals.clone_from(&machine_names.formals);
                    }
                    if theorem_names.ensures.is_empty() {
                        theorem_names.ensures.clone_from(&machine_names.ensures);
                    }
                }
            }
            *output = context.indexed.signature(entry)?;
        }
        structural_laws::append(&context, sources, output)?;
    }

    // Translation cliff: emit canonical Terminal Psi and drop all frontend side-tables.
    let domains = access::declarations(&mut context, &signatures, entry)?;
    if let Some(sources) = sources {
        declarations::qualify_cleanup_owners(&mut context, sources, entry)?;
    }
    access::separate_boundary_grants(&context, &domains, &mut signatures)?;
    let mut unused_domain_checks: Vec<(MachineId, &str, source_text::SourceSpan)> = Vec::new();
    for &item_handle in input.syntax.root_item_handles() {
        let syntax_trees::item::Item::Domain(domain_def) = input.syntax.items.item(item_handle)
        else {
            continue;
        };
        if domain_def.facts.is_empty()
            || domain_def.alias.is_some()
            || !domain_def.index_arguments.is_empty()
        {
            continue;
        }
        let type_params = input
            .syntax
            .items
            .type_parameters(domain_def.type_parameters);
        if type_params.len() != 1
            || !matches!(
                type_params[0].kind,
                syntax_trees::item::TypeParameterKind::Type
            )
        {
            continue;
        }
        let param_name = type_params[0].name.as_str(input.syntax);
        let is_carrier_generic = matches!(
            input.syntax.type_references.type_reference(domain_def.target_type),
            syntax_trees::types::TypeReferenceNode::Named(ident)
                if ident.as_str(input.syntax) == param_name
        );
        if !is_carrier_generic {
            continue;
        }
        let dummy_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8"),
        );
        if let Ok(clauses) = contracts::lower_domain_entry_clauses(
            &context,
            entry,
            &[],
            domain_def,
            dummy_scalar,
            Vec::new(),
        ) && !clauses.is_empty()
        {
            let mut signature = crate::Signature::unread();
            signature.requires = clauses;
            signature.crashes = crate::body::CrashCeiling::DeclaredNone;
            signature.reaches = crate::Ceiling::Authored(Vec::new());
            signature.invokes = crate::Ceiling::Authored(Vec::new());
            signature.operational.suspension = Some(false);
            signature.operational.blocking = Some(false);
            signature.termination = crate::Termination::Promised;
            let check_id = signatures.push(signature);
            bodies.push(crate::body::Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements: Vec::new(),
            });
            let short_name = input
                .resolved
                .item_symbol(input.dense_index, item_handle)
                .and_then(|symbol| input.resolved.domain_name(symbol.raw()))
                .unwrap_or_else(|| domain_def.name.as_str(input.syntax));
            names.push(crate::MachineNames {
                machine: short_name.to_owned(),
                state: String::from("entry"),
                declared: Some(domain_def.name.source_span()),
                ..Default::default()
            });
            unused_domain_checks.push((check_id, short_name, domain_def.name.source_span()));
        }
    }

    let mut root_item_set: arena::FlatFnvMap<(u32, u32), ()> =
        arena::FlatFnvMap::with_capacity(context.syntax.root_item_handles().len());
    for &handle in context.syntax.root_item_handles() {
        root_item_set.insert((handle.arena_index(), handle.generation()), ());
    }
    let mut declarations = Vec::with_capacity(signatures.len());
    for plan in &context.machine_plans {
        let machine = context.machine_decl(plan.source).ok_or_else(|| {
            refuse(
                plan.machine_id,
                Construct::Machine,
                Unserved::Machine("planned machine has no source declaration"),
            )
        })?;
        let name = machine.name.as_str(context.syntax);
        let state = context
            .machine_state(plan.source, plan.state_index)
            .map(|state| state.name.as_str(context.syntax))
            .unwrap_or("entry");
        // A static callable argument selects a distinct concrete entry. Keep
        // the nominal root unique even when several applications are published.
        let mut nominal = sources
            .map(|sources| {
                declarations::nominal_source(
                    sources,
                    machine.name.source_span().source_id,
                    name,
                    plan.machine_id,
                )
            })
            .transpose()?;
        if let (Some(owner), context::MachineSource::Item(item)) = (&mut nominal, plan.source)
            && let Some(symbol) = context.resolved.item_symbol(context.dense_index, item)
            && let Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::CryptoRound(
                intrinsic,
            )) = context.resolved.intrinsic(symbol.raw())
        {
            use symbol_resolved_trees::side_table::CryptoRound as Intrinsic;
            use terminal_psi::CheckedCryptoRound as Round;
            owner.crypto_round = Some(match intrinsic {
                Intrinsic::AesEncrypt => Round::AesEncrypt,
                Intrinsic::AesEncryptLast => Round::AesEncryptLast,
                Intrinsic::AesDecrypt => Round::AesDecrypt,
                Intrinsic::AesDecryptLast => Round::AesDecryptLast,
                Intrinsic::Sha256Rounds2 => Round::Sha256Rounds2,
                Intrinsic::Sha256Message1 => Round::Sha256Message1,
                Intrinsic::Sha256Message2 => Round::Sha256Message2,
            });
        }
        if let (Some(owner), Some(files), Some(spec)) = (&mut nominal, sources, plan.spec_id)
            && let [argument] = context.prepared.specialization_type_args(spec)
            && let Some(selected) = context.static_machine_source(*argument)
            && let Some(callee) = context.machine_decl(selected)
        {
            let argument = declarations::nominal_source(
                files,
                callee.name.source_span().source_id,
                callee.name.as_str(context.syntax),
                plan.machine_id,
            )?;
            owner
                .path
                .push_str(&format!("::<{}>", argument.identity(None)));
        }
        let scalar = nominal.as_ref().and_then(|source| {
            let context::MachineSource::Item(item) = plan.source else {
                return None;
            };
            if !machine.type_parameters.is_empty()
                || machine.attached_data.is_some()
                || !machine.lifetime_parameters.is_empty()
                || machine.states.len() != 1
                || !machine.service_reaches.is_empty()
                || !machine.invokes.is_empty()
                || !root_item_set.contains_key((item.arena_index(), item.generation()))
            {
                return None;
            }
            let state_node = context.machine_state(plan.source, plan.state_index)?;
            let modes = context
                .syntax
                .items
                .state_parameters(state_node.parameters)
                .iter()
                .map(|&handle| {
                    let formal = context.syntax.items.state_parameter(handle);
                    (formal.is_mutable, formal.is_const, formal.relevance)
                })
                .collect();
            crate::declare::BoundaryDeclarationSource::scalar_body(
                source.package?,
                &source.path,
                source.identity(None),
                source.identity(Some(state)),
                modes,
                signatures.get(plan.machine_id)?,
            )
        });

        declarations.push(PlannedDeclaration {
            // A separately compiled provider has different local MachineIds.
            // Use the qualified declaration and source position for a concrete
            // member. Instantiations still require their specialization identity.
            member_path: match (&nominal, plan.source) {
                (
                    Some(owner),
                    context::MachineSource::ConformanceMember { .. }
                    | context::MachineSource::Item(_),
                ) if machine.type_parameters.is_empty()
                    && context.plan_type_args(plan).is_empty()
                    && context.plan_type_arg_refs(Some(*plan)).is_empty()
                    && context.plan_const_overrides(plan).is_empty() =>
                {
                    Some(format!(
                        "side_table::{}#{}",
                        owner.identity(Some(state)),
                        machine.name.source_span().span.start
                    ))
                }
                (Some(owner), context::MachineSource::Item(_))
                    if !machine.type_parameters.is_empty()
                        && machine.type_parameters.len() == context.plan_type_args(plan).len()
                        && context.plan_const_overrides(plan).is_empty() =>
                {
                    access::scalar_application(&context, context.plan_type_args(plan)).map(
                        |arguments| {
                            let path = format!(
                                "side_table::{}#{}",
                                owner.identity(Some(state)),
                                machine.name.source_span().span.start
                            );
                            access::applied_path(&path, &arguments)
                        },
                    )
                }
                _ => None,
            },
            scalar,
            origin: Some(crate::SourceOrigin::of(machine.name.source_span())),
            machine: plan.machine_id,
            name,
            state,
            nominal,
        });
    }
    for (init_id, name, span) in deferred_const_declarations {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: init_id,
            origin: Some(crate::SourceOrigin::of(span)),
            name,
            state: "initializer",
            scalar: None,
            nominal: None,
        });
    }
    if let Some(name) = initializer_name {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: entry,
            origin: None,
            name,
            state: "initializer",
            scalar: None,
            nominal: None,
        });
    }
    for (check_id, short_name, span) in unused_domain_checks {
        declarations.push(PlannedDeclaration {
            member_path: None,
            machine: check_id,
            origin: Some(crate::SourceOrigin::of(span)),
            name: short_name,
            state: "entry",
            scalar: None,
            nominal: None,
        });
    }
    let binder_crash_relaxations: arena::IdTable<MachineId, [bool; 2]> = {
        let mut table = arena::IdTable::default();
        for (machine_id, _) in signatures.iter() {
            let relax = context
                .machine_plan(machine_id)
                .map(|plan| {
                    let axes = context
                        .callback_dependencies
                        .for_specialization(context.prepared, plan.spec_id);
                    [axes.crashes_trap, axes.crashes_abort]
                })
                .unwrap_or([false, false]);
            table.push(relax);
        }
        table
    };
    let mut elaboration = crate::elaboration::lower_side_table_program_with_options(
        (program_entry.is_some() || matches!(scope, EntryScope::Initializer(_))).then_some(entry),
        &mut declarations,
        &context.scalar_applications,
        &bodies,
        &signatures,
        &context.theorem_parameters,
        &context.records,
        &[],
        Some(&binder_crash_relaxations),
        &context.callables,
        &context.boundaries,
        &context.field_openings,
        &context.package_schemas,
        &context.nominal,
        &domains,
        &context.build_selections,
        &collect_record_declaration_identities(&context),
        publication,
    )?;

    elaboration.names = names;
    for (machine_id, calls) in &context.clause_calls {
        if let Some(machine) = elaboration.module.machine(*machine_id) {
            elaboration.clause_applications.push(
                terminal_check_tables::program::ClauseApplications {
                    diagnostic: *machine_id,
                    inputs: machine.parameters.clone(),
                    places: machine.structural_parameters.clone(),
                    result: machine.result.clone(),
                    calls: calls.clone(),
                },
            );
        }
    }
    let activation_steps = activation::publish(&context, &mut elaboration.module)
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Machine(reason)))?;
    for method in &context.specialized_boundary_methods {
        let is_core_task_start = context
            .item_for_symbol(method.requirement.owner.raw())
            .is_some_and(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def)
                    if context.sources.and_then(|sources| {
                        sources.bundled_core_file(trait_def.name.source_span().source_id)
                    }) == Some(language_core::bundled_files::BundledFile::CoreTask)
                        && trait_def.name.as_str(context.syntax) == "TaskRuntime" =>
                {
                    let name = context
                        .syntax
                        .items
                        .state_signature(method.requirement.signature)
                        .name
                        .as_str(context.syntax);
                    matches!(name, "start" | "try_start")
                }
                _ => false,
            });
        if !is_core_task_start {
            continue;
        }
        let Some(&worker_arg) = method.type_args.get(2) else {
            continue;
        };
        let Some(worker_id) = context.callback_machine(worker_arg, &method.type_args) else {
            continue;
        };
        let Some((identity, contract_commitment)) = elaboration
            .module
            .machine(worker_id)
            .and_then(|machine| machine.declaration.as_ref())
            .map(|decl| (decl.semantic_declaration, decl.contract))
        else {
            continue;
        };
        if let Some(declaration) = elaboration
            .module
            .interfaces
            .boundary_machines
            .iter_mut()
            .find(|boundary| boundary.id == method.boundary_id)
            .and_then(|boundary| boundary.declaration.as_mut())
            && declaration.method_arguments.is_empty()
        {
            declaration
                .method_arguments
                .push(terminal_psi::ClosedReachArgument::Machine {
                    identity,
                    contract_commitment,
                });
        }
    }
    if !context.disambiguated_boundaries.is_empty() {
        use application_identity::conformance_identity::{
            MachineOperandSelectionIdentity, requirement_application_commitment,
        };
        use terminal_psi::{CheckedBoundaryExecution, CheckedMachineSpecialization};
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        for (boundary_id, base_callable) in &context.disambiguated_boundaries {
            let Some(boundary) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|row| row.id == *boundary_id)
            else {
                continue;
            };
            let Some(declaration) = boundary.declaration.as_mut() else {
                continue;
            };
            if declaration.source.specialization.is_some()
                || !matches!(
                    declaration.execution,
                    CheckedBoundaryExecution::EmptyRunRelease
                        | CheckedBoundaryExecution::RunPartition(_)
                        | CheckedBoundaryExecution::RunSlice(_)
                        | CheckedBoundaryExecution::ByteRun(_)
                        | CheckedBoundaryExecution::ZeroedRun { .. }
                        | CheckedBoundaryExecution::CoreResident(_)
                        | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | CheckedBoundaryExecution::CoreEach(_)
                        | CheckedBoundaryExecution::AccessInitialize
                        | CheckedBoundaryExecution::AccessMoveOut
                        | CheckedBoundaryExecution::AccessRelocate
                        | CheckedBoundaryExecution::AccessView
                )
            {
                continue;
            }
            let template_callable = identities.intern(base_callable);
            let commitment = requirement_application_commitment(
                base_callable,
                &[MachineOperandSelectionIdentity::Const(
                    boundary_id.get().to_string(),
                )],
            )
            .unwrap_or([1; 32]);
            declaration.source.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: declaration.source.machine.clone(),
                template_entry: declaration.source.state.clone(),
                template_callable,
                template_semantic_declaration: declaration.source.semantic_declaration,
                commitment,
            });
        }
        elaboration.module.identities = identities.build();
    }
    elaboration.callback_bound_violations = context.callback_bound_violations.clone();
    elaboration.boundary_display_names = context.boundary_display_names.clone();
    elaboration
        .boundary_display_names
        .sort_unstable_by_key(|(id, _)| *id);
    if !context.layout_observations.is_empty() {
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64"),
        );
        for (index, entry_row) in context.layout_observations.iter().enumerate() {
            let expected_id = u64::try_from(index + 1)
                .ok()
                .and_then(semantic_vocabulary::ScalarApplicationId::new)
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("scalar application identity overflow"),
                    )
                })?;
            let app = match *entry_row {
                context::ScalarAppEntry::LayoutObservation(subject, measurement) => {
                    terminal_psi::ScalarApplication::LayoutObservation {
                        subject,
                        measurement,
                        semantics_version: terminal_psi::LayoutMeasurement::SEMANTICS_VERSION,
                        scalar_type: u64_scalar,
                    }
                }
                context::ScalarAppEntry::Evaluate(machine_id)
                | context::ScalarAppEntry::UnboundExtent(machine_id) => {
                    terminal_psi::ScalarApplication::Evaluate {
                        entry: terminal_psi::TargetMachineCallable::Machine(machine_id),
                        scalar_type: u64_scalar,
                    }
                }
            };
            let inserted = elaboration.module.scalars.scalar_applications.insert(app);
            if inserted != Ok(expected_id) {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Declaration("layout observation application identity mismatch"),
                ));
            }
        }
    }
    if !context.opaque_representations.is_empty() {
        let mut pairs = std::mem::take(&mut context.opaque_representations);
        pairs.sort_by_key(|(opaque, ..)| *opaque);
        pairs.dedup_by_key(|(opaque, ..)| *opaque);
        let mut next_field_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .flat_map(|row| row.shape.fields())
            .map(|field| field.id.get())
            .max()
            .unwrap_or(0);
        let mut next_case_id = elaboration
            .module
            .types
            .structural_types
            .iter()
            .filter_map(|row| row.shape.sum_cases())
            .flatten()
            .map(|case| case.id.get())
            .max()
            .unwrap_or(0);
        let mut fresh_field_id = || {
            next_field_id += 1;
            semantic_vocabulary::StructuralFieldId::new(next_field_id)
                .expect("nonzero structural field id")
        };
        let mut fresh_case_id = || {
            next_case_id += 1;
            semantic_vocabulary::StructuralCaseId::new(next_case_id)
                .expect("nonzero structural case id")
        };
        for (opaque, carrier, application) in pairs {
            let (carrier_storage_identity, mut cloned_shape, carrier_restriction) = elaboration
                .module
                .structural_type(carrier)
                .map(|row| {
                    (
                        row.identity,
                        row.shape.clone(),
                        row.scalar_restriction.clone(),
                    )
                })
                .ok_or_else(|| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its carrier storage"),
                    )
                })?;
            let mut remapped_record_fields: Vec<semantic_vocabulary::StructuralFieldId> =
                Vec::new();
            match &mut cloned_shape {
                terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                }
                terminal_psi::StructuralTypeShape::Sum { cases } => {
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } => {
                    for field in fields.iter_mut() {
                        field.id = fresh_field_id();
                        remapped_record_fields.push(field.id);
                    }
                    for case in cases.iter_mut() {
                        case.id = fresh_case_id();
                        for field in case.fields.iter_mut() {
                            field.id = fresh_field_id();
                        }
                    }
                }
                _ => {}
            }
            let opaque_index = elaboration
                .module
                .types
                .structural_types
                .binary_search_by_key(&opaque, |row| row.id)
                .map_err(|_| {
                    refuse(
                        entry,
                        Construct::Machine,
                        Unserved::Declaration("opaque representation lost its opaque storage"),
                    )
                })?;
            let opaque_storage_identity =
                elaboration.module.types.structural_types[opaque_index].identity;
            elaboration.module.types.structural_types[opaque_index].shape = cloned_shape;
            elaboration.module.types.structural_types[opaque_index].scalar_restriction =
                carrier_restriction;
            let carrier_native_layout = {
                let layouts = &elaboration.module.layouts.native_layouts;
                if let Some(carrier_layout) = layouts.records().find(|row| row.record == carrier) {
                    let fields: Vec<terminal_psi::NativeLayoutFieldIdentity> = layouts
                        .fields(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout fields",
                                ),
                            )
                        })?
                        .iter()
                        .zip(remapped_record_fields.iter().copied())
                        .map(|(source_field, remapped_id)| {
                            terminal_psi::NativeLayoutFieldIdentity {
                                field: remapped_id,
                                declaration_identity: source_field.declaration_identity,
                            }
                        })
                        .collect();
                    let realizations: Vec<terminal_psi::NativeLayoutRealization> = layouts
                        .realizations(carrier_layout)
                        .map_err(|_| {
                            refuse(
                                entry,
                                Construct::Machine,
                                Unserved::Declaration(
                                    "opaque carrier lost its native layout realizations",
                                ),
                            )
                        })?
                        .to_vec();
                    Some((
                        carrier_layout.data_identity,
                        carrier_layout.policy_identity,
                        carrier_layout.semantic_identity,
                        fields,
                        realizations,
                    ))
                } else {
                    None
                }
            };
            if let Some((data_identity, policy_identity, semantic_identity, fields, realizations)) =
                carrier_native_layout
            {
                elaboration.module.layouts.native_layouts.insert(
                    opaque,
                    data_identity,
                    policy_identity,
                    semantic_identity,
                    fields,
                    realizations,
                );
            }
            elaboration.module.types.opaque_representations.push(
                terminal_psi::TerminalOpaqueRepresentation {
                    opaque,
                    carrier,
                    opaque_storage_identity,
                    carrier_storage_identity,
                    application,
                },
            );
        }
    }
    // Opaque records acquire their carrier fields after ordinary records
    // have been laid out. Their original type IDs can precede later records.
    // Repack only out-of-order catalogs, retaining every field and target row.
    let layouts = &mut elaboration.module.layouts.native_layouts;
    if !layouts.records().is_sorted_by_key(|layout| layout.record) {
        let mut records: Vec<_> = layouts.records().collect();
        records.sort_unstable_by_key(|layout| layout.record);
        let mut ordered = terminal_psi::NativeLayoutCatalog::default();
        let invalid = |_| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("opaque representation has stale native layout storage"),
            )
        };
        for layout in records {
            ordered.insert(
                layout.record,
                layout.data_identity,
                layout.policy_identity,
                layout.semantic_identity,
                layouts.fields(layout).map_err(invalid)?.iter().cloned(),
                layouts
                    .realizations(layout)
                    .map_err(invalid)?
                    .iter()
                    .cloned(),
            );
        }
        *layouts = ordered;
    }
    for &(record, _) in &context.finite_contracts {
        let declarations = &mut elaboration.module.types.structural_types;
        let missing = || {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Declaration("missing finite callable family record"),
            )
        };
        let index = declarations
            .binary_search_by_key(&record, |declaration| declaration.id)
            .map_err(|_| missing())?;
        let terminal_psi::StructuralTypeShape::Record { storage, .. } =
            &mut declarations[index].shape
        else {
            return Err(missing());
        };
        if *storage != terminal_psi::StructuralRecordStorage::Packed {
            return Err(missing());
        }
        *storage = terminal_psi::StructuralRecordStorage::FiniteFamily;
    }
    for layout_row in &context.layout_storage_records {
        let mut matching_entries: Vec<_> = context
            .prepared
            .fixed_layouts
            .iter()
            .filter(|entry| {
                entry.value_symbol_id == layout_row.value_symbol_id
                    && entry.policy_symbol_id == layout_row.policy_symbol_id
                    && entry.policy_const_args == layout_row.policy_const_args
            })
            .collect();
        // On an executable product, uncalled primary-file helpers lowered only for
        // source checking may carry undemanded layouts; do not attach an unclosed
        // `TargetLayoutApplication` that target realization would reject. On a
        // declaration product (entryless library), emit a pending application with
        // empty `target_inputs` and `realizations`.
        if matching_entries.is_empty() && !is_declaration_product {
            continue;
        }
        // Terminal Psi wire validation and `admit_target_layouts` binary search
        // require `target_inputs` and `realizations` in strictly increasing
        // target-profile order.
        matching_entries.sort_by(|left, right| left.target_name.cmp(&right.target_name));
        matching_entries.dedup_by(|left, right| left.target_name == right.target_name);
        let app_id = terminal_psi::LayoutApplicationId(
            (elaboration.module.layouts.target_layout_applications.len() + 1) as u32,
        );
        let (policy_name, plan_name) = if let Some(first) = matching_entries.first() {
            (first.policy_identity.clone(), first.plan_identity.clone())
        } else {
            let alias = context
                .item_for_symbol(layout_row.policy_symbol_id)
                .and_then(|item| {
                    let syntax_trees::item::Item::Conformance(conformance) =
                        context.syntax.items.item(item)
                    else {
                        return None;
                    };
                    conformance
                        .alias
                        .as_ref()
                        .map(|id| id.as_str(context.syntax).to_owned())
                })
                .unwrap_or_else(|| format!("policy@{}", layout_row.policy_symbol_id));
            let plan = format!("{alias}::plan");
            (alias, plan)
        };
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let policy_identity = identities.intern(policy_name.as_str());
        let plan_identity = identities.intern(plan_name.as_str());
        elaboration.module.identities = identities.build();
        let mut target_inputs = Vec::with_capacity(matching_entries.len());
        let mut realizations = Vec::with_capacity(matching_entries.len());
        for entry in &matching_entries {
            target_inputs.push(terminal_psi::TargetLayoutInput {
                target: entry.target_name.clone(),
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
            });
            let mut schema_fields = Vec::with_capacity(entry.schema_fields.len());
            for sf in &entry.schema_fields {
                let Some(&(record_field, schema_field)) =
                    layout_row.field_pairs.get(sf.declaration_position as usize)
                else {
                    continue;
                };
                let kind = match sf.kind {
                    typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Nested => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Nested
                    }
                    typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                        terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                    }
                };
                let layout_source = match sf.layout_source {
                    typed_trees::PlanLaidFieldLayoutSource::Default => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Default
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                    }
                    typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                        terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                    }
                };
                schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                    record_field,
                    schema_field,
                    key: sf.key,
                    identity: sf.identity,
                    byte_size: sf.byte_size,
                    byte_alignment: sf.byte_alignment,
                    kind,
                    layout_source,
                });
            }
            let mut fields: Vec<_> = entry
                .field_storages
                .iter()
                .filter_map(|fp| {
                    let &(record_field, _) = layout_row
                        .field_pairs
                        .get(fp.declaration_position as usize)?;
                    Some(terminal_psi::TargetLayoutFieldStorage {
                        field: record_field,
                        storage: fp.storage.clone(),
                    })
                })
                .collect();
            let tagged = entry.tagged.as_ref().map(|prepared_tagged| {
                let mut sum_cases = Vec::with_capacity(prepared_tagged.cases.len());
                for prepared_case in &prepared_tagged.cases {
                    let Some(case_pair) = layout_row.case_pairs.get(prepared_case.ordinal as usize)
                    else {
                        continue;
                    };
                    let mut case_schema_fields = Vec::with_capacity(prepared_case.fields.len());
                    for sf in &prepared_case.fields {
                        let Some(&(record_field, schema_field)) = case_pair
                            .payload_field_pairs
                            .get(sf.declaration_position as usize)
                        else {
                            continue;
                        };
                        let kind = match sf.kind {
                            typed_trees::PlanLaidSchemaFieldKind::Scalar => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Scalar
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Nested => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Nested
                            }
                            typed_trees::PlanLaidSchemaFieldKind::Repeated => {
                                terminal_psi::TargetLayoutSchemaFieldKind::Repeated
                            }
                        };
                        let layout_source = match sf.layout_source {
                            typed_trees::PlanLaidFieldLayoutSource::Default => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Default
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Scalar => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Scalar
                            }
                            typed_trees::PlanLaidFieldLayoutSource::Explicit => {
                                terminal_psi::TargetLayoutFieldLayoutSource::Explicit
                            }
                        };
                        case_schema_fields.push(terminal_psi::TargetLayoutSchemaField {
                            record_field,
                            schema_field,
                            key: sf.key,
                            identity: sf.identity,
                            byte_size: sf.byte_size,
                            byte_alignment: sf.byte_alignment,
                            kind,
                            layout_source,
                        });
                    }
                    for fp in &prepared_case.field_storages {
                        if let Some(&(record_field, _)) = case_pair
                            .payload_field_pairs
                            .get(fp.declaration_position as usize)
                        {
                            fields.push(terminal_psi::TargetLayoutFieldStorage {
                                field: record_field,
                                storage: fp.storage.clone(),
                            });
                        }
                    }
                    sum_cases.push(terminal_psi::TargetSumCase {
                        record_case: case_pair.record_case,
                        schema_case: case_pair.schema_case,
                        key: prepared_case.key,
                        identity: prepared_case.identity,
                        ordinal: prepared_case.ordinal,
                        tag: prepared_case.tag,
                        fields: case_schema_fields,
                        retired_payload_identities: prepared_case
                            .retired_payload_identities
                            .clone(),
                    });
                }
                terminal_psi::TargetTaggedLayout {
                    tag_byte_offset: prepared_tagged.tag_byte_offset,
                    tag_byte_size: prepared_tagged.tag_byte_size,
                    cases: sum_cases,
                }
            });
            fields.sort_unstable_by_key(|f| f.field);
            let mut overlay_members: Vec<_> = entry
                .overlay_members
                .iter()
                .filter_map(|&(pos, group)| {
                    let &(record_field, _) = layout_row.field_pairs.get(pos as usize)?;
                    Some(terminal_psi::TargetOverlayMember {
                        field: record_field,
                        group,
                    })
                })
                .collect();
            overlay_members.sort_unstable_by_key(|member| member.field);
            realizations.push(terminal_psi::TargetLayoutRealization {
                schema_argument: terminal_psi::TargetLayoutSchemaArgument {
                    // ABI 4 = plain record, ABI 5 = tagged sum, ABI 6 = overlay record.
                    abi_version: if tagged.is_some() {
                        5
                    } else if !overlay_members.is_empty() {
                        6
                    } else {
                        4
                    },
                    fields: schema_fields,
                    retired_field_identities: entry.retired_field_identities.clone(),
                },
                target: entry.target_name.clone(),
                pointer_size: entry.pointer_size,
                pointer_alignment: entry.pointer_alignment,
                case_tag_size: entry.case_tag_size,
                case_tag_alignment: entry.case_tag_alignment,
                little_endian: entry.little_endian,
                storage: semantic_vocabulary::AuthoredRecordStorage {
                    byte_size: entry.byte_size,
                    byte_alignment: entry.byte_alignment,
                },
                fields,
                tagged,
                overlay_members,
            });
        }
        let all_tagged = !realizations.is_empty()
            && realizations
                .iter()
                .all(|realization| realization.tagged.is_some());
        let declarations = &mut elaboration.module.types.structural_types;
        let attached = if let Ok(index) =
            declarations.binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
        {
            match &mut declarations[index].shape {
                terminal_psi::StructuralTypeShape::Record { storage, .. }
                    if *storage == terminal_psi::StructuralRecordStorage::Packed =>
                {
                    *storage = terminal_psi::StructuralRecordStorage::TargetLayout(app_id);
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Sum { cases } if all_tagged => {
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields: Vec::new(),
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                terminal_psi::StructuralTypeShape::Mixed { fields, cases } if all_tagged => {
                    let fields = std::mem::take(fields);
                    let cases = std::mem::take(cases);
                    declarations[index].shape = terminal_psi::StructuralTypeShape::TargetSum {
                        storage: terminal_psi::StructuralSumStorage::Target(app_id),
                        fields,
                        cases,
                    };
                    Some(declarations[index].identity)
                }
                _ => None,
            }
        } else {
            None
        };
        if let Some(data_identity) = attached {
            if all_tagged
                && let Ok(schema_index) = declarations
                    .binary_search_by_key(&layout_row.schema_record_id, |declaration| {
                        declaration.id
                    })
                && let Ok(record_index) = declarations
                    .binary_search_by_key(&layout_row.record_id, |declaration| declaration.id)
            {
                let schema_case_identities: Vec<(
                    terminal_psi::TerminalIdentityIndex,
                    Vec<terminal_psi::TerminalIdentityIndex>,
                )> = declarations[schema_index]
                    .shape
                    .sum_members()
                    .map(|(_, cases)| {
                        cases
                            .iter()
                            .map(|case| {
                                (
                                    case.declaration_identity,
                                    case.fields.iter().map(|f| f.declaration_identity).collect(),
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                if let terminal_psi::StructuralTypeShape::TargetSum { cases, .. } =
                    &mut declarations[record_index].shape
                {
                    for (case, (case_ident, field_idents)) in
                        cases.iter_mut().zip(&schema_case_identities)
                    {
                        case.declaration_identity = *case_ident;
                        for (field, field_ident) in case.fields.iter_mut().zip(field_idents) {
                            field.declaration_identity = *field_ident;
                        }
                    }
                }
            }
            let native_realizations: Vec<_> = target_inputs
                .iter()
                .zip(&realizations)
                .map(
                    |(target_input, realization)| terminal_psi::NativeLayoutRealization {
                        target: Some(target_input.clone()),
                        report: layout_plans::NativeLayoutPlanReport {
                            layout: layout_plans::LayoutPlanReport {
                                schema_report_fingerprint: 0,
                                entries: Vec::new(),
                                offsets: None,
                                size: Some(realization.storage.byte_size),
                                align: realization.storage.byte_alignment,
                            },
                            private_callback_demands: Vec::new(),
                        },
                    },
                )
                .collect();
            elaboration.module.layouts.native_layouts.set_target_layout(
                layout_row.record_id,
                data_identity,
                policy_identity,
                data_identity,
                native_realizations,
            );
            elaboration.module.layouts.target_layout_applications.push(
                terminal_psi::TargetLayoutApplication {
                    id: app_id,
                    record: layout_row.record_id,
                    schema: layout_row.schema_record_id,
                    policy_identity,
                    plan_identity,
                    target_inputs,
                    realizations,
                },
            );
        }
    }
    for (record, _) in context.records.iter() {
        if let Some(owner) = context
            .record_metadata_for(record)
            .and_then(|metadata| metadata.owner)
            && let Some(handle) = context.item_for_symbol(owner.raw())
            && let syntax_trees::item::Item::Data(definition) = context.syntax.items.item(handle)
        {
            elaboration
                .record_spans
                .push((record, definition.name.source_span()));
            if publication == terminal_codec::TerminalPublication::Invocation
                && context.record_for_symbol(owner.raw()) == Some(record)
            {
                elaboration
                    .build_record_names
                    .push((record, definition.name.as_str(context.syntax).to_owned()));
            }
        }
    }
    elaboration.data_type_requires_origins =
        std::mem::take(&mut context.data_type_requires_origins);
    if publication == terminal_codec::TerminalPublication::Invocation {
        elaboration.build_protocol_boundaries = std::mem::take(&mut context.build_protocols);
        elaboration.build_request_boundaries = context
            .build_requests
            .iter()
            .map(|&(boundary, _, operation)| (boundary, operation))
            .collect();
    }
    if !context.indexed.theorems.is_empty() {
        // Associate a kernel law only with the very contract from which it
        // was built. A routed contract can have different premises or goals.
        for machine in &elaboration.module.machines {
            let id = machine.id;
            context
                .machine_plans
                .get(id.get() as usize - 1)
                .filter(|plan| plan.machine_id == id)
                .ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing source plan for indexed law"),
                    )
                })?;
            elaboration.machines.push(indexed::machine_symbol(id));
            if let Some((_, _, _, theorem)) =
                context.indexed.theorems.iter().find(|row| row.0 == id)
            {
                let tables = elaboration.tables.machines.get_mut(id).ok_or_else(|| {
                    refuse(
                        id,
                        Construct::Machine,
                        Unserved::Machine("missing induction tables"),
                    )
                })?;
                tables.has_body_law_contract = machine.contract.requires.is_empty()
                    && machine.contract.source_checked_requires.is_empty()
                    && machine.contract.membership_requires.is_empty()
                    && machine
                        .contract
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition)
                        .eq(&theorem.ensures);
            }
        }
    }
    // Populate per-machine checked declarations and operational envelopes so Stage 06
    // (`effects/ceilings.rs` and `psi/semantics/invocations/callable_envelopes.rs`)
    // verifies every lowered machine's operational contract.
    // Derive termination for private machines whose CFG is acyclic and whose
    // direct callees all terminate (least fixed point, matching legacy `envelopes.rs`).
    let mut derived_terminates = arena::IdSet::new();
    for machine in &elaboration.module.machines {
        if machine.contract.termination == semantic_vocabulary::Termination::Terminates {
            derived_terminates.insert(machine.id);
        }
    }
    // Private machines that explicitly opted out of termination (`terminates?` ->
    // `terminates_guarantee == false`, such as `omits_term` or `silent_acyclic`) must NOT
    // be silently promoted to `Terminates`. Only private machines with no authored
    // `terminates?` opt-out (e.g. `terminates_guarantee == true` or nested states)
    // already start in `derived_terminates`; private machines with `terminates?` stay silent.
    let private_eligible: Vec<MachineId> = elaboration
        .module
        .machines
        .iter()
        .filter(|machine| {
            !derived_terminates.contains(machine.id)
                && context
                    .machine_plan(machine.id)
                    .and_then(|plan| context.machine_decl(plan.source))
                    .is_some_and(|decl| {
                        !decl.is_public
                            && !decl.bodyless
                            && !decl.boundary
                            && decl.terminates_guarantee
                    })
                && machine_cfg_is_acyclic(machine)
                && machine_has_only_direct_calls(machine)
        })
        .map(|machine| machine.id)
        .collect();
    loop {
        let mut changed = false;
        for &candidate_id in &private_eligible {
            if derived_terminates.contains(candidate_id) {
                continue;
            }
            let Some(machine) = elaboration.module.machine(candidate_id) else {
                continue;
            };
            let all_callees_terminate = machine_direct_callees(machine).all(|callee_id| {
                callee_id != candidate_id && derived_terminates.contains(callee_id)
            });
            if all_callees_terminate {
                derived_terminates.insert(candidate_id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    let mut machine_envelopes = arena::IdTable::<MachineId, _>::default();
    let mut derived_invokes_machines = arena::IdSet::new();
    let mut inferred_callable_parameters = arena::IdSet::new();
    for (machine_id, signature) in signatures.iter() {
        let machine_slot = elaboration.module.machine_position(machine_id);
        let machine_row = machine_slot.map(|slot| &elaboration.module.machines[slot]);
        let suspends = machine_row.map_or_else(
            || signature.operational.suspension.unwrap_or(false),
            |machine| machine.published_may_suspend,
        );
        let blocks = machine_row.map_or_else(
            || signature.operational.blocking.unwrap_or(false),
            |machine| machine.published_may_block,
        );
        let termination = if derived_terminates.contains(machine_id) {
            let contract = &machine_row
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Machine("missing termination contract"),
                    )
                })?
                .contract;
            terminal_psi::TerminalCallableTermination::Terminates {
                premises: terminal_semantics::callable_envelopes::contract_progress_premises(
                    &contract.parameter_order,
                    &contract.structural_parameters,
                    &contract.termination_premises,
                )
                .map_err(|detail| {
                    refuse(machine_id, Construct::Machine, Unserved::Contract(detail))
                })?,
            }
        } else {
            terminal_psi::TerminalCallableTermination::NotGuaranteed
        };
        let mut invocations = Vec::new();
        if let Some(plan) = context.machine_plan(machine_id)
            && let Some(machine_decl) = context.machine_decl(plan.source)
        {
            if !machine_decl.service_reach_keyword_source_spans.is_empty() {
                let open_conformance = context
                    .syntax
                    .items
                    .type_parameters(machine_decl.type_parameters)
                    .iter()
                    .enumerate()
                    .any(|(ordinal, param)| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            param.kind
                        else {
                            return false;
                        };
                        if !type_reference.is_valid() {
                            return false;
                        }
                        let Some(owner) = context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                        else {
                            return false;
                        };
                        let Some(trait_handle) = context.item_for_symbol(owner.raw()) else {
                            return false;
                        };
                        let syntax_trees::item::Item::Trait(trait_def) =
                            context.syntax.items.item(trait_handle)
                        else {
                            return false;
                        };
                        if trait_def.machines.is_empty()
                            && trait_def.parents.is_empty()
                            && trait_def.refines.is_none()
                        {
                            return false;
                        }
                        // A finite ceiling may only consume closed evidence.
                        // Require a unique, monomorphic named implementation of
                        // this very trait and a planned concrete method. Its
                        // ordinary calls retain the declared ceiling at Stage 06.
                        let Some(&argument) = context.plan_type_args(plan).get(ordinal) else {
                            return true;
                        };
                        if context.static_machine_source(argument).is_some() {
                            return false;
                        }
                        let Some(item) = context.service_implementation(argument, type_reference)
                        else {
                            return true;
                        };
                        let syntax_trees::item::Item::Conformance(record) =
                            context.syntax.root_item(item)
                        else {
                            return true;
                        };
                        let conf_symbol = context
                            .resolved
                            .item_symbol(context.dense_index, item)
                            .map(symbol_resolved_trees::side_table::SymbolId::raw);
                        let has_planned_member = context
                            .machine_plans
                            .iter()
                            .any(|candidate| candidate.source.conformance() == Some(item))
                            || conf_symbol.is_some_and(|conf_sym| {
                                context
                                    .syntax
                                    .items
                                    .conformance_members(record.members)
                                    .iter()
                                    .enumerate()
                                    .any(|(ord, member)| {
                                        matches!(
                                            member,
                                            syntax_trees::item::ConformanceMember::Selection { .. }
                                        ) && context
                                            .resolved
                                            .conformance_member_symbol(conf_sym, ord)
                                            .and_then(|ms| context.resolved.selected_machine(ms))
                                            .is_some()
                                    })
                            });
                        !record.type_parameters.is_empty()
                            || !context.conformance_satisfies_trait(item, owner)
                            || !has_planned_member
                    });
                if open_conformance {
                    return Err(refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Contract(
                            "open conformance evidence service reach under finite generic ceiling",
                        ),
                    ));
                }
            }
            // A checked body forwards synchronous entry demands even across a public API.
            // A bodyless requirement with no clause promises no re-entry.
            let infer_entries = machine_decl.invokes.is_empty() && !machine_decl.bodyless;
            let infer_parameters = infer_entries
                && !machine_decl.boundary
                && matches!(plan.source, self::context::MachineSource::Item(_));
            if infer_entries {
                derived_invokes_machines.insert(machine_id);
            }
            if infer_parameters {
                inferred_callable_parameters.insert(machine_id);
            }
            if !machine_decl.invokes.is_empty() {
                let entries = context
                    .machine_state(plan.source, plan.state_index)
                    .map(|state| state.parameters)
                    .and_then(|parameters| {
                        context.authored_invocations(machine_decl.invokes, parameters)
                    })
                    .ok_or_else(|| {
                        refuse(
                            machine_id,
                            Construct::Machine,
                            Unserved::Contract(
                                "synchronous service invocation entry in invokes clause",
                            ),
                        )
                    })?;
                invocations.extend(
                    context.parameter_invocations(&signature.parameters, entries.parameters),
                );
                invocations.extend(
                    entries
                        .services
                        .into_iter()
                        .map(terminal_psi::TerminalCallableInvocation::Service),
                );
            } else if infer_parameters
                && signature
                    .parameters
                    .iter()
                    .any(|ty| matches!(ty, crate::ValueType::Record(..)))
                && let Some(body) = bodies.get(machine_id)
            {
                crate::read::services::projected_invocations(
                    machine_id,
                    signature,
                    body,
                    &context.records,
                    &context.callables,
                    &mut invocations,
                )?;
            }
        }
        let mut service_reach = machine_slot
            .map(|slot| &mut elaboration.module.machines[slot])
            .map(|machine| {
                for invocation in &invocations {
                    if let terminal_psi::TerminalCallableInvocation::Service(service_id) =
                        invocation
                    {
                        // Synchronous re-entry grants no authority to use the service.
                        machine.published_synchronous_entries.push(*service_id);
                    }
                }
                if let Some(ref declared) = machine.declared_service_reach {
                    machine.published_service_ceiling = declared.clone();
                } else {
                    let mut inferred_services = Vec::new();
                    for block in &machine.blocks {
                        for op in &block.operations {
                            match op.kind {
                                terminal_psi::OperationKind::PortWrite { service, .. }
                                | terminal_psi::OperationKind::GlobalDescriptorTable {
                                    service,
                                    ..
                                } => inferred_services.push(service),
                                terminal_psi::OperationKind::RegisterAccess {
                                    service: Some(service),
                                    ..
                                } => inferred_services.push(service),
                                _ => {}
                            }
                        }
                        if let terminal_psi::Terminator::PrivilegeExit {
                            machine_control,
                            interrupt_control,
                            ..
                        } = &block.terminator
                        {
                            inferred_services.push(*machine_control);
                            inferred_services.push(*interrupt_control);
                        }
                    }
                    machine.published_service_ceiling.extend(inferred_services);
                }
                machine.published_synchronous_entries.sort_unstable();
                machine.published_synchronous_entries.dedup();
                machine.published_service_ceiling.sort_unstable();
                machine.published_service_ceiling.dedup();
                if let Some(declared_reach) = machine.declared_service_reach.as_mut() {
                    declared_reach.sort_unstable();
                    declared_reach.dedup();
                }
                machine.published_service_ceiling.clone()
            })
            .unwrap_or_default();
        service_reach.sort_unstable();
        service_reach.dedup();
        invocations.sort_unstable();
        invocations.dedup();
        let stored = machine_envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
            machine: machine_id,
            envelope: terminal_psi::TerminalCallableEnvelope {
                service_reach,
                invocations,
                suspends,
                blocks,
                termination,
            },
        }));
        if stored != machine_id {
            return Err(refuse(
                machine_id,
                Construct::Machine,
                Unserved::Machine("machine envelope order"),
            ));
        }
    }
    // Checked bodies infer transitive service reach even when exported.
    // Keep explicit invocation contracts independent of inferred reach.
    let mut inferred_service_machines = arena::IdSet::new();
    for plan in &context.machine_plans {
        if matches!(plan.source, self::context::MachineSource::Item(_))
            && let Some(decl) = context.machine_decl(plan.source)
            && !decl.bodyless
            && !decl.boundary
            && decl.service_reaches.is_empty()
            && decl.service_reach_keyword_source_spans.is_empty()
        {
            inferred_service_machines.insert(plan.machine_id);
        }
    }
    if !inferred_service_machines.is_empty() {
        // Resolve each edge once. The catalog stays fixed during propagation.
        let mut call_edges = Vec::new();
        for (caller, machine) in elaboration.module.machines.iter().enumerate() {
            if !inferred_service_machines.contains(machine.id) {
                continue;
            }
            let mut add_edge = |callee| {
                if let Some(target) = elaboration.module.machine_position(callee)
                    && target != caller
                {
                    call_edges.push((caller, target));
                }
            };
            for block in &machine.blocks {
                for operation in &block.operations {
                    if let Some(callee) = operation.kind.direct_callee() {
                        add_edge(callee);
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                    add_edge(*callee);
                }
            }
        }
        loop {
            let mut changed = false;
            for &(source, target) in &call_edges {
                let [caller, callee] = elaboration
                    .module
                    .machines
                    .get_disjoint_mut([source, target])
                    .expect("distinct catalog slots for non-self calls");
                let callee_reach = &callee.published_service_ceiling;
                let callee_sync = &callee.published_synchronous_entries;
                if callee_reach.is_empty() && callee_sync.is_empty() {
                    continue;
                }
                let prev_reach = caller.published_service_ceiling.len();
                let prev_sync = caller.published_synchronous_entries.len();
                for service_id in callee_reach {
                    if !caller.published_service_ceiling.contains(service_id) {
                        caller.published_service_ceiling.push(*service_id);
                    }
                }
                if caller.declared_synchronous_entries.is_none() {
                    for service_id in callee_sync {
                        if !caller.published_synchronous_entries.contains(service_id) {
                            caller.published_synchronous_entries.push(*service_id);
                        }
                    }
                }
                if caller.published_service_ceiling.len() != prev_reach
                    || caller.published_synchronous_entries.len() != prev_sync
                {
                    caller.published_service_ceiling.sort_unstable();
                    caller.published_synchronous_entries.sort_unstable();
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for (_, env_slot) in machine_envelopes.iter_mut() {
            let Some(env) = env_slot.as_mut() else {
                continue;
            };
            if !inferred_service_machines.contains(env.machine) {
                continue;
            }
            if let Some(machine) = elaboration.module.machine(env.machine) {
                env.envelope.service_reach = machine.published_service_ceiling.clone();
                for &service_id in &machine.published_synchronous_entries {
                    let entry = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !env.envelope.invocations.contains(&entry) {
                        env.envelope.invocations.push(entry);
                    }
                }
                env.envelope.invocations.sort_unstable();
                env.envelope.invocations.dedup();
            }
        }
    }

    // Propagate authored `reaches` ceilings on boundary requirements (e.g.
    // `boundary trait Mark { machine read() -> u64 reaches Mark; }`) onto their
    // published `BoundaryMachineDeclaration` so Stage 06 enforces caller ceilings.
    let mut updated_boundary_reach = false;
    for (boundary_id, boundary_source) in context.boundaries.rows.iter() {
        // A sealed step executes exactly its specialization's worker. Publish
        // those effects on the step, never on the non-executing preparation.
        let worker = activation_steps
            .iter()
            .find(|(step, _)| *step == boundary_id)
            .map(|(_, worker)| {
                elaboration
                    .module
                    .machine_position(*worker)
                    .expect("activation publication resolved the selected body")
            })
            .map(|index| &elaboration.module.machines[index]);
        let reaches = match (&boundary_source.signature.reaches, worker) {
            (_, Some(body)) => body.published_service_ceiling.as_slice(),
            (crate::body::Ceiling::Authored(services), None) => services.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !reaches.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in reaches {
                if !published.service_reach_is_installation_bound
                    && !published.fixed_service_reach.contains(&service_id)
                {
                    published.fixed_service_reach.push(service_id);
                    updated_boundary_reach = true;
                }
                if !published.published_service_ceiling.contains(&service_id) {
                    published.published_service_ceiling.push(service_id);
                    updated_boundary_reach = true;
                }
            }
            published.fixed_service_reach.sort_unstable();
            published.published_service_ceiling.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                boundary_env.envelope.service_reach = published.published_service_ceiling.clone();
            }
        }
        let invokes = match (&boundary_source.signature.invokes, worker) {
            (_, Some(body)) => body.published_synchronous_entries.as_slice(),
            (crate::body::Ceiling::Authored(entries), None) => entries.as_slice(),
            (crate::body::Ceiling::Inferred, None) => &[],
        };
        if !invokes.is_empty()
            && let Some(published) = elaboration
                .module
                .interfaces
                .boundary_machines
                .iter_mut()
                .find(|entry| entry.id == boundary_id)
        {
            for &service_id in invokes {
                if !published
                    .published_synchronous_entries
                    .contains(&service_id)
                {
                    published.published_synchronous_entries.push(service_id);
                }
            }
            published.published_synchronous_entries.sort_unstable();
            if let Some(boundary_env) = elaboration
                .module
                .execution
                .callables
                .boundary_envelopes
                .iter_mut()
                .flatten()
                .find(|entry| entry.boundary == boundary_id)
            {
                for &service_id in &published.published_synchronous_entries {
                    let invocation = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !boundary_env.envelope.invocations.contains(&invocation) {
                        boundary_env.envelope.invocations.push(invocation);
                    }
                }
                boundary_env.envelope.invocations.sort_unstable();
                boundary_env.envelope.invocations.dedup();
            }
        }
    }
    let callback_plans = prepare_callback_plans(&context, &mut elaboration.module);
    if updated_boundary_reach || !derived_invokes_machines.is_empty() {
        propagate_boundary_services(
            &mut elaboration.module,
            updated_boundary_reach,
            &derived_invokes_machines,
        );
    }
    if updated_boundary_reach {
        for machine in &elaboration.module.machines {
            if machine.declared_service_reach.is_none()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                entry.envelope.service_reach = machine.published_service_ceiling.clone();
            }
        }
    }
    if !derived_invokes_machines.is_empty() {
        for machine in &elaboration.module.machines {
            if derived_invokes_machines.contains(machine.id)
                && !machine.published_synchronous_entries.is_empty()
                && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
            {
                for &service_id in &machine.published_synchronous_entries {
                    let inv = terminal_psi::TerminalCallableInvocation::Service(service_id);
                    if !entry.envelope.invocations.contains(&inv) {
                        entry.envelope.invocations.push(inv);
                    }
                }
                entry.envelope.invocations.sort_unstable();
                entry.envelope.invocations.dedup();
            }
        }

        // Follow callable parameters through block arguments and direct calls.
        // Public and private bodies publish the same inferred invocation row.
        let mut machine_param_origins: Vec<(
            MachineId,
            Vec<(semantic_vocabulary::ValueId, Vec<u32>)>,
        )> = Vec::new();
        for machine in &elaboration.module.machines {
            if !inferred_callable_parameters.contains(machine.id)
                || !machine.contract.parameters.iter().any(|parameter| {
                    matches!(
                        parameter.scalar_type,
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                })
            {
                continue;
            }
            let scalar_coords: Vec<u32> = if machine.contract.parameter_order.is_empty() {
                (0..machine.contract.parameters.len() as u32).collect()
            } else {
                machine
                    .contract
                    .parameter_order
                    .iter()
                    .enumerate()
                    .filter_map(|(coord, kind)| {
                        matches!(kind, terminal_psi::BoundaryParameterKind::Scalar)
                            .then_some(coord as u32)
                    })
                    .collect()
            };
            let mut origins: Vec<(semantic_vocabulary::ValueId, Vec<u32>)> = Vec::new();
            for (param, &coord) in machine.contract.parameters.iter().zip(scalar_coords.iter()) {
                if matches!(
                    param.scalar_type,
                    semantic_vocabulary::ScalarType::Callable(_)
                ) {
                    origins.push((param.id, vec![coord]));
                }
            }
            let mut flow_changed = true;
            while flow_changed {
                flow_changed = false;
                for block in &machine.blocks {
                    let mut succs: Vec<(
                        semantic_vocabulary::BlockId,
                        &[semantic_vocabulary::ValueId],
                    )> = Vec::new();
                    match &block.terminator {
                        terminal_psi::Terminator::Jump {
                            target, arguments, ..
                        } => succs.push((*target, arguments.as_slice())),
                        terminal_psi::Terminator::Conditional {
                            when_true,
                            when_false,
                            ..
                        } => {
                            succs.push((when_true.target, when_true.arguments.as_slice()));
                            succs.push((when_false.target, when_false.arguments.as_slice()));
                        }
                        _ => {}
                    }
                    for (target_id, edge_args) in succs {
                        let Some(target_block) = machine.block(&target_id) else {
                            continue;
                        };
                        for (&arg_val, target_param) in
                            edge_args.iter().zip(target_block.parameters.iter())
                        {
                            let Some(src_coords) = origins
                                .iter()
                                .find(|(val, _)| *val == arg_val)
                                .map(|(_, coords)| coords.clone())
                            else {
                                continue;
                            };
                            if let Some((_, dst_coords)) =
                                origins.iter_mut().find(|(val, _)| *val == target_param.id)
                            {
                                for coord in src_coords {
                                    if !dst_coords.contains(&coord) {
                                        dst_coords.push(coord);
                                        flow_changed = true;
                                    }
                                }
                            } else {
                                origins.push((target_param.id, src_coords));
                                flow_changed = true;
                            }
                        }
                    }
                }
            }
            machine_param_origins.push((machine.id, origins));
        }

        let mut param_inv_changed = true;
        while param_inv_changed {
            param_inv_changed = false;
            let snapshot_envelopes = machine_envelopes.map(|_, entry| {
                entry
                    .as_ref()
                    .into_iter()
                    .flat_map(|entry| &entry.envelope.invocations)
                    .filter_map(|inv| match inv {
                        terminal_psi::TerminalCallableInvocation::Parameter(coord) => Some(*coord),
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            });
            for (machine_id, origins) in &machine_param_origins {
                let Some(machine) = elaboration.module.machine(*machine_id) else {
                    continue;
                };
                let mut added_coords: Vec<u32> = Vec::new();
                let mut record_val = |val: semantic_vocabulary::ValueId| {
                    if let Some((_, coords)) = origins.iter().find(|(id, _)| *id == val) {
                        for &coord in coords {
                            if !added_coords.contains(&coord) {
                                added_coords.push(coord);
                            }
                        }
                    }
                };
                for block in &machine.blocks {
                    for operation in &block.operations {
                        match &operation.kind {
                            terminal_psi::OperationKind::CallMachine { callee, .. } => {
                                record_val(*callee);
                            }
                            terminal_psi::OperationKind::Call {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallUnit {
                                callee, arguments, ..
                            }
                            | terminal_psi::OperationKind::CallStructuralScalar {
                                callee,
                                arguments,
                                ..
                            }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                callee,
                                arguments,
                                ..
                            } => {
                                if let Some(callee_coords) = snapshot_envelopes.get(*callee)
                                    && !callee_coords.is_empty()
                                    && let Some(callee_machine) =
                                        elaboration.module.machine(*callee)
                                {
                                    for &callee_coord in callee_coords {
                                        let scalar_pos = callee_machine
                                            .contract
                                            .parameter_order
                                            .iter()
                                            .take(callee_coord as usize)
                                            .filter(|kind| {
                                                matches!(
                                                    kind,
                                                    terminal_psi::BoundaryParameterKind::Scalar
                                                )
                                            })
                                            .count();
                                        if let Some(&arg_val) = arguments.get(scalar_pos) {
                                            record_val(arg_val);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
                if !added_coords.is_empty()
                    && let Some(Some(entry)) = machine_envelopes.get_mut(machine.id)
                {
                    let before = entry.envelope.invocations.len();
                    for coord in added_coords {
                        let inv = terminal_psi::TerminalCallableInvocation::Parameter(coord);
                        if !entry.envelope.invocations.contains(&inv) {
                            entry.envelope.invocations.push(inv);
                        }
                    }
                    if entry.envelope.invocations.len() != before {
                        entry.envelope.invocations.sort_unstable();
                        entry.envelope.invocations.dedup();
                        param_inv_changed = true;
                    }
                }
            }
        }
    }

    // Register a canonical `ServiceDeclaration` for every `ServiceId` referenced
    // in machine ceilings, boundary ceilings, or callable envelopes so Stage 06
    // (`callable_envelopes.rs`) validates every service authority without returning
    // "unknown authority".
    let mut required_services: Vec<semantic_vocabulary::ServiceId> = elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .published_service_ceiling
                .iter()
                .chain(machine.published_synchronous_entries.iter())
                .chain(
                    machine
                        .declared_service_reach
                        .iter()
                        .flat_map(|reach| reach.iter()),
                )
                .chain(
                    machine
                        .declared_synchronous_entries
                        .iter()
                        .flat_map(|entries| entries.iter()),
                )
                .copied()
        })
        .chain(
            elaboration
                .module
                .interfaces
                .boundary_machines
                .iter()
                .flat_map(|boundary| {
                    boundary
                        .published_service_ceiling
                        .iter()
                        .chain(boundary.published_synchronous_entries.iter())
                        .copied()
                        .chain(boundary.owning_service)
                }),
        )
        .chain(
            elaboration
                .module
                .execution
                .callables
                .contracts
                .iter()
                .flat_map(|contract| contract.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.service_reach.iter().copied()),
        )
        .chain(
            machine_envelopes
                .values()
                .flatten()
                .flat_map(|entry| entry.envelope.invocations.iter())
                .filter_map(|invocation| match invocation {
                    terminal_psi::TerminalCallableInvocation::Service(service_id) => {
                        Some(*service_id)
                    }
                    _ => None,
                }),
        )
        .collect();
    // An untaken readiness call can be the service's only use.
    required_services.extend(context.build_selections.iter().filter_map(|selection| {
        if let terminal_check_tables::program::LoweredBuildSelection::Declaration {
            readiness_service,
            ..
        } = selection
        {
            *readiness_service
        } else {
            None
        }
    }));
    required_services.sort_unstable();
    required_services.dedup();
    let mut service_queue = required_services;
    let mut service_cursor = 0usize;
    while service_cursor < service_queue.len() {
        let service_id = service_queue[service_cursor];
        service_cursor += 1;
        if !elaboration
            .module
            .interfaces
            .services
            .iter()
            .any(|decl| decl.id == service_id)
        {
            let service_decl_info = context
                .service_keys
                .get((service_id.get() as usize).saturating_sub(1))
                .and_then(|key| match key {
                    context::ServiceKey::Declaration(owner) => {
                        let item = context.item_for_symbol(owner.raw())?;
                        match context.syntax.items.item(item) {
                            syntax_trees::item::Item::Trait(definition) => {
                                let name = definition.name.as_str(context.syntax).to_owned();
                                let revision = context.sources.and_then(|sources| {
                                    core_marker_revision(
                                        sources,
                                        definition.name.source_span().source_id,
                                        &name,
                                    )
                                });
                                let trait_param_names: Vec<&str> = context
                                    .syntax
                                    .items
                                    .type_parameters(definition.type_parameters)
                                    .iter()
                                    .map(|param| param.name.as_str(context.syntax))
                                    .collect();
                                let parent_keys: Vec<_> = context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(definition.parents)
                                    .iter()
                                    .filter_map(|&parent_ref| {
                                        context.parent_service_key(
                                            parent_ref,
                                            &trait_param_names,
                                            &[],
                                        )
                                    })
                                    .collect();
                                let package_owner = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.get(definition.name.source_span().source_id)
                                    })
                                    .and_then(|file| file.package_identity);
                                let core_revision = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.bundled_core_file(
                                            definition.name.source_span().source_id,
                                        )
                                    })
                                    .and_then(|file| file.core_revision_digest());
                                let build_companion = context.sources.is_some_and(|sources| {
                                    sources
                                        .build_companion_file(
                                            definition.name.source_span().source_id,
                                        )
                                        .is_some()
                                });
                                Some((
                                    name,
                                    revision,
                                    parent_keys,
                                    package_owner,
                                    core_revision,
                                    build_companion,
                                ))
                            }
                            _ => None,
                        }
                    }
                    context::ServiceKey::Applied(owner, type_args) => {
                        let item = context.item_for_symbol(owner.raw())?;
                        match context.syntax.items.item(item) {
                            syntax_trees::item::Item::Trait(definition) => {
                                let base_name = definition.name.as_str(context.syntax);
                                let args_suffix = type_args
                                    .iter()
                                    .map(|arg| arg.identity_fragment())
                                    .collect::<Vec<_>>()
                                    .join(",");
                                let name = format!("{base_name}<{args_suffix}>");
                                let trait_param_names: Vec<&str> = context
                                    .syntax
                                    .items
                                    .type_parameters(definition.type_parameters)
                                    .iter()
                                    .map(|param| param.name.as_str(context.syntax))
                                    .collect();
                                let parent_keys: Vec<_> = context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(definition.parents)
                                    .iter()
                                    .filter_map(|&parent_ref| {
                                        context.parent_service_key(
                                            parent_ref,
                                            &trait_param_names,
                                            type_args,
                                        )
                                    })
                                    .collect();
                                let package_owner = context
                                    .sources
                                    .and_then(|sources| {
                                        sources.get(definition.name.source_span().source_id)
                                    })
                                    .and_then(|file| file.package_identity);
                                Some((name, None, parent_keys, package_owner, None, false))
                            }
                            _ => None,
                        }
                    }
                    context::ServiceKey::Intrinsic(service) => Some((
                        service.name().to_owned(),
                        language_core::bundled_files::BundledFile::CoreAssembly
                            .core_revision_digest(),
                        Vec::new(),
                        None,
                        None,
                        false,
                    )),
                    context::ServiceKey::Unresolved(_) => None,
                });
            let is_core_assembly_service = matches!(
                service_decl_info
                    .as_ref()
                    .map(|(name, revision, _, _, _, _)| (name.as_str(), revision.is_some())),
                Some((
                    "MachineControl"
                        | "PortIo"
                        | "InterruptControl"
                        | "InterruptEntry"
                        | "RootMemoryAccess",
                    false
                ))
            );
            if let Some((ref name, revision_opt, ref parent_keys, _, _, _)) = service_decl_info
                && (revision_opt.is_some() || is_core_assembly_service)
            {
                use application_identity::type_identity::encoding::{
                    CoordinateTag, atom, byte_atom, compound,
                };
                use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                let app_str = terminal_psi::core_marker_service_application(name.as_str());
                let decl_str = if let Some(revision) = revision_opt {
                    compound(
                        NameForm::Nominal,
                        [
                            byte_atom(OwnerForm::ToolchainSource, revision),
                            atom(CoordinateTag::Path, name.as_str()),
                        ],
                    )
                } else {
                    compound(
                        NameForm::Nominal,
                        [atom(CoordinateTag::Path, name.as_str())],
                    )
                };
                let identity = identities.intern(&app_str);
                let declaration_id = identities.intern(&decl_str);
                let mut parents = Vec::new();
                let mut parent_names: Vec<String> = Vec::new();
                for (parent_sym, parent_key) in parent_keys {
                    let parent_id = context.intern_service_key(parent_key.clone());
                    parents.push(parent_id);
                    if !service_queue.contains(&parent_id) {
                        service_queue.push(parent_id);
                    }
                    if let Some(parent_item) = context.item_for_symbol(parent_sym.raw())
                        && let syntax_trees::item::Item::Trait(parent_trait) =
                            context.syntax.items.item(parent_item)
                    {
                        parent_names.push(parent_trait.name.as_str(context.syntax).to_owned());
                    }
                }
                parents.sort_unstable();
                parents.dedup();
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                if !elaboration
                    .module
                    .interfaces
                    .service_schemas
                    .iter()
                    .any(|s| s.application == identity)
                {
                    let mut surface = service_surface::ServiceSurface::default();
                    let app_surface_id = surface.identities.intern(&app_str);
                    let trait_name_id = surface.identities.intern(name.as_str());
                    surface.trait_name = trait_name_id;
                    surface.receiver_applications.push(
                        service_surface::ServiceReceiverApplication {
                            application: app_surface_id,
                            trait_name: trait_name_id,
                            trait_package_identity: None,
                            argument_identities: Vec::new(),
                            lifetime_argument_identities: Vec::new(),
                            requirement_identities: Vec::new(),
                        },
                    );
                    for parent_name in parent_names {
                        let parent_app_str =
                            terminal_psi::core_marker_service_application(parent_name.as_str());
                        let parent_app_id = surface.identities.intern(&parent_app_str);
                        let parent_trait_id = surface.identities.intern(parent_name.as_str());
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: parent_app_id,
                                trait_name: parent_trait_id,
                                trait_package_identity: None,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                    }
                    elaboration.module.interfaces.service_schemas.push(
                        terminal_psi::TerminalServiceSchema {
                            declaration: declaration_id,
                            application: identity,
                            surface: std::sync::Arc::new(surface),
                        },
                    );
                }
            } else {
                let service_name = service_decl_info
                    .as_ref()
                    .map(|(name, _, _, _, _, _)| name.as_str());
                let package_owner = service_decl_info
                    .as_ref()
                    .and_then(|(_, _, _, pkg, _, _)| *pkg);
                let identity = service_name
                    .map(|name| identities.intern(name))
                    .filter(|&candidate| {
                        !elaboration
                            .module
                            .interfaces
                            .services
                            .iter()
                            .any(|decl| decl.identity == candidate)
                    })
                    .unwrap_or_else(|| {
                        identities.intern(&format!("side_table::service#{}", service_id.get()))
                    });
                let mut parents = Vec::new();
                if let Some((_, _, ref parent_keys, _, _, _)) = service_decl_info {
                    for (_, parent_key) in parent_keys {
                        let parent_id = context.intern_service_key(parent_key.clone());
                        parents.push(parent_id);
                        if !service_queue.contains(&parent_id) {
                            service_queue.push(parent_id);
                        }
                    }
                }
                parents.sort_unstable();
                parents.dedup();
                elaboration
                    .module
                    .interfaces
                    .services
                    .push(terminal_psi::ServiceDeclaration {
                        id: service_id,
                        identity,
                        parents,
                    });
                let core_revision = service_decl_info
                    .as_ref()
                    .and_then(|(_, _, _, _, revision, _)| *revision);
                let is_build_companion = service_decl_info
                    .as_ref()
                    .is_some_and(|(_, _, _, _, _, companion)| *companion);
                if let Some(name) = service_name
                    && (package_owner.is_some() || core_revision.is_some() || is_build_companion)
                {
                    use application_identity::type_identity::encoding::{
                        CoordinateTag, atom, byte_atom, compound,
                    };
                    use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                    let declaration_id = match (package_owner, core_revision) {
                        (Some(package), _) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::Package, &package.digest()),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, Some(digest)) => {
                            let decl_str = compound(
                                NameForm::Nominal,
                                [
                                    byte_atom(OwnerForm::ToolchainSource, digest),
                                    atom(CoordinateTag::Path, name),
                                ],
                            );
                            identities.intern(&decl_str)
                        }
                        (None, None) => identities.intern(name),
                    };
                    let app_text = identities.text(identity).unwrap_or(name).to_owned();
                    if !elaboration
                        .module
                        .interfaces
                        .service_schemas
                        .iter()
                        .any(|s| s.declaration == declaration_id && s.application == identity)
                    {
                        let mut surface = service_surface::ServiceSurface::default();
                        let app_surface_id = surface.identities.intern(&app_text);
                        let trait_name_id = surface.identities.intern(name);
                        surface.trait_name = trait_name_id;
                        surface.trait_package_identity = package_owner;
                        surface.receiver_applications.push(
                            service_surface::ServiceReceiverApplication {
                                application: app_surface_id,
                                trait_name: trait_name_id,
                                trait_package_identity: package_owner,
                                argument_identities: Vec::new(),
                                lifetime_argument_identities: Vec::new(),
                                requirement_identities: Vec::new(),
                            },
                        );
                        elaboration.module.interfaces.service_schemas.push(
                            terminal_psi::TerminalServiceSchema {
                                declaration: declaration_id,
                                application: identity,
                                surface: std::sync::Arc::new(surface),
                            },
                        );
                    }
                }
            }
        }
    }
    elaboration
        .module
        .interfaces
        .services
        .sort_unstable_by_key(|decl| decl.id);
    // Close service parent lists transitively (`WallClock -> ExtendedClock -> BaseClock`)
    // so Psi foundation validation sees the complete ancestor closure.
    loop {
        let mut changed = false;
        let snapshot: Vec<(
            semantic_vocabulary::ServiceId,
            Vec<semantic_vocabulary::ServiceId>,
        )> = elaboration
            .module
            .interfaces
            .services
            .iter()
            .map(|decl| (decl.id, decl.parents.clone()))
            .collect();
        for decl in &mut elaboration.module.interfaces.services {
            let mut added = Vec::new();
            for &parent in &decl.parents {
                if let Some((_, ancestors)) = snapshot.iter().find(|(id, _)| *id == parent) {
                    for &ancestor in ancestors {
                        if ancestor != decl.id
                            && !decl.parents.contains(&ancestor)
                            && !added.contains(&ancestor)
                        {
                            added.push(ancestor);
                        }
                    }
                }
            }
            if !added.is_empty() {
                decl.parents.extend(added);
                decl.parents.sort_unstable();
                decl.parents.dedup();
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // The callable identity includes the dispatch policy. Identify a primitive
    // by the original, authenticated declaration and its checked scalar types.
    let mut float_boundaries: Vec<(usize, numerics::intrinsics::NumericIntrinsic)> = Vec::new();
    for (index, boundary) in elaboration
        .module
        .interfaces
        .boundary_machines
        .iter()
        .enumerate()
    {
        if boundary.numeric_intrinsic.is_some() {
            continue;
        }
        let Some(source) = context.boundaries.row(boundary.id) else {
            continue;
        };
        let Some(&(_, declaration)) = context
            .numeric_boundaries
            .iter()
            .find(|(id, _)| *id == boundary.id)
        else {
            continue;
        };
        // The module's domain identities are not published yet. Read the
        // selected overload's policy from its resolved result type.
        let result_policy = source
            .signature
            .result
            .and_then(|result| result.qualification().policy);
        if let Some(meaning) =
            resolve_side_table_numeric_intrinsic(result_policy, declaration, boundary)
        {
            float_boundaries.push((index, meaning));
        }
    }
    for (index, meaning) in float_boundaries {
        let boundary = &mut elaboration.module.interfaces.boundary_machines[index];
        let saved_result_qualifications = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Scalar(qualified) => {
                Some(qualified.qualifications)
            }
            _ => None,
        };
        if terminal_semantics::numeric_primitives::populate_canonical_boundary(
            meaning,
            boundary,
            &mut identities,
        )
        .is_ok()
            && let Some(qual) = saved_result_qualifications
            && qual != semantic_vocabulary::ScalarQualificationSetId::ZERO
            && let terminal_psi::BoundaryMachineResult::Scalar(ref mut qualified) = boundary.result
        {
            qualified.qualifications = qual;
        }
    }
    queue_checked_numeric(&context, &mut elaboration, &mut identities)
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?;
    attach_side_table_hosted_process_exit_primitive(
        &context,
        &mut elaboration.module,
        &mut identities,
    );
    access::publish_conformers(&context, &mut elaboration.module, &mut identities, &domains)?;
    elaboration.module.identities = identities.build();
    views::publish(&context, entry, &signatures, &mut elaboration.module)?;
    // The initial outcome predates assembly and boundary reach propagation.
    // Publish the final inferred entry row for closed roots. Open installation
    // dependencies retain their separate bounds.
    if let Some(terminal_psi::TargetMachineCallable::Machine(root)) = elaboration.module.entry
        && elaboration
            .module
            .interfaces
            .root_service_reach
            .installation_dependencies
            .is_empty()
        && let Some(machine) = elaboration
            .module
            .machines
            .iter()
            .find(|machine| machine.id == root)
        && machine.declared_service_reach.is_none()
    {
        elaboration
            .module
            .interfaces
            .root_service_reach
            .concrete
            .clone_from(&machine.published_service_ceiling);
    }
    elaboration.module.execution.callables.machine_envelopes = machine_envelopes.into_values();
    publish_boundary_declaration_contracts(&mut elaboration.module)?;
    // Write frames and suspension crossings are published unconditionally
    // inside `attach_prepared_providers` -> `finish_side_table_storage` once
    // storage planning and claim publication complete.
    let extra_root_machines: Vec<(u32, MachineId)> = extra_root_symbols
        .iter()
        .copied()
        .filter_map(|symbol_id| {
            let source = context.machine_source_for_symbol(symbol_id)?;
            context
                .machine_plans
                .iter()
                .find(|plan| plan.source == source && plan.state_index == 0)
                .map(|plan| (symbol_id, plan.machine_id))
        })
        .collect();

    let policy_machines: Vec<(
        u32,
        MachineId,
        Option<terminal_check_tables::program::CallingOrigin>,
    )> = calling_policy_specs
        .iter()
        .filter_map(|spec| {
            let source = context.machine_source_for_symbol(spec.policy_member_symbol.raw())?;
            let specialized = context.machine_plans.iter().find(|plan| {
                plan.source == source
                    && plan.state_index == 0
                    && plan.synthetic_spec.is_some_and(|idx| {
                        context
                            .synthetic_conformance_specs
                            .get(idx)
                            .is_some_and(|synth| {
                                synth.calling_policy_owner_trait == Some(spec.owner_trait_symbol)
                            })
                    })
            });
            let matched = specialized.or_else(|| {
                context
                    .machine_plans
                    .iter()
                    .find(|plan| plan.source == source && plan.state_index == 0)
            })?;
            Some((
                spec.owner_trait_symbol,
                matched.machine_id,
                sources.and_then(|files| spec.origin(files)),
            ))
        })
        .collect();

    let mut machine_sources: arena::IdTable<MachineId, _> = arena::IdTable::default();
    if sources.is_some() || !extra_root_machines.is_empty() || !policy_machines.is_empty() {
        for plan in &context.machine_plans {
            let source = context
                .machine_decl(plan.source)
                .map(|declaration| declaration.name.source_span().source_id);
            let stored = machine_sources.push(source);
            if stored != plan.machine_id {
                return Err(refuse(
                    entry,
                    Construct::Machine,
                    Unserved::Machine("policy declaration source order"),
                ));
            }
        }
    }
    let boundary_sources: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        source_text::SourceId,
    )> = context
        .lowered_requirements
        .iter()
        .map(|row| {
            let source_id = context
                .syntax
                .items
                .state_signature(row.requirement.signature)
                .name
                .source_span()
                .source_id;
            (row.boundary, source_id)
        })
        .collect();
    if let Some(files) = sources {
        elaboration.boundary_files = boundary_sources
            .iter()
            .filter_map(|&(boundary, source)| {
                let file = files.get(source)?;
                if file.origin.is_toolchain() {
                    return None;
                }
                Some((boundary, file.logical_filename().ok()?.to_owned()))
            })
            .collect();
    }

    let mut conformance_members: Vec<SideTableLoweredConformanceMember> = context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let conformance_item = plan.source.conformance()?;
            let conformance_symbol = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)?;
            let method_name = context
                .machine_decl(plan.source)?
                .name
                .as_str(context.syntax);
            let requirement = match plan.source {
                context::MachineSource::ConformanceMember { member_index, .. } => context
                    .boundary_requirement_for_member(
                        conformance_item,
                        conformance_symbol.raw(),
                        member_index,
                        method_name,
                    ),
                context::MachineSource::Item(_) | context::MachineSource::TraitDefault { .. } => {
                    context.boundary_requirement(conformance_item, method_name)
                }
            };
            if plan.synthetic_spec.is_some_and(|idx| {
                context
                    .synthetic_conformance_specs
                    .get(idx)
                    .is_some_and(|spec| !spec.symbolic_const_params.is_empty())
            }) {
                return None;
            }
            let boundary_id = plan.synthetic_spec.and_then(|idx| {
                context
                    .synthetic_conformance_specs
                    .get(idx)
                    .and_then(|spec| spec.boundary_id)
            });
            Some(SideTableLoweredConformanceMember {
                conformance_symbol_id: conformance_symbol.raw(),
                requirement,
                machine_id: plan.machine_id,
                boundary_id,
            })
        })
        .collect();

    for method in &context.selected_provider_methods {
        let mut added_specialized = false;
        for plan in &context.machine_plans {
            if plan.state_index == 0
                && plan.source == context::MachineSource::Item(method.implementation)
                && let Some(idx) = plan.synthetic_spec
                && let Some(spec) = context.synthetic_conformance_specs.get(idx)
                && spec.symbolic_const_params.is_empty()
                && let Some(boundary_id) = spec.boundary_id
            {
                conformance_members.push(SideTableLoweredConformanceMember {
                    conformance_symbol_id: method.conformance.raw(),
                    requirement: Some(method.requirement),
                    machine_id: plan.machine_id,
                    boundary_id: Some(boundary_id),
                });
                added_specialized = true;
            }
        }
        // Unreached defaults have no machine in this Product.
        if !added_specialized
            && let Some(machine_id) = context.machine_for_item_handle(method.implementation)
        {
            conformance_members.push(SideTableLoweredConformanceMember {
                conformance_symbol_id: method.conformance.raw(),
                requirement: Some(method.requirement),
                machine_id,
                boundary_id: None,
            });
        }
    }

    for sel in context.prepared_provider_selections {
        if sel.member_overrides.is_empty() {
            continue;
        }
        for (method_name, target_sym) in &sel.member_overrides {
            let Some(source) = context.machine_source_for_symbol(*target_sym) else {
                continue;
            };
            let Some(machine_id) = context.machine_plans.iter().find_map(|plan| {
                (plan.state_index == 0 && plan.source == source).then_some(plan.machine_id)
            }) else {
                continue;
            };
            for method in &sel.methods {
                if method.method_name == *method_name {
                    conformance_members.push(SideTableLoweredConformanceMember {
                        conformance_symbol_id: sel.conformance_symbol_id,
                        requirement: Some(method.requirement),
                        machine_id,
                        boundary_id: None,
                    });
                }
            }
        }
    }

    let specialized_boundary_operands = context
        .specialized_boundary_methods
        .iter()
        .filter_map(|method| {
            let operands = boundary_method_operands(
                &context.typed.type_pool,
                &method.type_args,
                &method.const_overrides,
            )?;
            Some((method.boundary_id, operands))
        })
        .collect();

    let mut native_callbacks = Vec::new();
    for method in &context.specialized_boundary_methods {
        let state_sig = context
            .syntax
            .items
            .state_signature(method.requirement.signature);
        if state_sig.native_callback_parameters.is_empty() {
            continue;
        }
        let (registrar_owner_name, trait_param_count) = context
            .item_for_symbol(method.requirement.owner.raw())
            .and_then(|item| match context.syntax.items.item(item) {
                syntax_trees::item::Item::Trait(trait_def) => Some((
                    trait_def.name.as_str(context.syntax).to_owned(),
                    trait_def.type_parameters.len(),
                )),
                _ => None,
            })
            .unwrap_or_else(|| (String::new(), 0));
        let mut static_machine_ordinal = 0u32;
        for (method_param_index, parameter) in context
            .syntax
            .items
            .type_parameters(state_sig.type_parameters)
            .iter()
            .enumerate()
        {
            let binder_name = parameter.name.as_str(context.syntax);
            let inbound_member_symbol = match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { type_reference } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .filter(|symbol| context.resolved.trait_method(*symbol).is_some()),
                syntax_trees::item::TypeParameterKind::Machine {
                    contract: Some(syntax_trees::item::MachineParameterContract::Nominal { .. }),
                } => context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())
                    .and_then(|param_symbol| {
                        context
                            .resolved
                            .nominal_contracts
                            .iter()
                            .find(|&&(candidate, _)| candidate == param_symbol)
                            .map(|&(_, target)| target)
                    }),
                _ => None,
            };
            let Some(inbound_member_symbol) = inbound_member_symbol else {
                continue;
            };
            let ordinal = static_machine_ordinal;
            static_machine_ordinal = static_machine_ordinal.saturating_add(1);
            let Some(native_callback) = state_sig
                .native_callback_parameters
                .iter()
                .find(|candidate| candidate.binder.as_str(context.syntax) == binder_name)
            else {
                continue;
            };
            let Some(inbound_boundary) = context.boundary_for_symbol(inbound_member_symbol.raw())
            else {
                continue;
            };
            let Some((inbound_trait_symbol, inbound_owner_name, inbound_method_name)) = context
                .syntax
                .root_item_handles()
                .iter()
                .find_map(|&item_handle| {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                    else {
                        return None;
                    };
                    let owner_sym = context
                        .resolved
                        .item_symbol(context.dense_index, item_handle)?;
                    let sig_handle = context
                        .syntax
                        .items
                        .state_signatures(trait_def.machines)
                        .iter()
                        .copied()
                        .find(|&sig| {
                            context.resolved.boundary_member(sig) == Some(inbound_member_symbol)
                        })?;
                    let method_name = context
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .name
                        .as_str(context.syntax)
                        .to_owned();
                    Some((
                        owner_sym.raw(),
                        trait_def.name.as_str(context.syntax).to_owned(),
                        method_name,
                    ))
                })
            else {
                continue;
            };
            let arg_slot = trait_param_count + method_param_index;
            let Some(&raw_arg) = method.type_args.get(arg_slot) else {
                continue;
            };
            let Some(body_machine) = context.callback_machine(raw_arg, &method.type_args) else {
                continue;
            };
            let binder_id = semantic_vocabulary::nominal_callback_binder_id(
                &registrar_owner_name,
                ordinal,
                binder_name,
            );
            let body_span = context
                .machine_plans
                .iter()
                .find(|plan| plan.machine_id == body_machine && plan.state_index == 0)
                .and_then(|plan| context.machine_decl(plan.source))
                .map(|decl| decl.name.source_span());
            native_callbacks.push(context::LoweredNativeCallback {
                registrar_boundary: method.boundary_id,
                generic_formal_ordinal: method_param_index as u32,
                static_machine_ordinal: ordinal,
                binder_id,
                native_ordinal: native_callback.native_ordinal,
                inbound_boundary,
                inbound_trait_symbol,
                inbound_owner_name,
                inbound_method_name,
                body_machine,
                body_span,
            });
        }
    }

    for row in &mut context.lowered_requirements {
        if let Some(method) = context
            .specialized_boundary_methods
            .iter()
            .find(|method| method.boundary_id == row.boundary)
        {
            row.constants.clone_from(&method.const_overrides);
            for (slot, &argument) in method.type_args.iter().enumerate() {
                if !row.constants.iter().any(|&(index, _)| index == slot)
                    && let Some(ty) = typed_trees::side_table::TypeId::new(argument)
                    && let Some(value) = context.typed.type_pool.const_u64_value(ty)
                {
                    row.constants.push((slot, value));
                }
            }
        }
        for callback in &native_callbacks {
            if callback.registrar_boundary == row.boundary
                && let Some(span) = callback.body_span
            {
                row.callbacks
                    .push((callback.generic_formal_ordinal as usize, span));
            }
        }
    }

    let mut conformance_member_machines = arena::IdSet::new();
    for member in &conformance_members {
        conformance_member_machines.insert(member.machine_id);
    }
    let mut roots = SideTableLoweredRoots {
        service_aliases: context.service_aliases.clone(),
        private_helpers: context
            .machine_plans
            .iter()
            .filter_map(|plan| {
                let context::MachineSource::Item(_) = plan.source else {
                    return None;
                };
                let declaration = context.machine_decl(plan.source)?;
                (!declaration.is_public
                    && !declaration.boundary
                    && !declaration.bodyless
                    && !conformance_member_machines.contains(plan.machine_id))
                .then_some(plan.machine_id)
            })
            .collect(),
        service_owners: context
            .service_keys
            .iter()
            .map(|key| match key {
                context::ServiceKey::Declaration(owner)
                | context::ServiceKey::Applied(owner, _) => Some(*owner),
                context::ServiceKey::Unresolved(_) | context::ServiceKey::Intrinsic(_) => None,
            })
            .collect(),
        indexed_helpers: indexed_helpers(&context),
        erased_private_machines: std::mem::take(&mut context.erased_private_machines),
        specializations: Vec::new(),
        machines: extra_root_machines,
        policy_machines,
        machine_sources,
        boundary_sources,
        specialized_boundary_operands,
        native_callbacks,
        specialized_boundary_methods: context.specialized_boundary_methods.clone(),
    };
    attach_prepared_providers(
        entry,
        &mut elaboration,
        prepared_provider_selections,
        &conformance_members,
        &context.lowered_requirements,
        target.native_services,
        &roots,
        sources,
    )?;
    wasm_providers::attach(
        &mut elaboration,
        prepared_provider_selections,
        &wasm_members,
    )
    .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?;
    queue_native_callback_conformances(
        entry,
        &mut elaboration,
        &context,
        &roots.native_callbacks,
        &conformance_members,
        sources,
    )?;
    // The callback template commits to the final contract, including the write frame inferred during storage planning.
    attach_static_callback_conformance_questions(&callback_plans, &context, &mut elaboration);
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    attach_side_table_closed_reach_applications(
        callback_plans,
        &context,
        &mut elaboration.module,
        &mut identities,
    )?;
    attach_boundary_slot_specialization_identities(
        &context,
        &mut elaboration.module,
        &mut identities,
    );
    elaboration.module.identities = identities.build();
    elaboration.private_helpers = roots
        .private_helpers
        .iter()
        .copied()
        .filter(|machine| *machine != entry || input.entry_specialization.is_none())
        .collect();
    roots.specializations = context.spec_to_machine;
    if publication == terminal_codec::TerminalPublication::Invocation
        && let Some(files) = sources
    {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((&roots, files)),
        );
    }
    Ok((
        elaboration,
        collected_calls,
        scratch_stats,
        roots,
        context.lowered_requirements,
    ))
}

/// Boundary facts are fixed. Resolve direct edges once and propagate the two
/// independent sets to their least fixed points, preserving authored limits.
fn propagate_boundary_services(
    module: &mut terminal_psi::TerminalModule,
    updated_reach: bool,
    derived_invokes: &arena::IdSet<MachineId>,
) {
    fn merge(
        target: &mut Vec<semantic_vocabulary::ServiceId>,
        source: &[semantic_vocabulary::ServiceId],
    ) -> bool {
        if source.iter().all(|service| target.contains(service)) {
            return false;
        }
        target.extend_from_slice(source);
        target.sort_unstable();
        target.dedup();
        true
    }
    let mut edges = Vec::new();
    for slot in 0..module.machines.len() {
        let machine = &module.machines[slot];
        let reach = updated_reach && machine.declared_service_reach.is_none();
        let invokes = derived_invokes.contains(machine.id);
        if !reach && !invokes {
            continue;
        }
        let mut services = Vec::new();
        let mut entries = Vec::new();
        let mut record = |callee| {
            if let Some(target) = module.machine_position(callee)
                && slot != target
            {
                edges.push((slot, target, reach, invokes));
            }
        };
        for block in &machine.blocks {
            for operation in &block.operations {
                if let Some(callee) = operation.kind.direct_callee() {
                    record(callee);
                } else if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                    &operation.kind
                    && let Some(row) = module.boundary_machine(*boundary)
                {
                    if reach {
                        services.extend_from_slice(&row.published_service_ceiling);
                    }
                    if invokes {
                        entries.extend_from_slice(&row.published_synchronous_entries);
                    }
                }
            }
            if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator {
                record(*callee);
            } else if reach
                && let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                    &block.terminator
                && let Some(row) = module.boundary_machine(*boundary)
            {
                // External completion has no synchronous return.
                services.extend_from_slice(&row.published_service_ceiling);
            }
        }
        let machine = &mut module.machines[slot];
        merge(&mut machine.published_service_ceiling, &services);
        merge(&mut machine.published_synchronous_entries, &entries);
    }
    loop {
        let mut changed = false;
        for &(slot, target, reach, invokes) in &edges {
            let [caller, callee] = module
                .machines
                .get_disjoint_mut([slot, target])
                .expect("distinct slots in the fixed machine catalog");
            if reach {
                changed |= merge(
                    &mut caller.published_service_ceiling,
                    &callee.published_service_ceiling,
                );
            }
            if invokes {
                changed |= merge(
                    &mut caller.published_synchronous_entries,
                    &callee.published_synchronous_entries,
                );
            }
        }
        if !changed {
            break;
        }
    }
}

fn queue_native_callback_conformances(
    entry: MachineId,
    elaboration: &mut Elaboration,
    context: &context::SideTableContext<'_>,
    callbacks: &[context::LoweredNativeCallback],
    conformance_members: &[SideTableLoweredConformanceMember],
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
) -> Checked<()> {
    if callbacks.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    for callback in callbacks {
        let boundary_id = callback.inbound_boundary;
        let Some(boundary) = elaboration.module.boundary_machine(boundary_id) else {
            continue;
        };
        let member_info = conformance_members
            .iter()
            .find(|member| member.machine_id == callback.body_machine);
        let (conformance_symbol_id, provider_name, package): (
            u32,
            String,
            Option<semantic_vocabulary::PackageKeyIdentity>,
        ) = if let Some(member) = member_info {
            let conformance_name = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => conformance
                        .alias
                        .as_ref()
                        .map(|alias| alias.as_str(context.syntax).to_owned()),
                    _ => None,
                })
                .unwrap_or_else(|| format!("{}Provider", callback.inbound_owner_name));
            let package = context
                .item_for_symbol(member.conformance_symbol_id)
                .and_then(|handle| match context.syntax.items.item(handle) {
                    syntax_trees::item::Item::Conformance(conformance) => {
                        let source_id = conformance
                            .alias
                            .as_ref()
                            .unwrap_or(&conformance.trait_name)
                            .source_span()
                            .source_id;
                        sources
                            .and_then(|map| map.get(source_id))
                            .and_then(|file| file.package_identity)
                    }
                    _ => None,
                });
            (member.conformance_symbol_id, conformance_name, package)
        } else {
            (
                callback.body_machine.get() as u32,
                format!("{}Provider", callback.inbound_owner_name),
                None,
            )
        };
        let provider_declaration = identities.intern(&provider_name);
        let already_queued = elaboration.static_conformances.iter().any(|question| {
            question.implementation
                == terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                )
                && question
                    .provider
                    .as_ref()
                    .is_some_and(|provider| provider.boundary == boundary_id)
        });
        if already_queued {
            continue;
        }
        let scalar_parameters: Vec<terminal_psi::ValueDeclaration> = boundary
            .scalar_parameters
            .iter()
            .enumerate()
            .map(|(index, &scalar_type)| terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new((index as u64) + 1)
                    .expect("nonzero value id"),
                scalar_type,
                qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            })
            .collect();
        let result = match &boundary.result {
            terminal_psi::BoundaryMachineResult::Unit => terminal_psi::TerminalMachineResult::Unit,
            terminal_psi::BoundaryMachineResult::Scalar(qualified_scalar) => {
                terminal_psi::TerminalMachineResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new((scalar_parameters.len() as u64) + 1)
                        .expect("nonzero result value id"),
                    scalar_type: qualified_scalar.scalar_type,
                    qualifications: qualified_scalar.qualifications,
                })
            }
            terminal_psi::BoundaryMachineResult::Structural(structural) => {
                terminal_psi::TerminalMachineResult::Structural(
                    terminal_psi::StructuralResultDeclaration {
                        place: semantic_vocabulary::PlaceId::new(
                            (boundary.structural_parameters.len() as u64) + 1,
                        )
                        .expect("nonzero result place id"),
                        structural_type: structural.structural_type,
                        multiplicity: structural.multiplicity,
                        qualifications: structural.qualifications.clone(),
                        projected_qualifications: structural.projected_qualifications.clone(),
                        reference_sources: Vec::new(),
                    },
                )
            }
        };
        let mut ensures: Vec<terminal_psi::ContractClause> = boundary
            .scalar_ensures
            .iter()
            .enumerate()
            .map(|(index, proposition)| terminal_psi::ContractClause {
                obligation: semantic_vocabulary::ObligationId::new((index as u64) + 1)
                    .expect("nonzero obligation id"),
                proposition: proposition.clone(),
            })
            .collect();
        for guarantee in &boundary.content_guarantees {
            if let terminal_psi::BoundaryContentGuarantee::Conservation(conservation) = guarantee {
                let next_id = (ensures.len() as u64) + 1;
                ensures.push(terminal_psi::ContractClause {
                    obligation: semantic_vocabulary::ObligationId::new(next_id)
                        .expect("nonzero obligation id"),
                    proposition: semantic_vocabulary::Proposition::ContentConservation(
                        conservation.conservation.clone(),
                    ),
                });
            }
        }
        let proof = terminal_psi::MachineContract {
            id: semantic_vocabulary::ContractId::new(1).expect("nonzero contract id"),
            declaration: None,
            selected_application: None,
            parameters: scalar_parameters.clone(),
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result: result.clone(),
            result_lifetimes: None,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            declared_synchronous_entries: None,
            declared_crash_routes: None,
            declared_suspension: None,
            declared_blocking: None,
            declared_must_suspend: false,
            declared_must_block: false,
            declared_must_crash: false,
            published_may_suspend: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            published_may_block: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            closed_reach_application: None,
            published_service_ceiling: boundary.published_service_ceiling.clone(),
            published_synchronous_entries: boundary.published_synchronous_entries.clone(),
            published_writes: None,
            termination: if boundary.unconditional_termination {
                semantic_vocabulary::Termination::Terminates
            } else {
                semantic_vocabulary::Termination::NoGuarantee
            },
            content_entry_claims: Vec::new(),
            crash_routes: boundary.crash_routes.clone(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            membership_requires: boundary.membership_requires.clone(),
            membership_ensures: boundary.membership_ensures.clone(),
            termination_premises: Vec::new(),
            requires: boundary.scalar_requires.clone(),
            source_checked_requires: Vec::new(),
            ensures,
            outcome_specific_ensures: Vec::new(),
        };
        let required = terminal_check_tables::contracts::CallableHeader {
            scalar_parameters,
            parameter_order: boundary.parameter_order.clone(),
            structural_parameters: boundary.structural_parameters.clone(),
            result,
            proof,
            crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
        };
        let invocations = elaboration
            .module
            .execution
            .callables
            .boundary_envelope(boundary_id)
            .map(|envelope| envelope.invocations.clone())
            .unwrap_or_else(|| {
                boundary
                    .published_synchronous_entries
                    .iter()
                    .copied()
                    .map(terminal_psi::TerminalCallableInvocation::Service)
                    .collect()
            });
        let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
            service_reach: terminal_check_tables::contracts::StaticServiceCeiling::Closed(
                boundary.published_service_ceiling.clone(),
            ),
            invocations,
            suspends: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_suspend),
            blocks: boundary
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.source.published_may_block),
            termination: if boundary.unconditional_termination {
                terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                }
            } else {
                terminal_psi::TerminalCallableTermination::NotGuaranteed
            },
        };
        let declaration_handle = symbols::SymbolHandle::from_parts(conformance_symbol_id.max(1), 1);
        let requirement_handle =
            symbols::SymbolHandle::from_parts(callback.inbound_trait_symbol.max(1), 1);
        let source_requirement = format!(
            "{}::{}",
            callback.inbound_owner_name, callback.inbound_method_name
        );
        let source_candidate = format!("{provider_name}::{}", callback.inbound_method_name);
        elaboration.static_conformances.push(
            terminal_check_tables::contracts::StaticConformanceQuestion {
                declaration: declaration_handle,
                requirement: requirement_handle,
                application: callback.inbound_owner_name.clone(),
                implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                    callback.body_machine,
                ),
                captured_scalars: Vec::new(),
                required,
                envelope,
                provider: Some(terminal_check_tables::contracts::StaticProviderCandidate {
                    boundary: boundary_id,
                    declaration: terminal_psi::NominalDeclarationIdentity::new(
                        provider_declaration,
                    ),
                    provider_identity: provider_name,
                    source_requirement,
                    source_candidate,
                    package,
                }),
            },
        );
    }
    elaboration.module.identities = identities.build();
    let _ = entry;
    Ok(())
}

/// The storage proof needs the original declaration of each machine before
/// it can authorize decomposition of a record with a selected cleanup.
pub(crate) struct PlannedDeclaration<'source> {
    member_path: Option<String>,
    machine: MachineId, // Lowered `MachineId` that this declaration row describes.
    pub(crate) origin: Option<crate::SourceOrigin>, // Authored span of the machine name; `None` for synthetic initializer wrappers.
    pub(crate) name: &'source str, // Machine (or constant) name from `SyntaxTrees`.
    state: &'source str,           // Active state name, or `"entry"` / `"initializer"` fallback.
    nominal: Option<declarations::NominalSource>, // Package-qualified nominal path when `SourceMap` is available.
    scalar: Option<crate::declare::BoundaryDeclarationSource>, // Present only for closed, single-state, effect-free scalar bodies.
}

impl PlannedDeclaration<'_> {
    fn declaration_path(&self) -> String {
        self.member_path
            .clone()
            .unwrap_or_else(|| format!("side_table::{}#{}", self.name, self.machine.get()))
    }

    pub(crate) fn require_service_envelope(&mut self) {
        self.scalar = None;
    }

    pub(crate) fn machine_id(&self) -> MachineId {
        self.machine
    }

    pub(crate) fn is_core_synchronization(&self) -> bool {
        self.nominal
            .as_ref()
            .is_some_and(declarations::NominalSource::is_core_synchronization)
    }
    /// Grant routes and the published machine must name the same declaration.
    pub(crate) fn identities(
        &self,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> (
        terminal_psi::TerminalIdentityIndex,
        terminal_psi::TerminalIdentityIndex,
    ) {
        if let Some(source) = &self.scalar {
            return (
                identities.intern(source.semantic_identity()),
                identities.intern(&source.callable),
            );
        }
        let path = self.declaration_path();
        (
            identities.intern(&path),
            identities.intern(&format!("machine {path}")),
        )
    }

    /// Canonical `(owner, entry, semantic, callable)` strings and interned
    /// `(owner_id, callable_id)` for access-policy caller binding.
    pub(crate) fn caller_identities(
        &self,
        identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    ) -> Option<(
        String,
        String,
        String,
        String,
        terminal_psi::TerminalIdentityIndex,
        terminal_psi::TerminalIdentityIndex,
    )> {
        if let Some(source) = &self.scalar {
            let owner_str = source.machine_identity().to_owned();
            let entry_str = source.state.clone();
            let semantic_str = source.semantic_identity().to_owned();
            let callable_str = source.callable.clone();
            let owner_id = identities.intern(&owner_str);
            let callable_id = identities.intern(&callable_str);
            return Some((
                owner_str,
                entry_str,
                semantic_str,
                callable_str,
                owner_id,
                callable_id,
            ));
        }
        let nominal = self.nominal.as_ref()?;
        let owner_str = nominal.identity(None);
        let entry_str = nominal.identity(Some(self.state));
        let path = self.declaration_path();
        let callable_str = format!("machine {path}");
        let owner_id = identities.intern(&owner_str);
        let callable_id = identities.intern(&callable_str);
        Some((
            owner_str,
            entry_str,
            path,
            callable_str,
            owner_id,
            callable_id,
        ))
    }
}

pub(crate) fn publish_machine_declarations(
    declarations: &[PlannedDeclaration<'_>],
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if declarations.is_empty() {
        return Ok(());
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for declaration in declarations {
        let machine_id = declaration.machine;
        let machine_name = declaration.name;
        let state_name = declaration.state;
        let missing = || {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Machine("planned machine has no declaration row"),
            )
        };
        let signature = signatures.get(machine_id).ok_or_else(missing)?;
        let terminal_machine = module
            .machines
            .get_mut(machine_id.get() as usize - 1)
            .filter(|machine| machine.id == machine_id)
            .ok_or_else(missing)?;
        // A closed scalar body owns its complete declaration. Interning the
        // fallback rows first changes the published identity order even
        // when the body later supplies exactly the same strings.
        if let Some(source) = &declaration.scalar {
            if !terminal_machine.published_service_ceiling.is_empty()
                || !terminal_machine.published_synchronous_entries.is_empty()
            {
                return Err(refuse(
                    machine_id,
                    Construct::Machine,
                    Unserved::Contract("scalar declaration has unplanned service reach"),
                ));
            }
            terminal_machine.declaration = Some(
                crate::declare::boundary_sources::checked_declaration(
                    source,
                    signature,
                    &terminal_machine.contract,
                    &module.types.structural_types,
                    &mut identities,
                    true,
                )
                .map_err(|detail| {
                    refuse(machine_id, Construct::Machine, Unserved::Contract(detail))
                })?,
            );
            continue;
        }
        let suspends = terminal_machine.published_may_suspend;
        let blocks = terminal_machine.published_may_block;
        let (machine_identity, state_identity) = match &declaration.nominal {
            Some(source) => (
                identities.intern(&source.identity(None)),
                identities.intern(&source.identity(Some(state_name))),
            ),
            None => (
                identities.intern(machine_name),
                identities.intern(&format!("{machine_name}::{state_name}")),
            ),
        };
        // The proof roster names a concrete callable. Distinct methods,
        // states and specializations can all share the written name.
        let (semantic_identity, callable_identity) = declaration.identities(&mut identities);
        let (parameter_types, result_identity) = published_machine_types(
            terminal_machine,
            &module.types.structural_types,
            &module.execution.callables,
            &mut identities,
        )
        .ok_or_else(|| {
            refuse(
                machine_id,
                Construct::Machine,
                Unserved::Contract("machine signature has no published type identity"),
            )
        })?;
        let contract = side_table_machine_contract_commitment(
            machine_id,
            machine_name,
            state_name,
            terminal_machine.parameter_order.len(),
            suspends,
            blocks,
        );
        terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
            crypto_round: declaration
                .nominal
                .as_ref()
                .and_then(|source| source.crypto_round),
            machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
            state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic_identity,
            parameter_types,
            callable: callable_identity,
            result_type: result_identity,
            contract,
            published_may_suspend: suspends,
            published_may_block: blocks,
            specialization: None,
        });
    }
    module.identities = identities.build();
    Ok(())
}

fn scalar_identity(ty: crate::body::ValueType) -> Option<String> {
    let crate::body::ValueType::Scalar(scalar, _) = ty else {
        return None;
    };
    terminal_semantics::calls::owned_activation::scalar_identity(scalar)
}

/// A runtime signature interleaves scalar values with places. A borrowed
/// scalar is a place too. Its type is the storage row, while its access and
/// region remain on the parameter. Erased source formals have no wire slot.
fn published_machine_types(
    machine: &terminal_psi::TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Option<(
    Vec<terminal_psi::TerminalIdentityIndex>,
    terminal_psi::TerminalIdentityIndex,
)> {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::{BoundaryParameterKind, TerminalMachineResult};
    use terminal_semantics::calls::owned_activation::scalar_identity;

    let storage = |id| terminal_psi::find_structural_type(types, id).map(|row| row.identity);
    let scalar = |ty, identities: &mut terminal_psi::TerminalIdentityTableBuilder| match ty {
        ScalarType::Callable(id) => Some(callables.contract(id)?.identity),
        _ => Some(identities.intern(&scalar_identity(ty)?)),
    };
    let result = match machine.result {
        TerminalMachineResult::Scalar(value) => scalar(value.scalar_type, identities)?,
        TerminalMachineResult::Structural(ref value) => storage(value.structural_type)?,
        TerminalMachineResult::Unit => identities.intern("unit"),
    };
    let mut values = machine.parameters.iter();
    let mut places = machine.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(machine.parameter_order.len());
    for kind in &machine.parameter_order {
        parameters.push(match kind {
            BoundaryParameterKind::Scalar => scalar(values.next()?.scalar_type, identities)?,
            BoundaryParameterKind::Structural => storage(places.next()?.structural_type)?,
        });
    }
    if values.next().is_some() || places.next().is_some() {
        return None;
    }
    Some((parameters, result))
}

/// Computes a deterministic non-zero 32-byte contract commitment for a side-table-lowered
/// machine so Stage 07 `publish_checked_program` accepts its `CheckedMachineDeclaration`.
fn side_table_machine_contract_commitment(
    machine_id: MachineId,
    machine_name: &str,
    state_name: &str,
    parameter_count: usize,
    suspends: bool,
    blocks: bool,
) -> [u8; 32] {
    // Mix the 64-bit FNV-1a state across four 8-byte chunks to derive a deterministic 32-byte digest.
    let mut commitment = [0u8; 32];
    let mut state: u64 = 0xcbf2_9ce4_8422_2325 ^ machine_id.get();
    let mix = |acc: &mut u64, byte: u8| {
        *acc ^= u64::from(byte);
        *acc = acc.wrapping_mul(0x0000_0100_0000_01b3);
    };
    for &byte in machine_name.as_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, b':');
    for &byte in state_name.as_bytes() {
        mix(&mut state, byte);
    }
    for byte in (parameter_count as u64).to_le_bytes() {
        mix(&mut state, byte);
    }
    mix(&mut state, u8::from(suspends) | (u8::from(blocks) << 1));
    for chunk in 0..4 {
        mix(&mut state, chunk as u8);
        let bytes = state.to_le_bytes();
        commitment[chunk * 8..(chunk + 1) * 8].copy_from_slice(&bytes);
    }
    commitment
}

fn terminator_targets(terminator: &terminal_psi::Terminator) -> Vec<semantic_vocabulary::BlockId> {
    match terminator {
        terminal_psi::Terminator::Jump { target, .. } => vec![*target],
        terminal_psi::Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![when_true.target, when_false.target],
        terminal_psi::Terminator::StructuralCase { cases, .. } => {
            cases.iter().map(|case| case.target).collect()
        }
        _ => Vec::new(),
    }
}

fn machine_cfg_is_acyclic(machine: &terminal_psi::TerminalMachine) -> bool {
    let block_count = machine.blocks.len();
    let mut state = vec![0u8; block_count]; // 0 = unvisited, 1 = visiting, 2 = done
    fn dfs(machine: &terminal_psi::TerminalMachine, block_index: usize, state: &mut [u8]) -> bool {
        state[block_index] = 1;
        for target_id in terminator_targets(&machine.blocks[block_index].terminator) {
            if let Some(target_index) = machine
                .blocks
                .iter()
                .position(|block| block.id == target_id)
            {
                if state[target_index] == 1 {
                    return false;
                }
                if state[target_index] == 0 && !dfs(machine, target_index, state) {
                    return false;
                }
            }
        }
        state[block_index] = 2;
        true
    }
    for index in 0..block_count {
        if state[index] == 0 && !dfs(machine, index, &mut state) {
            return false;
        }
    }
    true
}

fn machine_has_only_direct_calls(machine: &terminal_psi::TerminalMachine) -> bool {
    !machine.blocks.iter().any(|block| {
        matches!(
            block.terminator,
            terminal_psi::Terminator::ExternalCompletion { .. }
        ) || block.operations.iter().any(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
            )
        })
    })
}

fn machine_direct_callees(
    machine: &terminal_psi::TerminalMachine,
) -> impl Iterator<Item = MachineId> + '_ {
    machine.blocks.iter().flat_map(|block| {
        let op_callees = block
            .operations
            .iter()
            .filter_map(|operation| match operation.kind {
                terminal_psi::OperationKind::Call { callee, .. }
                | terminal_psi::OperationKind::CallUnit { callee, .. }
                | terminal_psi::OperationKind::CallStructuralScalar { callee, .. }
                | terminal_psi::OperationKind::CallStructural { callee, .. }
                | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                    callee, ..
                } => Some(callee),
                _ => None,
            });
        let terminator_callee = match block.terminator {
            terminal_psi::Terminator::InvokeNoNormal { callee, .. } => Some(callee),
            _ => None,
        };
        op_callees.chain(terminator_callee)
    })
}

/// Lowers auxiliary Stage 06 checking forms (`GenericForms`) for primary-file
/// declarations that are not covered by concrete monomorphized runtime machines:
/// 1. `Item::Const` initializers whose record type (or nested field/element type)
///    carries standing `data requires` clauses.
/// 2. Generic `Item::Machine` templates with `const` integer parameters used as
///    parameterized integer widths (`u<N>` / `i<N>`), emitting canonical
///    `ObligationKind::IntegerWidthPositive` obligations via `lower_side_table_program`.
pub fn lower_side_table_declaration_forms(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    lower_side_table_declaration_forms_for_sources(input, target, &[])
}

pub fn lower_side_table_declaration_forms_for_sources(
    input: SideTableLoweringInput<'_>,
    target: SideTableTarget<'_>,
    user_sources: &[source_text::SourceId],
) -> Checked<Vec<terminal_check_tables::compilation::GenericForms>> {
    use crate::SourceOrigin;
    use crate::body::{
        ArmGuard, Body, RecordType, Signature, Statement, StorageShape, Target, ValueType,
    };
    use arena::IdTable;
    use semantic_vocabulary::{IntegerSign, ScalarType, StructuralTypeId, ValueId, WidthParameter};
    use syntax_trees::item::{CapabilityContractKind, Item, ProofFact, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    if !input.resolved.is_ok() || !input.typed.is_ok() || !input.prepared.is_ok() {
        return Ok(Vec::new());
    }

    let root_items: &[syntax_trees::item::ItemHandle] = &input.syntax.roots.items;
    let primary_source_id = input
        .entry_specialization
        .and_then(|spec| input.prepared.specs.get(spec.zero_based_index()))
        .and_then(|entry| {
            root_items.iter().find_map(|&handle| {
                let sym = input.resolved.item_symbol(input.dense_index, handle)?;
                if sym.raw() != entry.declaration_symbol_id {
                    return None;
                }
                match input.syntax.items.item(handle) {
                    Item::Machine(machine) => Some(machine.name.source_span().source_id),
                    _ => None,
                }
            })
        })
        .or_else(|| {
            let syntax_source_id = input.syntax.source_id;
            let owns = root_items
                .iter()
                .any(|&handle| match input.syntax.items.item(handle) {
                    Item::Machine(m) => m.name.source_span().source_id == syntax_source_id,
                    Item::Data(d) => d.name.source_span().source_id == syntax_source_id,
                    Item::Const(c) => c.name.source_span().source_id == syntax_source_id,
                    _ => false,
                });
            if owns {
                Some(syntax_source_id)
            } else {
                root_items
                    .iter()
                    .find_map(|&handle| match input.syntax.items.item(handle) {
                        Item::Machine(m) => Some(m.name.source_span().source_id),
                        Item::Data(d) => Some(d.name.source_span().source_id),
                        Item::Const(c) => Some(c.name.source_span().source_id),
                        _ => None,
                    })
            }
        });

    let primary_sid = primary_source_id;
    let is_primary_source = |sid: source_text::SourceId| -> bool {
        if !user_sources.is_empty() {
            user_sources.contains(&sid)
        } else {
            primary_sid == Some(sid)
        }
    };
    if user_sources.is_empty() && primary_sid.is_none() {
        return Ok(Vec::new());
    }

    // Fast-path scan: check whether primary file has any standing-requires data + const,
    // or any generic machine with const type parameters.
    let mut has_primary_const = false;
    let mut has_data_with_requires = false;
    let mut has_primary_conformance = false;
    let mut primary_generic_machines: Vec<(usize, syntax_trees::item::ItemHandle)> = Vec::new();

    for (idx, &handle) in root_items.iter().enumerate() {
        match input.syntax.items.item(handle) {
            Item::Const(const_def) => {
                if is_primary_source(const_def.name.source_span().source_id) {
                    has_primary_const = true;
                }
            }
            Item::Data(data_def) => {
                if !data_def.requires_facts.is_empty() {
                    has_data_with_requires = true;
                }
            }
            Item::Conformance(conformance) => {
                let conf_source = conformance
                    .alias
                    .as_ref()
                    .unwrap_or(&conformance.trait_name)
                    .source_span()
                    .source_id;
                if is_primary_source(conf_source) {
                    has_primary_conformance = true;
                }
            }
            Item::Machine(machine_def)
                if is_primary_source(machine_def.name.source_span().source_id)
                    && !machine_def.type_parameters.is_empty()
                    && input
                        .syntax
                        .items
                        .type_parameters(machine_def.type_parameters)
                        .iter()
                        .any(|tp| {
                            matches!(
                                tp.kind,
                                TypeParameterKind::Const { .. } | TypeParameterKind::Type
                            )
                        }) =>
            {
                primary_generic_machines.push((idx, handle));
            }
            _ => {}
        }
    }

    if !(has_primary_const && has_data_with_requires)
        && primary_generic_machines.is_empty()
        && !has_primary_conformance
    {
        return Ok(Vec::new());
    }

    fn attach_single_form_declaration_and_envelope(
        elaboration: &mut Elaboration,
        entry_id: MachineId,
        machine_name: &str,
        state_name: &str,
    ) {
        let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
        let machine_identity = identities.intern(machine_name);
        let state_identity = identities.intern(state_name);
        let semantic_identity = identities.intern(&format!("{machine_name}::{state_name}"));
        let callable_identity = identities.intern(&format!("callable::{machine_name}"));
        let result_identity = identities.intern("unit");
        if let Some(terminal_machine) = elaboration
            .module
            .machines
            .iter_mut()
            .find(|machine| machine.id == entry_id)
        {
            let parameter_types = (0..terminal_machine.parameter_order.len())
                .map(|index| identities.intern(&format!("param_{index}")))
                .collect();
            let contract = side_table_machine_contract_commitment(
                entry_id,
                machine_name,
                state_name,
                terminal_machine.parameter_order.len(),
                false,
                false,
            );
            terminal_machine.declaration = Some(terminal_psi::CheckedMachineDeclaration {
                crypto_round: None,
                machine: terminal_psi::NominalDeclarationIdentity::new(machine_identity),
                state: terminal_psi::NominalDeclarationIdentity::new(state_identity),
                semantic_declaration: semantic_identity,
                parameter_types,
                callable: callable_identity,
                result_type: result_identity,
                contract,
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            });
        }
        elaboration.module.identities = identities.build();
        elaboration.module.execution.callables.machine_envelopes =
            vec![Some(terminal_psi::TerminalMachineEnvelope {
                machine: entry_id,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    },
                },
            })];
    }

    let mut forms = Vec::new();
    let entry_id = MachineId::new(1).expect("entry machine id");

    // 1. Generic integer width positivity checks (`ObligationKind::IntegerWidthPositive`).
    use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
    fn collect_width_parameters(
        context: &SideTableContext<'_>,
        handle: syntax_trees::types::TypeReferenceHandle,
        const_params: &[(SymbolId, String)],
        used: &mut Vec<usize>,
    ) {
        if !handle.is_valid() {
            return;
        }
        let syntax = context.syntax;
        match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                let constructor = context
                    .resolved
                    .type_symbol(context.dense_index, handle)
                    .and_then(|symbol| context.resolved.intrinsic(symbol.raw()));
                if let (
                    Some(IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned),
                    [width],
                ) = (constructor, arg_handles)
                {
                    let selected = match syntax.type_references.type_reference(*width) {
                        TypeReferenceNode::Named(_) => {
                            context.resolved.type_symbol(context.dense_index, *width)
                        }
                        TypeReferenceNode::ConstExpression(expression) => context
                            .resolved
                            .expression_symbol(context.dense_index, *expression),
                        _ => None,
                    };
                    if let Some(symbol) = selected
                        && let Some(index) = const_params
                            .iter()
                            .position(|(binder, _)| *binder == symbol)
                        && !used.contains(&index)
                    {
                        used.push(index);
                    }
                }
                for &arg in arg_handles {
                    collect_width_parameters(context, arg, const_params, used);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                collect_width_parameters(context, *referee, const_params, used);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                collect_width_parameters(context, *base_type, const_params, used);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                collect_width_parameters(context, *element_type, const_params, used);
            }
            TypeReferenceNode::Callable { signature } => {
                let sig = syntax.items.state_signature(*signature);
                for &param_handle in syntax.items.state_parameters(sig.parameters) {
                    let param = syntax.items.state_parameter(param_handle);
                    collect_width_parameters(context, param.type_reference, const_params, used);
                }
                collect_width_parameters(context, sig.return_type, const_params, used);
            }
            _ => {}
        }
    }

    if !primary_generic_machines.is_empty() {
        let context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            fn record_width_param_symbol(
                symbol: Option<SymbolId>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if let Some(symbol) = symbol
                    && let Some(index) = const_params
                        .iter()
                        .position(|(binder, _)| *binder == symbol)
                    && !used.contains(&index)
                {
                    used.push(index);
                }
            }

            fn collect_width_parameters_in_static_arg(
                context: &SideTableContext<'_>,
                arg: &syntax_trees::expression::StaticMachineArgument,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if arg.type_reference.is_valid() {
                    collect_width_parameters(context, arg.type_reference, const_params, used);
                }
                if let Some(app) = &arg.application {
                    let is_width_ctor = context
                        .resolved
                        .static_argument_symbol(context.dense_index, arg)
                        .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
                        .is_some_and(|kind| {
                            matches!(
                                kind,
                                IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned
                            )
                        });
                    if is_width_ctor && let [width] = &app.arguments[..] {
                        if width.type_reference.is_valid() {
                            let selected = match context
                                .syntax
                                .type_references
                                .type_reference(width.type_reference)
                            {
                                TypeReferenceNode::Named(_) => context
                                    .resolved
                                    .type_symbol(context.dense_index, width.type_reference),
                                TypeReferenceNode::ConstExpression(expression) => context
                                    .resolved
                                    .expression_symbol(context.dense_index, *expression),
                                _ => None,
                            };
                            record_width_param_symbol(selected, const_params, used);
                        } else {
                            let selected = context
                                .resolved
                                .static_argument_symbol(context.dense_index, width);
                            if selected.is_some() {
                                record_width_param_symbol(selected, const_params, used);
                            } else if width.path.len() == 1 {
                                let name = width.path[0].as_str(context.syntax);
                                if let Some(index) = const_params
                                    .iter()
                                    .position(|(_, param_name)| param_name == name)
                                    && !used.contains(&index)
                                {
                                    used.push(index);
                                }
                            }
                        }
                    }
                    for sub_arg in &app.arguments {
                        collect_width_parameters_in_static_arg(
                            context,
                            sub_arg,
                            const_params,
                            used,
                        );
                    }
                }
            }

            fn collect_width_parameters_in_expr(
                context: &SideTableContext<'_>,
                handle: syntax_trees::expression::ExpressionHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::expression::ExpressionNode;
                if !handle.is_valid() {
                    return;
                }
                let syntax = context.syntax;
                match syntax.expressions.expression(handle) {
                    ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } => {
                        for arg in &app.arguments {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Call(call) => {
                        collect_width_parameters_in_expr(context, call.callee, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            call.receiver,
                            const_params,
                            used,
                        );
                        for &arg in syntax.expressions.expression_handles(call.arguments) {
                            collect_width_parameters_in_expr(context, arg, const_params, used);
                        }
                        for arg in &call.machine_arguments {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Binary(binary) => {
                        collect_width_parameters_in_expr(context, binary.left, const_params, used);
                        collect_width_parameters_in_expr(context, binary.right, const_params, used);
                    }
                    ExpressionNode::Unary(unary) => {
                        collect_width_parameters_in_expr(
                            context,
                            unary.operand,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Cast(cast) => {
                        collect_width_parameters_in_expr(context, cast.value, const_params, used);
                        collect_width_parameters(context, cast.target_type, const_params, used);
                    }
                    ExpressionNode::Indexed(indexed) => {
                        collect_width_parameters_in_expr(
                            context,
                            indexed.collection,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            indexed.index,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Member(member) => {
                        collect_width_parameters_in_expr(
                            context,
                            member.receiver,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Borrow(borrow) => {
                        collect_width_parameters_in_expr(
                            context,
                            borrow.target,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::TypeExpression(type_ref)
                    | ExpressionNode::ZeroValue(type_ref) => {
                        collect_width_parameters(context, *type_ref, const_params, used);
                    }
                    ExpressionNode::Block(block) => {
                        for &stmt in syntax.statements.block_statements(block.statements) {
                            collect_width_parameters_in_stmt(context, stmt, const_params, used);
                        }
                        collect_width_parameters_in_expr(context, block.tail, const_params, used);
                    }
                    ExpressionNode::Match(match_expr) => {
                        for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                            let capture = syntax.expressions.match_subject(capture_handle);
                            collect_width_parameters_in_expr(
                                context,
                                capture.subject,
                                const_params,
                                used,
                            );
                        }
                        for arm in syntax.expressions.match_arms(match_expr.arms) {
                            collect_width_parameters_in_expr(
                                context,
                                arm.guard,
                                const_params,
                                used,
                            );
                            collect_width_parameters_in_expr(
                                context,
                                arm.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::StructLiteral(lit) => {
                        for field in syntax.expressions.struct_fields(lit.fields) {
                            collect_width_parameters_in_expr(
                                context,
                                field.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::ArrayLiteral(elements) => {
                        for &element in syntax.expressions.expression_handles(*elements) {
                            collect_width_parameters_in_expr(context, element, const_params, used);
                        }
                    }
                    ExpressionNode::Membership(membership) => {
                        collect_width_parameters_in_expr(
                            context,
                            membership.value,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Range(range) => {
                        collect_width_parameters_in_expr(context, range.start, const_params, used);
                        collect_width_parameters_in_expr(context, range.end, const_params, used);
                    }
                    _ => {}
                }
            }

            fn collect_width_parameters_in_stmt(
                context: &SideTableContext<'_>,
                stmt_handle: syntax_trees::statement::StatementHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                let syntax = context.syntax;
                match syntax.statements.statement(stmt_handle) {
                    StatementNode::LocalData(local) => {
                        collect_width_parameters(context, local.type_reference, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            local.initial_value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Assignment(assignment) => {
                        collect_width_parameters_in_expr(
                            context,
                            assignment.target,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            assignment.value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Call(call) => {
                        collect_width_parameters_in_expr(
                            context,
                            call.expression,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                        collect_width_parameters_in_expr(
                            context,
                            proof_stmt.call,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Expression(expr) => {
                        collect_width_parameters_in_expr(context, *expr, const_params, used);
                    }
                    StatementNode::Transition(transition) => {
                        if let TransitionGuardNode::When(expr) = transition.guard {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                        if let Some(expr) = syntax
                            .statements
                            .transition_target(transition.target)
                            .expression()
                        {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                    }
                    StatementNode::Dispatch(dispatch_handle) => {
                        let dispatch = syntax.statements.dispatch(*dispatch_handle);
                        for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                            collect_width_parameters_in_expr(context, subject, const_params, used);
                        }
                        for arm in &dispatch.arms {
                            if let TransitionGuardNode::When(expr) = arm.guard {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                            if let Some(expr) =
                                syntax.statements.transition_target(arm.target).expression()
                            {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                        }
                    }
                    _ => {}
                }
            }

            fn collect_width_parameters_in_contracts(
                context: &SideTableContext<'_>,
                contracts: arena::HandleSpan<syntax_trees::declarations::CapabilityContract>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                for contract in context.syntax.items.capability_contracts(contracts) {
                    for fact in context.syntax.items.proof_facts(contract.facts) {
                        match fact {
                            ProofFact::Expression(expr) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    *expr,
                                    const_params,
                                    used,
                                );
                            }
                            ProofFact::Membership(membership) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    membership.value,
                                    const_params,
                                    used,
                                );
                                for &arg in context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(membership.domain_arguments)
                                {
                                    collect_width_parameters(context, arg, const_params, used);
                                }
                            }
                        }
                    }
                }
            }

            let mut used_width_params = Vec::new();
            collect_width_parameters_in_contracts(
                &context,
                machine_def.contracts,
                &const_params,
                &mut used_width_params,
            );
            for &state_handle in input.syntax.items.state_handles(machine_def.states) {
                let state = input.syntax.items.state(state_handle);
                collect_width_parameters_in_contracts(
                    &context,
                    state.contracts,
                    &const_params,
                    &mut used_width_params,
                );
                for &param_handle in input.syntax.items.state_parameters(state.parameters) {
                    let param = input.syntax.items.state_parameter(param_handle);
                    collect_width_parameters(
                        &context,
                        param.type_reference,
                        &const_params,
                        &mut used_width_params,
                    );
                }
                collect_width_parameters(
                    &context,
                    state.return_type,
                    &const_params,
                    &mut used_width_params,
                );
                for &stmt_handle in input.syntax.items.statements(state.statements) {
                    collect_width_parameters_in_stmt(
                        &context,
                        stmt_handle,
                        &const_params,
                        &mut used_width_params,
                    );
                }
            }
            if used_width_params.is_empty() {
                continue;
            }

            let width_count = used_width_params.len();
            let mut parameters = Vec::with_capacity(width_count * 2);
            // Static value parameters form a suffix of the parameter list (`width_count..2*width_count`).
            // Output is Unit (no scalar MachineResult), so MachineParameter { position: width_count + i }
            // receives ValueId(1 + width_count + i).
            for param_index in 0..width_count {
                let width_value = ValueId::new((width_count + param_index + 1) as u64)
                    .expect("nonzero width ValueId");
                let carrier = IntegerType::parameterized(
                    IntegerSign::Unsigned,
                    WidthParameter {
                        owner: entry_id,
                        value: width_value,
                    },
                );
                parameters.push(ValueType::plain(ScalarType::Integer(carrier)));
            }
            for _ in 0..width_count {
                parameters.push(ValueType::plain(ScalarType::Integer(u64_type)));
            }

            let mut signature = Signature::unread();
            signature.parameters = parameters.clone();
            signature.result = None;
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if let Some(&entry_state_handle) =
                input.syntax.items.state_handles(machine_def.states).first()
            {
                let entry_state = input.syntax.items.state(entry_state_handle);
                for contract in input
                    .syntax
                    .items
                    .capability_contracts(entry_state.contracts)
                {
                    if matches!(contract.kind, CapabilityContractKind::Requires) {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                }
            }
            let mut all_formal_names = vec![String::new(); width_count];
            all_formal_names.extend(
                used_width_params
                    .iter()
                    .map(|&index| const_params[index].1.clone()),
            );
            signature.requires = contracts::lower_generic_width_requires(
                &context,
                entry_id,
                &all_formal_names,
                &signature,
                &requires_facts,
            );

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let mut bodies = IdTable::default();
            bodies.push(Body {
                assembly_target_requirement: Default::default(),
                slots: parameters,
                statements: vec![Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    source: SourceOrigin::Authored(machine_def.name.source_span()),
                }],
            });
            let empty_records = IdTable::default();
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let mut elaboration = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &bodies,
                &signatures,
                &[],
                &empty_records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &[],
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            )?;
            crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)?;
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            elaboration.value_parameters =
                IdTable::from_rows([(entry_id, width_count)]).expect("dense single entry");
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: all_formal_names,
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            for (machine_id, calls) in &context.clause_calls {
                if let Some(machine) = elaboration
                    .module
                    .machines
                    .iter()
                    .find(|machine| machine.id == *machine_id)
                {
                    elaboration.clause_applications.push(
                        terminal_check_tables::program::ClauseApplications {
                            diagnostic: *machine_id,
                            inputs: machine.parameters.clone(),
                            places: machine.structural_parameters.clone(),
                            result: machine.result.clone(),
                            calls: calls.clone(),
                        },
                    );
                }
            }
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1b. Open-generic layout-query arithmetic/cast checks over rigid type parameters.
    if !primary_generic_machines.is_empty() {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use terminal_psi::LayoutMeasurement;

        fn collect_type_param_layout_queries_in_expr(
            context: &SideTableContext<'_>,
            handle: syntax_trees::expression::ExpressionHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::expression::ExpressionNode;
            if !handle.is_valid() {
                return;
            }
            let syntax = context.syntax;
            match syntax.expressions.expression(handle) {
                ExpressionNode::Call(call) => {
                    if let Some(CallRouteKind::DataLayout(query)) = context
                        .resolved
                        .call_route_for_expression(context.dense_index, handle)
                        .map(|route| route.kind)
                    {
                        let measurement = match query {
                            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
                            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
                        };
                        let args = if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = syntax.expressions.expression(call.callee)
                        {
                            &app.arguments[..]
                        } else {
                            &call.machine_arguments[..]
                        };
                        if let [operand] = args
                            && operand.application.is_none()
                        {
                            let sym = if operand.type_reference.is_valid() {
                                context
                                    .resolved
                                    .type_symbol(context.dense_index, operand.type_reference)
                            } else {
                                context
                                    .resolved
                                    .static_argument_symbol(context.dense_index, operand)
                            };
                            if let Some(sym) = sym
                                && type_params.contains(&sym)
                                && !out.contains(&(sym, measurement))
                            {
                                out.push((sym, measurement));
                            }
                        }
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.callee,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.receiver,
                        type_params,
                        out,
                    );
                    for &arg in syntax.expressions.expression_handles(call.arguments) {
                        collect_type_param_layout_queries_in_expr(context, arg, type_params, out);
                    }
                }
                ExpressionNode::Binary(binary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.left,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.right,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Unary(unary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        unary.operand,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Cast(cast) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        cast.value,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Block(block) => {
                    for &stmt in syntax.statements.block_statements(block.statements) {
                        collect_type_param_layout_queries_in_stmt(context, stmt, type_params, out);
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        block.tail,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Match(match_expr) => {
                    for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                        let capture = syntax.expressions.match_subject(capture_handle);
                        collect_type_param_layout_queries_in_expr(
                            context,
                            capture.subject,
                            type_params,
                            out,
                        );
                    }
                    for arm in syntax.expressions.match_arms(match_expr.arms) {
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.guard,
                            type_params,
                            out,
                        );
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.value,
                            type_params,
                            out,
                        );
                    }
                }
                _ => {}
            }
        }

        fn collect_type_param_layout_queries_in_stmt(
            context: &SideTableContext<'_>,
            stmt_handle: syntax_trees::statement::StatementHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::statement::{StatementNode, TransitionGuardNode};
            let syntax = context.syntax;
            match syntax.statements.statement(stmt_handle) {
                StatementNode::LocalData(local) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        local.initial_value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Assignment(assignment) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.target,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Call(call) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.expression,
                        type_params,
                        out,
                    );
                }
                StatementNode::Expression(expr) => {
                    collect_type_param_layout_queries_in_expr(context, *expr, type_params, out);
                }
                StatementNode::Transition(transition) => {
                    if let TransitionGuardNode::When(expr) = transition.guard {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                    if let Some(expr) = syntax
                        .statements
                        .transition_target(transition.target)
                        .expression()
                    {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                }
                _ => {}
            }
        }

        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params: Vec<SymbolId> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Type => {
                        input.resolved.parameter_symbol(tp.name.source_span())
                    }
                    _ => None,
                })
                .collect();
            if type_params.is_empty() {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut used_queries = Vec::new();
            for &stmt_handle in input.syntax.items.statements(entry_state.statements) {
                collect_type_param_layout_queries_in_stmt(
                    &context,
                    stmt_handle,
                    &type_params,
                    &mut used_queries,
                );
            }
            if used_queries.is_empty() {
                continue;
            }

            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(entry_id, param.type_reference, ty, &[])
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };

            let synthetic_base = parameters.len();
            let mut open_slots = Vec::with_capacity(used_queries.len());
            for (offset, &(sym, measurement)) in used_queries.iter().enumerate() {
                let slot_idx = synthetic_base + offset;
                parameters.push(u64_value_type);
                formal_names.push(format!("__layout_{offset}"));
                open_slots.push((sym, measurement, slot_idx));
            }

            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let formal_values = signature.formal_values();
            let layout_value_bindings: Vec<_> = open_slots
                .iter()
                .filter_map(|&(sym, measurement, slot_idx)| {
                    Some((sym, measurement, formal_values[slot_idx]?))
                })
                .collect();

            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            for contract in input
                .syntax
                .items
                .capability_contracts(entry_state.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            signature.requires = contracts::lower_open_generic_layout_requires(
                &context,
                entry_id,
                &formal_names,
                &signature,
                &requires_facts,
                &layout_value_bindings,
            );

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &[],
                open_slots,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1c. Open width-generic `ensures` and width-indexed domain cast checks.
    if !primary_generic_machines.is_empty() {
        let context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]);
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            if const_params.is_empty() {
                continue;
            }
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            let mut ensures_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                match contract.kind {
                    CapabilityContractKind::Requires => {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    CapabilityContractKind::Ensures => {
                        ensures_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    _ => {}
                }
            }
            let stmts = input.syntax.items.statements(entry_state.statements);

            // (a) Single-expression `u64` machine returning a const param (e.g. `width<T, const W> -> u64 ensures result == 13u64 { W }`).
            if !ensures_facts.is_empty()
                && entry_state.return_type.is_valid()
                && context.type_reference_type(entry_state.return_type)
                    == Some(typed_trees::side_table::TypeId::U64)
                && let [stmt_handle] = stmts
            {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t)
                        if matches!(
                            t.guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        match input.syntax.statements.transition_target(t.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Name {
                        members,
                        application: None,
                    } = input.syntax.expressions.expression(expr)
                    && let [ident] = input.syntax.expressions.identifier_path_members(*members)
                    && let Some(param_pos) = const_params
                        .iter()
                        .position(|(_, name)| name == ident.as_str(input.syntax))
                {
                    let formal_names: Vec<String> =
                        const_params.iter().map(|(_, n)| n.clone()).collect();
                    let parameters = vec![u64_value_type; const_params.len()];
                    let mut signature = Signature::unread();
                    signature.parameters = parameters.clone();
                    signature.result = Some(u64_value_type);
                    signature.requires = contracts::lower_generic_width_requires(
                        &context,
                        entry_id,
                        &formal_names,
                        &signature,
                        &requires_facts,
                    );
                    let formal_values = signature.formal_values();
                    let result_val = ValueId::new(1).expect("result value id");
                    let mut ensures_clauses = Vec::new();
                    for fact in &ensures_facts {
                        if let ProofFact::Expression(fact_expr) = fact
                            && let syntax_trees::expression::ExpressionNode::Binary(binary) =
                                input.syntax.expressions.expression(*fact_expr)
                            && binary.operator == syntax_trees::expression::BinaryOperator::Equal
                        {
                            let eval_side = |h: syntax_trees::expression::ExpressionHandle| -> Option<semantic_vocabulary::ScalarTerm> {
                                match input.syntax.expressions.expression(h) {
                                    syntax_trees::expression::ExpressionNode::Name { members: m, application: None } => {
                                        let [id] = input.syntax.expressions.identifier_path_members(*m) else { return None; };
                                        let s = id.as_str(input.syntax);
                                        if s == "result" {
                                            Some(semantic_vocabulary::ScalarTerm::Value {
                                                id: result_val,
                                                scalar_type: ScalarType::Integer(u64_type),
                                            })
                                        } else if let Some(pos) = formal_names.iter().position(|n| n == s) {
                                            formal_values.get(pos).copied().flatten().map(|id| {
                                                semantic_vocabulary::ScalarTerm::Value {
                                                    id,
                                                    scalar_type: ScalarType::Integer(u64_type),
                                                }
                                            })
                                        } else {
                                            None
                                        }
                                    }
                                    syntax_trees::expression::ExpressionNode::Integer(lit) => {
                                        let big = lit.value_bignum()?;
                                        semantic_vocabulary::ScalarTerm::integer_literal(u64_type, big).ok()
                                    }
                                    _ => None,
                                }
                            };
                            if let (Some(lhs), Some(rhs)) =
                                (eval_side(binary.left), eval_side(binary.right))
                                && let Ok(eq) = crate::canonical::equal(lhs, rhs, entry_id)
                            {
                                ensures_clauses.push(eq);
                            }
                        }
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = ensures_clauses;
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                            assembly_target_requirement: Default::default(),
                            slots: parameters,
                            statements: vec![Statement::Arm {
                                guard: ArmGuard::Always,
                                target: Target::Value(crate::body::Expression {
                                    call_context: None,
                                    kind: crate::body::ExpressionKind::Slot(param_pos),
                                    result: Some(u64_value_type),
                                    source: SourceOrigin::Authored(
                                        input.syntax.expressions.source_span(expr),
                                    ),
                                }),
                                source: SourceOrigin::Authored(machine_def.name.source_span()),
                            }],
                        });
                        let empty_records = IdTable::default();
                        let empty_callables = crate::callables::CallableNamespace::default();
                        let empty_boundaries =
                            crate::declare::boundaries::BoundaryNamespace::default();
                        let empty_field_openings =
                            crate::read::field_openings::FieldOpenings::default();
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            Some(entry_id),
                            &mut [],
                            &[],
                            &bodies,
                            &signatures,
                            &[],
                            &empty_records,
                            &empty_callables,
                            &empty_boundaries,
                            &empty_field_openings,
                            &[],
                            &[],
                            &[],
                            &[],
                            &[],
                            terminal_codec::TerminalPublication::Portable,
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: machine_def.name.as_str(input.syntax).to_owned(),
                                declared: Some(machine_def.name.source_span()),
                                state: String::from("entry"),
                                formals: formal_names,
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |s| s.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: machine_def.name.as_str(input.syntax).to_owned(),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }

            // (b) Width-indexed domain entry cast `x as +Tag` inside a width-generic machine.
            if let [stmt_handle] = stmts {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t)
                        if matches!(
                            t.guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        match input.syntax.statements.transition_target(t.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(cast_expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Cast(cast) =
                        input.syntax.expressions.expression(cast_expr)
                    && !cast.semantic_domain.is_empty()
                    && matches!(
                        cast.form,
                        language_core::cast_form::CastForm::Entry(entry_form)
                            if entry_form.kind == language_core::cast_form::CastEntryKind::Add
                    )
                    && let Some(symbol) = input
                        .resolved
                        .expression_symbol(input.dense_index, cast_expr)
                    && let Some(domain_name) = input.resolved.domain_name(symbol.raw())
                    && let Some(item_handle) = context.item_for_symbol(symbol.raw())
                    && let Item::Domain(domain_def) = input.syntax.items.item(item_handle)
                    && let Some(width_param_name) =
                        contracts::domain_width_param_name(&context, domain_def)
                    && const_params.len() == 1
                {
                    let formal_names = vec![const_params[0].1.clone()];
                    let parameters = vec![u64_value_type];
                    let mut signature = Signature::unread();
                    signature.parameters = parameters.clone();
                    signature.result = Some(u64_value_type);
                    signature.requires = contracts::lower_generic_width_requires(
                        &context,
                        entry_id,
                        &formal_names,
                        &signature,
                        &requires_facts,
                    );
                    let width_val = signature
                        .formal_values()
                        .first()
                        .copied()
                        .flatten()
                        .expect("width formal value id");
                    let width_term = semantic_vocabulary::ScalarTerm::Value {
                        id: width_val,
                        scalar_type: ScalarType::Integer(u64_type),
                    };
                    let const_bindings =
                        vec![(width_param_name, width_term, ScalarType::Integer(u64_type))];
                    if let Ok(clauses) = contracts::lower_domain_entry_clauses(
                        &context,
                        entry_id,
                        &[],
                        domain_def,
                        ScalarType::Integer(u64_type),
                        const_bindings,
                    ) && !clauses.is_empty()
                    {
                        let carrier_label = format!("u<{}>", const_params[0].1);
                        let stated = contracts::format_domain_membership_statement(
                            &context,
                            Some(domain_def),
                            Some(&carrier_label),
                            Some(const_params[0].1.to_string()),
                            domain_name,
                            &[],
                        );
                        let source =
                            SourceOrigin::Authored(input.syntax.expressions.source_span(cast_expr));
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                            assembly_target_requirement: Default::default(),
                            slots: parameters,
                            statements: vec![Statement::Arm {
                                guard: ArmGuard::Always,
                                target: Target::Value(crate::body::Expression {
                                    call_context: None,
                                    kind: crate::body::ExpressionKind::Establish {
                                        operand: Box::new(crate::body::Expression {
                                            call_context: None,
                                            kind: crate::body::ExpressionKind::Slot(0),
                                            result: Some(u64_value_type),
                                            source,
                                        }),
                                        clauses,
                                        const_values: Vec::new(),
                                        stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(stated),
                                    },
                                    result: Some(u64_value_type),
                                    source,
                                }),
                                source,
                            }],
                        });
                        let empty_records = IdTable::default();
                        let empty_callables = crate::callables::CallableNamespace::default();
                        let empty_boundaries =
                            crate::declare::boundaries::BoundaryNamespace::default();
                        let empty_field_openings =
                            crate::read::field_openings::FieldOpenings::default();
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            Some(entry_id),
                            &mut [],
                            &[],
                            &bodies,
                            &signatures,
                            &[],
                            &empty_records,
                            &empty_callables,
                            &empty_boundaries,
                            &empty_field_openings,
                            &[],
                            &[],
                            &[],
                            &[],
                            &[],
                            terminal_codec::TerminalPublication::Portable,
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: machine_def.name.as_str(input.syntax).to_owned(),
                                declared: Some(machine_def.name.source_span()),
                                state: String::from("entry"),
                                formals: formal_names,
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |s| s.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: machine_def.name.as_str(input.syntax).to_owned(),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }
        }
    }

    // 1d. Open carrier-family generic machine checks (e.g. `requires |integer|::is_integer::<T>()`
    //     or `requires |integer|::is_fixed_width_integer::<T>()`).
    if !primary_generic_machines.is_empty() {
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.len() != 1 || !matches!(type_params[0].kind, TypeParameterKind::Type) {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if requires_facts.is_empty() {
                continue;
            }
            fn detect_carrier_family(
                input: &SideTableLoweringInput<'_>,
                owner_source_id: source_text::SourceId,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> Option<&'static str> {
                if !expr.is_valid() || depth >= 16 {
                    return None;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        detect_carrier_family(input, owner_source_id, b.left, depth + 1).or_else(
                            || detect_carrier_family(input, owner_source_id, b.right, depth + 1),
                        )
                    }
                    syntax_trees::expression::ExpressionNode::Call(call) => {
                        let sym = input
                            .resolved
                            .expression_symbol(input.dense_index, expr)
                            .or_else(|| {
                                input
                                    .dense_index
                                    .expression_slot(expr)
                                    .and_then(|slot| input.typed.call_target_for_expression(slot))
                                    .and_then(SymbolId::new)
                            })
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        input
                                            .resolved
                                            .expression_symbol(input.dense_index, call.callee)
                                    })
                                    .flatten()
                            })?;
                        input.syntax.roots.items.iter().find_map(|&item| {
                            if input.resolved.item_symbol(input.dense_index, item) != Some(sym) {
                                return None;
                            }
                            let Item::Machine(m) = input.syntax.items.item(item) else {
                                return None;
                            };
                            if m.name.source_span().source_id == owner_source_id {
                                return None;
                            }
                            match m.name.as_str(input.syntax) {
                                "is_integer" => Some("is_integer"),
                                "is_signed_integer" => Some("is_signed_integer"),
                                "is_unsigned_integer" => Some("is_unsigned_integer"),
                                "is_fixed_width_integer" => Some("is_fixed_width_integer"),
                                _ => None,
                            }
                        })
                    }
                    _ => None,
                }
            }
            fn has_unqualified_premise(
                input: &SideTableLoweringInput<'_>,
                expr: syntax_trees::expression::ExpressionHandle,
                depth: usize,
            ) -> bool {
                if !expr.is_valid() || depth >= 16 {
                    return false;
                }
                match input.syntax.expressions.expression(expr) {
                    syntax_trees::expression::ExpressionNode::Binary(b)
                        if b.operator == syntax_trees::expression::BinaryOperator::And =>
                    {
                        has_unqualified_premise(input, b.left, depth + 1)
                            || has_unqualified_premise(input, b.right, depth + 1)
                    }
                    syntax_trees::expression::ExpressionNode::Unary(u)
                        if u.operator == syntax_trees::expression::UnaryOperator::LogicalNot =>
                    {
                        matches!(
                            input.syntax.expressions.expression(u.operand),
                            syntax_trees::expression::ExpressionNode::Member(m)
                                if m.member.as_str(input.syntax) == "qualified"
                        )
                    }
                    _ => false,
                }
            }
            let owner_source_id = machine_def.name.source_span().source_id;
            let Some(family) = requires_facts.iter().find_map(|fact| match fact {
                ProofFact::Expression(e) => detect_carrier_family(&input, owner_source_id, *e, 0),
                _ => None,
            }) else {
                continue;
            };
            let establishes_unqualified = requires_facts.iter().any(|fact| match fact {
                ProofFact::Expression(e) => has_unqualified_premise(&input, *e, 0),
                _ => false,
            });
            if !establishes_unqualified {
                let stmts = input.syntax.items.statements(entry_state.statements);
                let calls_fixed_width_query = stmts.iter().any(|&stmt| {
                    let expr = match input.syntax.statements.statement(stmt) {
                        syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                        syntax_trees::statement::StatementNode::Transition(t) => input
                            .syntax
                            .statements
                            .transition_target(t.target)
                            .expression(),
                        _ => None,
                    };
                    let Some(expr) = expr else {
                        return false;
                    };
                    let syntax_trees::expression::ExpressionNode::Call(call) =
                        input.syntax.expressions.expression(expr)
                    else {
                        return false;
                    };
                    let sym = input
                        .resolved
                        .expression_symbol(input.dense_index, expr)
                        .or_else(|| {
                            call.callee
                                .is_valid()
                                .then(|| {
                                    input
                                        .resolved
                                        .expression_symbol(input.dense_index, call.callee)
                                })
                                .flatten()
                        });
                    sym.is_some_and(|s| {
                        input.syntax.roots.items.iter().any(|&item| {
                            input.resolved.item_symbol(input.dense_index, item) == Some(s)
                                && matches!(input.syntax.items.item(item), Item::Machine(m)
                                if m.name.source_span().source_id != owner_source_id
                                    && matches!(
                                        m.name.as_str(input.syntax),
                                        "width_bits" | "min" | "max" | "is_signed"
                                    ))
                        })
                    })
                });
                if calls_fixed_width_query {
                    return Err(crate::reject(
                        entry_id,
                        SourceOrigin::Authored(machine_def.name.source_span()),
                        "integer carrier query requires `carrier().fixed_width && !carrier().qualified`",
                    ));
                }
            }

            let rep_ty = if family == "is_signed_integer" {
                typed_trees::side_table::TypeId::I8
            } else {
                typed_trees::side_table::TypeId::U8
            };
            let spec_args = [rep_ty.raw()];
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    param.type_reference,
                                    ty,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_args,
                            )
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &spec_args,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1d. Open static-callback generic template checks (requirements, ensures,
    // crash ceilings, and opaque `F::ensures(...)` result relations).
    if !primary_generic_machines.is_empty() {
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            if machine_def.bodyless || machine_def.boundary {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.is_empty()
                || !type_params
                    .iter()
                    .all(|tp| matches!(tp.kind, TypeParameterKind::Const { .. }))
            {
                continue;
            }
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let mut data_items = Vec::new();
            let mut machine_sources = Vec::new();
            let mut boundary_items = Vec::new();
            let mut nested_in_conformance = Vec::new();
            for &root_item in &input.syntax.roots.items {
                declarations::index_item_tree(
                    &mut context,
                    root_item,
                    None,
                    false,
                    &mut data_items,
                    &mut machine_sources,
                    &mut boundary_items,
                    &mut nested_in_conformance,
                );
            }
            let mut visiting_data = Vec::new();
            let mut lowered_monomorphic_data = Vec::new();
            for &(symbol_id, data_handle) in &data_items {
                let Item::Data(data_def) = input.syntax.items.item(data_handle) else {
                    continue;
                };
                if !data_def.type_parameters.is_empty()
                    || data_def.generic_instance.is_some()
                    || !is_primary_source(data_def.name.source_span().source_id)
                {
                    continue;
                }
                let _ = declarations::lower_monomorphic_data_topological(
                    &mut context,
                    entry_id,
                    symbol_id,
                    data_handle,
                    &data_items,
                    &[],
                    &mut visiting_data,
                    &mut lowered_monomorphic_data,
                );
                visiting_data.clear();
            }

            let mut binder_entries: Vec<(
                SymbolId,
                String,
                syntax_trees::item::StateSignatureHandle,
            )> = Vec::new();
            let mut all_callback_binders = true;
            for tp in type_params {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_callback_binders = false;
                    break;
                };
                let Some(param_sym) = input.resolved.parameter_symbol(tp.name.source_span()) else {
                    all_callback_binders = false;
                    break;
                };
                let Some(sig_handle) =
                    declarations::resolve_callback_bound_signature_handle(&context, type_reference)
                else {
                    all_callback_binders = false;
                    break;
                };
                binder_entries.push((
                    param_sym,
                    tp.name.as_str(input.syntax).to_owned(),
                    sig_handle,
                ));
            }
            if !all_callback_binders || binder_entries.is_empty() {
                continue;
            }

            // Build abstract requirement signatures for each static callback binder
            // (`MachineId(2)`, `MachineId(3)`, ...), keeping `MachineId(1)` for the
            // open generic template itself.
            let mut requirement_ids: Vec<MachineId> = Vec::with_capacity(binder_entries.len());
            let mut requirement_sigs: Vec<(SymbolId, String, Signature)> =
                Vec::with_capacity(binder_entries.len());
            let mut binders_ok = true;
            for (binder_offset, (param_sym, binder_name, sig_handle)) in
                binder_entries.iter().enumerate()
            {
                let req_id = MachineId::new((binder_offset as u64) + 2)
                    .expect("nonzero requirement machine id");
                let state_sig = input.syntax.items.state_signature(*sig_handle).clone();
                let param_handles = input
                    .syntax
                    .items
                    .state_parameters(state_sig.parameters)
                    .to_vec();
                let mut parameters = Vec::with_capacity(param_handles.len());
                let mut erased = Vec::new();
                let mut borrowed = Vec::new();
                let mut sig_ok = true;
                for param_handle in param_handles {
                    let param = input.syntax.items.state_parameter(param_handle);
                    let Some(raw_ty) = context.type_reference_type(param.type_reference) else {
                        sig_ok = false;
                        break;
                    };
                    let Ok(Some(value_type)) =
                        context.lower_parameter_carrier(req_id, param.type_reference, raw_ty, &[])
                    else {
                        sig_ok = false;
                        break;
                    };
                    if matches!(value_type, ValueType::Rigid(_)) {
                        sig_ok = false;
                        break;
                    }
                    let position = parameters.len();
                    if param.relevance == language_core::BindingRelevance::Erased {
                        erased.push(position);
                    }
                    let (access, is_slice_ref) =
                        if let syntax_trees::types::TypeReferenceNode::Reference {
                            access,
                            referee,
                            ..
                        } = input
                            .syntax
                            .type_references
                            .type_reference(param.type_reference)
                        {
                            let is_slice = matches!(
                                input.syntax.type_references.type_reference(*referee),
                                syntax_trees::types::TypeReferenceNode::Slice { .. }
                            );
                            (Some(*access), is_slice)
                        } else {
                            (context.reference_access(raw_ty), false)
                        };
                    if let Some(access) = access {
                        let (referent, home) = if is_slice_ref {
                            (crate::body::BorrowedReferent::Slice, None)
                        } else {
                            let home = match value_type {
                                ValueType::Scalar(scalar, qualification) => {
                                    context.intern_scalar_element_record(scalar, qualification);
                                    Some(context.scalar_home_identity(scalar, qualification))
                                }
                                _ => None,
                            };
                            (crate::body::BorrowedReferent::Value, home)
                        };
                        borrowed.push(crate::body::Borrowed {
                            position,
                            proof_fields: Vec::new(),
                            access,
                            referent,
                            regions: crate::body::Regions::NONE,
                            home,
                        });
                    }
                    parameters.push(value_type);
                }
                if !sig_ok {
                    binders_ok = false;
                    break;
                }
                let result = if state_sig.return_type.is_valid() {
                    let Some(ret_ty) = context.type_reference_type(state_sig.return_type) else {
                        binders_ok = false;
                        break;
                    };
                    let Ok(lowered) = context.lower_type_for_reference(
                        req_id,
                        state_sig.return_type,
                        ret_ty,
                        &[],
                    ) else {
                        binders_ok = false;
                        break;
                    };
                    if matches!(lowered, Some(ValueType::Rigid(_))) {
                        binders_ok = false;
                        break;
                    }
                    lowered
                } else {
                    None
                };
                let reaches = if !state_sig.service_reaches.is_empty() {
                    crate::body::Ceiling::Authored(
                        context.lower_service_reaches(state_sig.service_reaches),
                    )
                } else if !state_sig.service_reach_keyword_source_spans.is_empty() {
                    crate::body::Ceiling::Authored(Vec::new())
                } else {
                    crate::body::Ceiling::Inferred
                };
                let mut req_sig = crate::body::Signature {
                    operational: crate::body::OperationalCeilings {
                        suspension: Some(state_sig.suspends),
                        blocking: Some(state_sig.blocks),
                        must_suspend: state_sig.suspend_modality
                            == language_core::OperationalModality::Must,
                        must_block: state_sig.block_modality
                            == language_core::OperationalModality::Must,
                        must_crash: false,
                    },
                    parameters,
                    erased,
                    borrowed,
                    result,
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    termination_premises: Vec::new(),
                    content_ensures: Vec::new(),
                    requires: Vec::new(),
                    ensures: Vec::new(),
                    crashes: crate::body::CrashCeiling::DeclaredNone,
                    reaches,
                    invokes: crate::body::Ceiling::Authored(Vec::new()),
                    // On an open callback template, termination premises on a `terminates?`
                    // callback are discharged at each specialization site via
                    // `CallbackDependencies::has_unmet_termination_premise`; treating the
                    // abstract binder as terminating here keeps template checking focused
                    // on fixed non-terminating calls and logical/crash contracts.
                    termination: crate::body::Termination::Promised,
                    ranking: None,
                };
                if contracts::lower_state_signature_contracts(
                    &mut context,
                    req_id,
                    &[],
                    *sig_handle,
                    &mut req_sig,
                    None,
                )
                .is_err()
                {
                    binders_ok = false;
                    break;
                }
                requirement_ids.push(req_id);
                requirement_sigs.push((*param_sym, binder_name.clone(), req_sig.clone()));
                context
                    .open_callback_binders
                    .push((*param_sym, req_id, req_sig));
            }
            if !binders_ok {
                continue;
            }

            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let owner_symbol = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            let Ok(owner_sig) = declarations::lower_machine_signature(
                &mut context,
                entry_id,
                None,
                owner_symbol,
                machine_def,
                Some(&entry_state),
            ) else {
                continue;
            };
            let mut signatures = IdTable::default();
            signatures.push(owner_sig);
            for (_, _, req_sig) in &requirement_sigs {
                signatures.push(req_sig.clone());
            }

            let (requires_texts, ensures_texts) = context.take_machine_contract_texts(entry_id);
            let formal_names: Vec<String> = input
                .syntax
                .items
                .state_parameters(entry_state.parameters)
                .iter()
                .map(|&param_handle| {
                    input
                        .syntax
                        .items
                        .state_parameter(param_handle)
                        .name
                        .as_str(input.syntax)
                        .to_owned()
                })
                .collect();
            let mut owner_names = terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                requires: requires_texts,
                ensures: ensures_texts,
                ..Default::default()
            };
            let Ok(owner_body) = bodies::lower_open_generic_callback_body(
                &mut context,
                &signatures,
                entry_id,
                handle,
                &entry_state,
                &mut owner_names,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(owner_body);
            for (_, _, req_sig) in &requirement_sigs {
                check_bodies.push(Body {
                    assembly_target_requirement: Default::default(),
                    slots: req_sig.parameters.clone(),
                    statements: Vec::new(),
                });
            }

            let mut planned_declarations = Vec::with_capacity(1 + requirement_sigs.len());
            planned_declarations.push(PlannedDeclaration {
                member_path: None,
                machine: entry_id,
                origin: Some(SourceOrigin::Authored(machine_def.name.source_span())),
                name: machine_def.name.as_str(input.syntax),
                state: "entry",
                scalar: None,
                nominal: None,
            });
            for (offset, (_, binder_name, _)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                planned_declarations.push(PlannedDeclaration {
                    member_path: None,
                    machine: req_id,
                    origin: None,
                    name: binder_name.as_str(),
                    state: "entry",
                    scalar: None,
                    nominal: None,
                });
            }

            let empty_callables = crate::callables::CallableNamespace::default();
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program_with_options(
                None,
                &mut planned_declarations,
                &context.scalar_applications,
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &requirement_ids,
                None,
                &empty_callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            // Register any services referenced by the open template or its binder
            // requirements (e.g. `reaches Clock`) so Stage 06's envelope validator
            // finds every `ServiceId` in `module.interfaces.services`.
            if !context.service_keys.is_empty() {
                let mut svc_identities =
                    std::mem::take(&mut elaboration.module.identities).into_builder();
                for (index, key) in context.service_keys.iter().enumerate() {
                    let svc_id = semantic_vocabulary::ServiceId::new((index as u64) + 1)
                        .expect("nonzero service id");
                    let name = match key {
                        context::ServiceKey::Declaration(owner)
                        | context::ServiceKey::Applied(owner, _) => context
                            .item_for_symbol(owner.raw())
                            .and_then(|item| match input.syntax.items.item(item) {
                                Item::Trait(trait_def) => {
                                    Some(trait_def.name.as_str(input.syntax).to_owned())
                                }
                                _ => None,
                            })
                            .unwrap_or_else(|| format!("service#{}", svc_id.get())),
                        context::ServiceKey::Intrinsic(intrinsic) => intrinsic.name().to_owned(),
                        context::ServiceKey::Unresolved(_) => format!("service#{}", svc_id.get()),
                    };
                    let identity = svc_identities.intern(&name);
                    elaboration
                        .module
                        .interfaces
                        .services
                        .push(terminal_psi::ServiceDeclaration {
                            id: svc_id,
                            identity,
                            parents: Vec::new(),
                        });
                }
                elaboration.module.identities = svc_identities.build();
            }
            // Attach opaque callback result-relation equations (`F::ensures(args..., result)`)
            // as `AppliedOperation` rows on `entry_id` so every call to `F` establishes
            // `F::ensures(actuals..., call_result)` in Stage 06.
            let mut applied_ops = Vec::new();
            for (offset, (binder_sym, _, req_sig)) in requirement_sigs.iter().enumerate() {
                let req_id = requirement_ids[offset];
                if !req_sig.erased.is_empty()
                    || req_sig.borrowed.iter().any(|b| b.access.is_exclusive())
                {
                    continue;
                }
                let mut values = Vec::new();
                let mut scalar_count = 0u64;
                let mut place_count = 0u64;
                let mut ok = true;
                for (position, &ty) in req_sig.parameters.iter().enumerate() {
                    if req_sig.borrowed(position).is_some() {
                        let Ok(record) = contracts::callback_subject_record_type(
                            &context, entry_id, req_sig, position, ty,
                        ) else {
                            ok = false;
                            break;
                        };
                        place_count += 1;
                        let place =
                            semantic_vocabulary::PlaceId::new(place_count).expect("nonzero place");
                        values.push(semantic_vocabulary::ClauseValue {
                            carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                            operand: semantic_vocabulary::ClauseOperand::Input(
                                semantic_vocabulary::StructuralCaseSubject::new(place, Vec::new()),
                            ),
                        });
                    } else {
                        match ty {
                            ValueType::Scalar(scalar_type, _) => {
                                scalar_count += 1;
                                let value = semantic_vocabulary::ValueId::new(scalar_count)
                                    .expect("nonzero value");
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(
                                        scalar_type,
                                    ),
                                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                                        semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                    ),
                                });
                            }
                            ValueType::Record(record, _, _) => {
                                place_count += 1;
                                let place = semantic_vocabulary::PlaceId::new(place_count)
                                    .expect("nonzero place");
                                values.push(semantic_vocabulary::ClauseValue {
                                    carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                    operand: semantic_vocabulary::ClauseOperand::Input(
                                        semantic_vocabulary::StructuralCaseSubject::new(
                                            place,
                                            Vec::new(),
                                        ),
                                    ),
                                });
                            }
                            ValueType::Rigid(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if !ok {
                    continue;
                }
                if let Some(result_ty) = req_sig.result {
                    match result_ty {
                        ValueType::Scalar(scalar_type, _) => {
                            let value = semantic_vocabulary::ValueId::new(scalar_count + 1)
                                .expect("nonzero result value");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Scalar(scalar_type),
                                operand: semantic_vocabulary::ClauseOperand::Scalar(
                                    semantic_vocabulary::ScalarTerm::value(value, scalar_type),
                                ),
                            });
                        }
                        ValueType::Record(record, _, _) => {
                            let place = semantic_vocabulary::PlaceId::new(place_count + 1)
                                .expect("nonzero result place");
                            values.push(semantic_vocabulary::ClauseValue {
                                carrier: semantic_vocabulary::ClauseCarrier::Structural(record),
                                operand: semantic_vocabulary::ClauseOperand::Input(
                                    semantic_vocabulary::StructuralCaseSubject::new(
                                        place,
                                        Vec::new(),
                                    ),
                                ),
                            });
                        }
                        ValueType::Rigid(_) => continue,
                    }
                }
                let Ok(arg_count) = u32::try_from(values.len()) else {
                    continue;
                };
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: semantic_vocabulary::ClauseOperand::Application {
                        declaration: contracts::callback_result_relation_declaration(*binder_sym),
                        arguments: (0..arg_count).collect(),
                    },
                });
                values.push(semantic_vocabulary::ClauseValue {
                    carrier: semantic_vocabulary::ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: semantic_vocabulary::ClauseOperand::Scalar(
                        semantic_vocabulary::ScalarTerm::Boolean(true),
                    ),
                });
                applied_ops.push(terminal_check_tables::AppliedOperation {
                    callee: req_id,
                    site: None,
                    statement: semantic_vocabulary::Proposition::DeclarationIdentity(
                        semantic_vocabulary::ClauseIdentity {
                            values,
                            left: arg_count,
                            right: arg_count + 1,
                        },
                    ),
                });
            }
            if let Some(owner_tables) = elaboration.tables.machines.get_mut(entry_id) {
                owner_tables.applied_operations.extend(applied_ops);
            }
            // Populate machine envelopes and static_reach_parameters so Stage 06
            // admits silent callback termination premises on open templates.
            let mut envelopes = Vec::with_capacity(elaboration.module.machines.len());
            for machine in &elaboration.module.machines {
                let termination = if machine.contract.termination
                    == semantic_vocabulary::Termination::Terminates
                {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                };
                envelopes.push(Some(terminal_psi::TerminalMachineEnvelope {
                    machine: machine.id,
                    envelope: terminal_psi::TerminalCallableEnvelope {
                        service_reach: machine.published_service_ceiling.clone(),
                        invocations: machine
                            .published_synchronous_entries
                            .iter()
                            .copied()
                            .map(terminal_psi::TerminalCallableInvocation::Service)
                            .collect(),
                        suspends: machine.published_may_suspend,
                        blocks: machine.published_may_block,
                        termination,
                    },
                }));
            }
            elaboration.module.execution.callables.machine_envelopes = envelopes;

            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(owner_names);
            for (_, binder_name, _) in &requirement_sigs {
                names.push(terminal_check_tables::names::MachineNames {
                    machine: binder_name.clone(),
                    state: String::from("entry"),
                    ..Default::default()
                });
            }
            elaboration.names = names;
            elaboration.callback_bound_violations = context.callback_bound_violations.clone();
            elaboration.boundary_display_names = context.boundary_display_names.clone();
            elaboration
                .boundary_display_names
                .sort_unstable_by_key(|(id, _)| *id);

            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(owner_symbol),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1e. Open generic declaration checks for finite structural `const` parameters
    // (`machine choose<const Plan: Storage>() -> u32 ensures ...`) so checking one closed
    // specialization never discharges the generic body across all cases of `Storage`, and
    // for boundary-trait provider members with callback binders so a provider cannot call
    // its worker outside the trait's public callback contract.
    {
        let entry_id = MachineId::new(1).expect("nonzero machine id");
        for &(idx, handle) in &primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let has_ensures = input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
                .any(|c| matches!(c.kind, CapabilityContractKind::Ensures));
            if !has_ensures {
                continue;
            }
            let type_params = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters);
            if type_params.is_empty()
                || !type_params
                    .iter()
                    .all(|tp| matches!(tp.kind, TypeParameterKind::Const { .. }))
            {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            for &root_h in root_items {
                if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                    context.bind_symbol_item(sym.raw(), root_h);
                }
            }
            let mut enum_const_params: Vec<(Option<u32>, String, ValueType)> = Vec::new();
            let mut all_finite_enums = true;
            for tp in type_params {
                let TypeParameterKind::Const { type_reference } = tp.kind else {
                    all_finite_enums = false;
                    break;
                };
                let Some(ty_id) = context.type_reference_type(type_reference) else {
                    all_finite_enums = false;
                    break;
                };
                let Some(row) = input.typed.type_pool.row(ty_id) else {
                    all_finite_enums = false;
                    break;
                };
                if row.kind != typed_trees::TypeKind::Data {
                    all_finite_enums = false;
                    break;
                }
                let is_nullary_sum = context.item_for_symbol(row.data_first).is_some_and(|h| {
                    matches!(input.syntax.items.item(h), Item::Data(data)
                    if data.type_parameters.is_empty() && {
                        let members = input.syntax.items.data_members(data.members);
                        !members.is_empty()
                            && members.iter().all(|m| {
                                matches!(
                                    m,
                                    syntax_trees::item::DataMember::Variant(v)
                                        if v.payload.is_empty()
                                )
                            })
                    })
                });
                if !is_nullary_sum {
                    all_finite_enums = false;
                    break;
                }
                let Ok(Some(val_ty)) =
                    context.lower_type_for_reference(entry_id, type_reference, ty_id, &[])
                else {
                    all_finite_enums = false;
                    break;
                };
                let sym = input
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .map(SymbolId::raw);
                enum_const_params.push((sym, tp.name.as_str(input.syntax).to_owned(), val_ty));
            }
            if !all_finite_enums || enum_const_params.is_empty() {
                continue;
            }
            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(entry_id, param.type_reference, ty, &[])
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let mut extra_formals = Vec::with_capacity(enum_const_params.len());
            for (sym, name, val_ty) in enum_const_params {
                parameters.push(val_ty);
                formal_names.push(name.clone());
                extra_formals.push((sym, name));
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Ok(ret) = context
                    .type_reference_type(entry_state.return_type)
                    .map(|ty| {
                        context.lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                    })
                    .transpose()
                else {
                    continue;
                };
                ret.flatten()
            } else {
                None
            };
            let mut signature = Signature::unread();
            signature.parameters = parameters;
            signature.result = result_type;
            let _ = contracts::lower_machine_contracts(
                &mut context,
                entry_id,
                None,
                &[],
                machine_def,
                Some(&entry_state),
                &mut signature,
            );
            // Only emit when at least one contract clause lowered onto `signature`.
            let dummy_spec = vec![typed_trees::TypeId::U32.raw(); type_params.len()];
            if signature.ensures.is_empty() {
                let _ = contracts::lower_machine_contracts(
                    &mut context,
                    entry_id,
                    None,
                    &dummy_spec,
                    machine_def,
                    Some(&entry_state),
                    &mut signature,
                );
            }
            if signature.ensures.is_empty() {
                continue;
            }
            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body_with_formals(
                &mut context,
                &signatures,
                entry_id,
                context::MachineSource::Item(handle),
                &entry_state,
                &[],
                &extra_formals,
                Vec::new(),
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
            let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                Some(entry_id),
                &mut [],
                &[],
                &check_bodies,
                &signatures,
                &[],
                &context.records,
                &context.callables,
                &empty_boundaries,
                &empty_field_openings,
                &[],
                &context.nominal,
                &[],
                &[],
                &[],
                terminal_codec::TerminalPublication::Portable,
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration).is_err() {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(terminal_check_tables::names::MachineNames {
                machine: machine_def.name.as_str(input.syntax).to_owned(),
                declared: Some(machine_def.name.source_span()),
                state: String::from("entry"),
                formals: formal_names,
                ..Default::default()
            });
            elaboration.names = names;
            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |s| s.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: machine_def.name.as_str(input.syntax).to_owned(),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }

        // Open check for boundary-trait provider conformance members whose trait requirement
        // declares a callback binder with authored contracts (`requires` / `ensures`): check the
        // provider member's body using the trait's public callback contract so a provider cannot
        // weaken its binder and call the worker outside the public contract.
        for (idx, &conf_handle) in root_items.iter().enumerate() {
            let Item::Conformance(conformance) = input.syntax.items.item(conf_handle) else {
                continue;
            };
            let conf_source = conformance
                .alias
                .as_ref()
                .unwrap_or(&conformance.trait_name)
                .source_span()
                .source_id;
            if !is_primary_source(conf_source) {
                continue;
            }
            let Some(conf_sym) = input.resolved.item_symbol(input.dense_index, conf_handle) else {
                continue;
            };
            let Some(trait_sym) = input.resolved.conformance_trait(conf_sym) else {
                continue;
            };
            let Some(trait_def) = root_items.iter().find_map(|&item| {
                if input.resolved.item_symbol(input.dense_index, item) != Some(trait_sym) {
                    return None;
                }
                match input.syntax.items.item(item) {
                    Item::Trait(trait_def) if trait_def.is_boundary => Some(trait_def),
                    _ => None,
                }
            }) else {
                continue;
            };
            let trait_sigs = input.syntax.items.state_signatures(trait_def.machines);
            for (member_index, member) in input
                .syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                let syntax_trees::item::ConformanceMember::Machine(member_machine) = member else {
                    continue;
                };
                let member_name = member_machine.name.as_str(input.syntax);
                let Some(&trait_sig_handle) = trait_sigs.iter().find(|&&sig_h| {
                    input
                        .syntax
                        .items
                        .state_signature(sig_h)
                        .name
                        .as_str(input.syntax)
                        == member_name
                }) else {
                    continue;
                };
                let trait_sig = input.syntax.items.state_signature(trait_sig_handle);
                let trait_tparams = input
                    .syntax
                    .items
                    .type_parameters(trait_sig.type_parameters);
                let member_tparams = input
                    .syntax
                    .items
                    .type_parameters(member_machine.type_parameters);
                if trait_tparams.len() != member_tparams.len() || trait_tparams.is_empty() {
                    continue;
                }
                let state_handles = input.syntax.items.state_handles(member_machine.states);
                if state_handles.len() != 1 {
                    continue;
                }
                let entry_state = input.syntax.items.state(state_handles[0]).clone();
                let mut context = SideTableContext::new(
                    input.syntax,
                    input.dense_index,
                    input.resolved,
                    input.typed,
                    input.prepared,
                );
                context.target = target;
                context.active_type_parameters = Some(member_machine.type_parameters);
                for &root_h in root_items {
                    if let Some(sym) = input.resolved.item_symbol(input.dense_index, root_h) {
                        context.bind_symbol_item(sym.raw(), root_h);
                    }
                }
                let spec_args: Vec<u32> = member_tparams
                    .iter()
                    .map(|tp| match tp.kind {
                        TypeParameterKind::Type => typed_trees::TypeId::U32.raw(),
                        _ => typed_trees::TypeId::U32.raw(),
                    })
                    .collect();
                let mut callback_formals: Vec<(Option<u32>, String, ValueType)> = Vec::new();
                for (trait_tp, member_tp) in trait_tparams.iter().zip(member_tparams.iter()) {
                    let TypeParameterKind::Const {
                        type_reference: trait_cb_ref,
                    } = trait_tp.kind
                    else {
                        continue;
                    };
                    let cb_sig_handle =
                        match input.syntax.type_references.type_reference(trait_cb_ref) {
                            TypeReferenceNode::Callable { signature } => Some(*signature),
                            TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                                input
                                    .resolved
                                    .type_symbol(input.dense_index, trait_cb_ref)
                                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                                    .and_then(|item| match input.syntax.items.item(item) {
                                        Item::TypeAlias(alias) => {
                                            let exp = if alias.expansion.is_valid() {
                                                alias.expansion
                                            } else {
                                                alias.authored_expansion
                                            };
                                            match input.syntax.type_references.type_reference(exp) {
                                                TypeReferenceNode::Callable { signature } => {
                                                    Some(*signature)
                                                }
                                                _ => None,
                                            }
                                        }
                                        _ => None,
                                    })
                            }
                            _ => None,
                        };
                    let Some(sig_handle) = cb_sig_handle else {
                        continue;
                    };
                    if input
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .contracts
                        .is_empty()
                    {
                        continue;
                    }
                    let lowered_from_ref = context
                        .type_reference_type(trait_cb_ref)
                        .and_then(|cb_ty_id| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    trait_cb_ref,
                                    cb_ty_id,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                        .filter(|val_ty| match val_ty {
                            ValueType::Scalar(ScalarType::Callable(contract_id), _) => context
                                .callables
                                .contracts
                                .get(*contract_id)
                                .is_some_and(|contract| !contract.signature.requires.is_empty()),
                            _ => false,
                        });
                    let cb_val_ty = if let Some(val_ty) = lowered_from_ref {
                        val_ty
                    } else {
                        let state_sig = input.syntax.items.state_signature(sig_handle);
                        let mut cb_params = Vec::new();
                        let mut cb_ok = true;
                        for &param_handle in
                            input.syntax.items.state_parameters(state_sig.parameters)
                        {
                            let param = input.syntax.items.state_parameter(param_handle);
                            if param.relevance == language_core::BindingRelevance::Erased {
                                continue;
                            }
                            let param_ty = context
                                .type_reference_type(param.type_reference)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            param.type_reference,
                                            ty,
                                            &spec_args,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(entry_id, typed_trees::TypeId::U32, &spec_args)
                                        .ok()
                                        .flatten()
                                });
                            if let Some(vt) = param_ty {
                                cb_params.push(vt);
                            } else {
                                cb_ok = false;
                                break;
                            }
                        }
                        if !cb_ok {
                            continue;
                        }
                        let cb_result = if state_sig.return_type.is_valid() {
                            context
                                .type_reference_type(state_sig.return_type)
                                .and_then(|ty| {
                                    context
                                        .lower_type_for_reference(
                                            entry_id,
                                            state_sig.return_type,
                                            ty,
                                            &spec_args,
                                        )
                                        .ok()
                                        .flatten()
                                })
                                .or_else(|| {
                                    context
                                        .lower_type(entry_id, typed_trees::TypeId::U32, &spec_args)
                                        .ok()
                                        .flatten()
                                })
                        } else {
                            None
                        };
                        let mut contract_sig = Signature::unread();
                        contract_sig.parameters = cb_params;
                        contract_sig.result = cb_result;
                        contract_sig.operational.suspension = Some(false);
                        contract_sig.operational.blocking = Some(false);
                        contract_sig.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                        contract_sig.reaches = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.invokes = crate::body::Ceiling::Authored(Vec::new());
                        contract_sig.termination = crate::body::Termination::Promised;
                        let Ok(requires_origins) = contracts::lower_state_signature_contracts(
                            &mut context,
                            entry_id,
                            &spec_args,
                            sig_handle,
                            &mut contract_sig,
                            None,
                        ) else {
                            continue;
                        };
                        if contract_sig.requires.is_empty() {
                            continue;
                        }
                        let contract_id = context.intern_callable_contract(
                            format!("trait_cb#{idx}_{member_index}"),
                            contract_sig,
                            requires_origins,
                            Vec::new(),
                        );
                        context
                            .contract_signatures
                            .insert(contract_id.get(), sig_handle);
                        ValueType::plain(ScalarType::Callable(contract_id))
                    };
                    let member_sym = input
                        .resolved
                        .parameter_symbol(member_tp.name.source_span())
                        .map(SymbolId::raw);
                    callback_formals.push((
                        member_sym,
                        member_tp.name.as_str(input.syntax).to_owned(),
                        cb_val_ty,
                    ));
                }
                if callback_formals.is_empty() {
                    continue;
                }
                let mut parameters = Vec::new();
                let mut formal_names = Vec::new();
                let mut params_ok = true;
                for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                    let param = input.syntax.items.state_parameter(param_handle);
                    let Some(param_ty) = context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(
                                    entry_id,
                                    param.type_reference,
                                    ty,
                                    &spec_args,
                                )
                                .ok()
                                .flatten()
                        })
                    else {
                        params_ok = false;
                        break;
                    };
                    parameters.push(param_ty);
                    formal_names.push(param.name.as_str(input.syntax).to_owned());
                }
                if !params_ok {
                    continue;
                }
                let base_param_count = parameters.len();
                let mut extra_formals = Vec::with_capacity(callback_formals.len());
                for (sym, name, val_ty) in callback_formals {
                    parameters.push(val_ty);
                    formal_names.push(name.clone());
                    extra_formals.push((sym, name));
                }
                let callback_invocations: Vec<terminal_psi::TerminalCallableInvocation> =
                    (base_param_count..parameters.len())
                        .map(|param_index| {
                            terminal_psi::TerminalCallableInvocation::Parameter(param_index as u32)
                        })
                        .collect();
                let result_type = if entry_state.return_type.is_valid() {
                    let Ok(ret) = context
                        .type_reference_type(entry_state.return_type)
                        .map(|ty| {
                            context.lower_type_for_reference(
                                entry_id,
                                entry_state.return_type,
                                ty,
                                &spec_args,
                            )
                        })
                        .transpose()
                    else {
                        continue;
                    };
                    ret.flatten()
                } else {
                    None
                };
                let mut signature = Signature::unread();
                signature.parameters = parameters;
                signature.result = result_type;
                signature.operational.suspension = Some(false);
                signature.operational.blocking = Some(false);
                signature.crashes = crate::body::CrashCeiling::Authored(Vec::new());
                signature.reaches = crate::body::Ceiling::Authored(Vec::new());
                signature.invokes = crate::body::Ceiling::Inferred;
                signature.termination = crate::body::Termination::Promised;
                let mut contract_spec_args = Vec::with_capacity(
                    input
                        .syntax
                        .items
                        .type_parameters(conformance.type_parameters)
                        .len()
                        + spec_args.len(),
                );
                for conf_tp in input
                    .syntax
                    .items
                    .type_parameters(conformance.type_parameters)
                {
                    let _ = conf_tp;
                    contract_spec_args.push(typed_trees::TypeId::U32.raw());
                }
                contract_spec_args.extend_from_slice(&spec_args);
                if contracts::lower_machine_contracts(
                    &mut context,
                    entry_id,
                    Some(conf_handle),
                    &contract_spec_args,
                    member_machine,
                    Some(&entry_state),
                    &mut signature,
                )
                .is_err()
                {
                    continue;
                }
                let mut signatures = IdTable::default();
                signatures.push(signature);
                let Ok(body) = bodies::lower_open_generic_layout_body_with_formals(
                    &mut context,
                    &signatures,
                    entry_id,
                    context::MachineSource::ConformanceMember {
                        conformance_item: conf_handle,
                        member_index,
                    },
                    &entry_state,
                    &spec_args,
                    &extra_formals,
                    Vec::new(),
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
                let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    Some(entry_id),
                    &mut [],
                    &[],
                    &check_bodies,
                    &signatures,
                    &[],
                    &context.records,
                    &context.callables,
                    &empty_boundaries,
                    &empty_field_openings,
                    &[],
                    &context.nominal,
                    &[],
                    &[],
                    &[],
                    terminal_codec::TerminalPublication::Portable,
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)
                    .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    member_name,
                    "entry",
                );
                // The synthetic open-check form materializes static callback
                // binders as trailing parameters, so allow invoking only those
                // callback parameters in this synthetic envelope.
                if let Some(Some(machine_envelope)) = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelopes
                    .first_mut()
                {
                    machine_envelope.envelope.invocations = callback_invocations;
                }
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(terminal_check_tables::names::MachineNames {
                    machine: member_name.to_owned(),
                    declared: Some(member_machine.name.source_span()),
                    state: String::from("entry"),
                    formals: formal_names,
                    ..Default::default()
                });
                elaboration.names = names;
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(
                        conf_sym.raw().wrapping_add(idx as u32 + 1),
                    ),
                    name: member_name.to_owned(),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }

    // 2. Primary-file `Item::Const` standing `data requires` checks.
    if has_primary_const && has_data_with_requires {
        let mut context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        context.target = target;
        if lower_declarations_and_signatures(
            &mut context,
            input.entry_specialization,
            &[],
            &[],
            &[],
            &[],
            true,
        )
        .is_ok()
        {
            fn record_has_standing_requires(
                records: &IdTable<StructuralTypeId, RecordType>,
                record_id: StructuralTypeId,
                visited: &mut Vec<StructuralTypeId>,
            ) -> bool {
                if visited.contains(&record_id) {
                    return false;
                }
                visited.push(record_id);
                let Some(record) = records.get(record_id) else {
                    return false;
                };
                if !record.requires.is_empty() {
                    return true;
                }
                match &record.shape {
                    StorageShape::Record(fields) => fields.iter().any(|field| {
                        matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                    }),
                    StorageShape::FixedArray { element, .. } => {
                        record_has_standing_requires(records, *element, visited)
                    }
                    StorageShape::Sum(cases) => cases.iter().any(|case| {
                        case.fields.iter().any(|field| {
                            matches!(field.value_type, ValueType::Record(child, _, _) if record_has_standing_requires(records, child, visited))
                        })
                    }),
                    _ => false,
                }
            }

            let const_items: Vec<(usize, syntax_trees::item::ItemHandle)> = root_items
                .iter()
                .enumerate()
                .filter_map(|(idx, &handle)| match input.syntax.items.item(handle) {
                    Item::Const(const_def)
                        if is_primary_source(const_def.name.source_span().source_id) =>
                    {
                        Some((idx, handle))
                    }
                    _ => None,
                })
                .collect();

            for (idx, handle) in const_items {
                let Item::Const(const_def) = input.syntax.items.item(handle) else {
                    continue;
                };
                let value_expr = const_def.value();
                if !value_expr.is_valid() {
                    continue;
                }
                let const_type = context
                    .type_reference_type(const_def.type_reference)
                    .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    .or_else(|| {
                        context
                            .effective_expression_type(None, value_expr)
                            .and_then(|ty| context.lower_type(entry_id, ty, &[]).ok().flatten())
                    });
                let Some(const_value_type) = const_type else {
                    continue;
                };
                let ValueType::Record(record_id, _, _) = const_value_type else {
                    continue;
                };
                let mut visited = Vec::new();
                if !record_has_standing_requires(&context.records, record_id, &mut visited) {
                    continue;
                }

                let mut signatures = IdTable::default();
                let mut const_sig = Signature::unread();
                const_sig.result = Some(const_value_type);
                signatures.push(const_sig);
                let Ok(body) = bodies::lower_const_initializer_body(
                    &mut context,
                    &signatures,
                    entry_id,
                    handle,
                    value_expr,
                    const_value_type,
                ) else {
                    continue;
                };
                let mut check_bodies = IdTable::default();
                check_bodies.push(body);
                let empty_callables = crate::callables::CallableNamespace::default();
                let empty_boundaries = crate::declare::boundaries::BoundaryNamespace::default();
                let empty_field_openings = crate::read::field_openings::FieldOpenings::default();
                let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                    Some(entry_id),
                    &mut [],
                    &[],
                    &check_bodies,
                    &signatures,
                    &[],
                    &context.records,
                    &empty_callables,
                    &empty_boundaries,
                    &empty_field_openings,
                    &[],
                    &context.nominal,
                    &[],
                    &[],
                    &[],
                    terminal_codec::TerminalPublication::Portable,
                ) else {
                    continue;
                };
                if crate::elaboration::finish_side_table_storage(entry_id, &mut elaboration)
                    .is_err()
                {
                    continue;
                }
                attach_single_form_declaration_and_envelope(
                    &mut elaboration,
                    entry_id,
                    const_def.name.as_str(input.syntax),
                    "const",
                );
                let machine_names = terminal_check_tables::names::MachineNames {
                    machine: const_def.name.as_str(input.syntax).to_owned(),
                    declared: Some(const_def.name.source_span()),
                    state: String::from("const"),
                    ..Default::default()
                };
                let mut names = terminal_check_tables::CheckingRows::default();
                names.push(machine_names);
                elaboration.names = names;
                for (machine_id, calls) in &context.clause_calls {
                    if let Some(machine) = elaboration
                        .module
                        .machines
                        .iter()
                        .find(|machine| machine.id == *machine_id)
                    {
                        elaboration.clause_applications.push(
                            terminal_check_tables::program::ClauseApplications {
                                diagnostic: *machine_id,
                                inputs: machine.parameters.clone(),
                                places: machine.structural_parameters.clone(),
                                result: machine.result.clone(),
                                calls: calls.clone(),
                            },
                        );
                    }
                }
                elaboration.callback_bound_violations = context.callback_bound_violations.clone();
                elaboration.boundary_display_names = context.boundary_display_names.clone();
                elaboration
                    .boundary_display_names
                    .sort_unstable_by_key(|(id, _)| *id);

                let symbol_idx = input
                    .resolved
                    .item_symbol(input.dense_index, handle)
                    .map_or(idx as u32 + 1, |s| s.raw());
                forms.push(terminal_check_tables::compilation::GenericForms {
                    template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                    name: const_def.name.as_str(input.syntax).to_owned(),
                    forms: Ok(vec![elaboration]),
                    applies: Some(Vec::new()),
                });
            }
        }
    }

    Ok(forms)
}

fn attach_side_table_hosted_process_exit_primitive(
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    use application_identity::type_identity::encoding::{
        CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound,
    };
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    use language_core::bundled_files::core_revision;
    use semantic_vocabulary::{
        BoundaryRequirementKind, ExternalCompletionKind, IntegerSign, IntegerType, ScalarType,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryMachineResult, CheckedBoundaryExecution,
        NominalDeclarationIdentity, ServiceDeclaration, TerminalCallableTermination,
    };

    let Ok(i32_type) = IntegerType::new(IntegerSign::Signed, 32) else {
        return;
    };
    let expected_scalar = [ScalarType::Integer(i32_type)];
    let Some(primitive_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Machine
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExitPrimitive")
        })
    else {
        return;
    };
    let Some(canonical_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Trait
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExit::exit_process")
        })
    else {
        return;
    };
    let canonical_id = module.interfaces.boundary_machines[canonical_index].id;
    let primitive_id = module.interfaces.boundary_machines[primitive_index].id;

    let service_identity = identities.intern("ProcessExit");
    let Some(service_id) = context
        .lowered_requirements
        .iter()
        .find(|row| row.boundary == canonical_id)
        .map(|row| row.service)
    else {
        return;
    };
    if let Some(existing) = module
        .interfaces
        .services
        .iter_mut()
        .find(|service| service.id == service_id)
    {
        existing.identity = service_identity;
    } else {
        module.interfaces.services.push(ServiceDeclaration {
            id: service_id,
            identity: service_identity,
            parents: Vec::new(),
        });
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }

    let exact_nominal = |digest: &[u8; 32], declaration: &str| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, digest),
                atom(Label::Path, declaration),
            ],
        )
    };
    let signature_nominal = |declaration| {
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(Label::Path, declaration)],
        )
    };
    let integer = numerics::integer_carrier::FixedInteger::signed(32).to_string();
    let argument = compound(TypeForm::Named, [atom(Label::Name, &integer)]);
    let parameter = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(NameForm::CompilerType, [atom(Label::Atom, &integer)]),
        )],
    );
    let result_type = compound(
        TypeForm::Named,
        [atom(Label::Name, &signature_nominal("Never"))],
    );
    let parameters = compound(
        CoordinateTag::Parameter,
        [
            atom(CoordinateTag::Mutable, "no"),
            atom(CoordinateTag::Const, "no"),
            argument,
        ],
    );
    let callable = |declaration| {
        compound(
            CoordinateTag::NamedCallable,
            [
                atom(CoordinateTag::Path, &signature_nominal(declaration)),
                atom(CoordinateTag::Parameters, &parameters),
                atom(CoordinateTag::ResultDispatch, ""),
            ],
        )
    };
    let primitive_name = "ProcessExitPrimitive";
    let requirement_name = "ProcessExit";
    let requirement_member_name = "ProcessExit::exit_process";
    let primitive_callable_text = callable(primitive_name);
    let requirement_callable_text = callable(requirement_member_name);
    let primitive_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        primitive_name,
    ));
    let primitive_entry_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        "ProcessExitPrimitive::entry",
    ));
    let primitive_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(primitive_name, &primitive_callable_text)
    ));
    let primitive_callable_id = identities.intern(&primitive_callable_text);
    let requirement_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_name,
    ));
    let requirement_member_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_member_name,
    ));
    let requirement_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(requirement_member_name, &requirement_callable_text)
    ));
    let requirement_callable_id = identities.intern(&requirement_callable_text);
    let parameter_id = identities.intern(&parameter);
    let result_id = identities.intern(&result_type);

    {
        let canonical = &mut module.interfaces.boundary_machines[canonical_index];
        canonical.owner = NominalDeclarationIdentity::new(requirement_owner_id);
        canonical.identity = requirement_callable_id;
        canonical.owning_service = Some(service_id);
        canonical.attachment = None;
        canonical.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        canonical.unconditional_termination = true;
        canonical.fixed_service_reach = vec![service_id];
        canonical.published_service_ceiling = vec![service_id];
        canonical.published_synchronous_entries.clear();
        canonical.crash_routes.clear();
        if let Some(declaration) = canonical.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::Provider;
            declaration.source.machine = NominalDeclarationIdentity::new(requirement_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(requirement_member_id);
            declaration.source.semantic_declaration = requirement_semantic_id;
            declaration.source.callable = requirement_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    let canonical_result = module.interfaces.boundary_machines[canonical_index]
        .result
        .clone();
    {
        let primitive = &mut module.interfaces.boundary_machines[primitive_index];
        primitive.owner = NominalDeclarationIdentity::new(primitive_owner_id);
        primitive.identity = primitive_callable_id;
        primitive.owning_service = None;
        primitive.attachment = None;
        primitive.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        primitive.unconditional_termination = true;
        primitive.result = canonical_result;
        primitive.fixed_service_reach = vec![service_id];
        primitive.published_service_ceiling = vec![service_id];
        primitive.published_synchronous_entries.clear();
        primitive.crash_routes.clear();
        if let Some(declaration) = primitive.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::HostedPrimitive {
                operation: language_core::sealed_intrinsics::HostedOperation::ProcessExit,
                requirement: canonical_id,
            };
            declaration.source.machine = NominalDeclarationIdentity::new(primitive_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(primitive_entry_id);
            declaration.source.semantic_declaration = primitive_semantic_id;
            declaration.source.callable = primitive_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    for envelope_entry in module
        .execution
        .callables
        .boundary_envelopes
        .iter_mut()
        .flatten()
    {
        if envelope_entry.boundary == primitive_id || envelope_entry.boundary == canonical_id {
            envelope_entry.envelope.service_reach = vec![service_id];
            envelope_entry.envelope.invocations.clear();
            envelope_entry.envelope.suspends = false;
            envelope_entry.envelope.blocks = false;
            envelope_entry.envelope.termination = TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }
}

// Resolve authored binder ordinals once, before storage inference commits the
// declaration. The selected contracts themselves are available only afterwards.
struct CallbackPlan {
    owner: context::LoweredMachinePlan,
    // One slot per parameter. Type arguments have no selected machine.
    parameters: Vec<Option<MachineId>>,
}

fn prepare_callback_plans(
    context: &context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
) -> std::collections::VecDeque<CallbackPlan> {
    use syntax_trees::item::TypeParameterKind;
    context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let arguments = context.prepared.specialization_type_args(plan.spec_id?);
            let declaration = context.machine_decl(plan.source)?;
            let parameters = context.syntax.items.type_parameters(
                context.effective_machine_type_parameters(Some(plan.source), declaration),
            );
            let arg_offset = arguments.len().saturating_sub(parameters.len());
            let mut selected = Vec::with_capacity(parameters.len());
            for (index, parameter) in parameters.iter().enumerate() {
                match parameter.kind {
                    TypeParameterKind::Type => selected.push(None),
                    TypeParameterKind::Const { .. } => {
                        let callee = context
                            .callback_machine(*arguments.get(arg_offset + index)?, arguments)?;
                        module.machine(callee)?.declaration.as_ref()?;
                        selected.push(Some(callee));
                    }
                    _ => return None,
                }
            }
            if selected.iter().all(Option::is_none) {
                return None;
            }
            let slot = module.machine_position(plan.machine_id)?;
            let machine = &mut module.machines[slot];
            machine.declaration.as_ref()?;
            // Find the exact binder index for each direct callback call: when
            // multiple binders select the same concrete machine (e.g. `Left = safe, Right = safe`
            // in `run_right` calling `Right(v)`), resolve the written callee name in the
            // machine's source body so `run_right` binds binder 1 rather than always binder 0.
            let mut written_binder_order: Vec<u32> = Vec::new();
            if let Some(state) = context.machine_state(plan.source, plan.state_index) {
                fn collect_callback_calls(
                    syntax: &syntax_trees::SyntaxTrees,
                    parameters: &[syntax_trees::item::TypeParameter],
                    expr_handle: syntax_trees::expression::ExpressionHandle,
                    out: &mut Vec<u32>,
                ) {
                    use syntax_trees::expression::ExpressionNode;
                    if !expr_handle.is_valid() {
                        return;
                    }
                    match syntax.expressions.expression(expr_handle) {
                        ExpressionNode::Call(call) => {
                            if !call.receiver.is_valid()
                                && call.callee.is_valid()
                                && let ExpressionNode::Name { members, .. } =
                                    syntax.expressions.expression(call.callee)
                                && let [ident] =
                                    syntax.expressions.identifier_path_members(*members)
                            {
                                let name = ident.as_str(syntax);
                                if let Some(pos) = parameters
                                    .iter()
                                    .position(|p| p.name.as_str(syntax) == name)
                                {
                                    out.push(pos as u32);
                                }
                            }
                            for &arg in syntax.expressions.expression_handles(call.arguments) {
                                collect_callback_calls(syntax, parameters, arg, out);
                            }
                        }
                        ExpressionNode::Binary(bin) => {
                            collect_callback_calls(syntax, parameters, bin.left, out);
                            collect_callback_calls(syntax, parameters, bin.right, out);
                        }
                        ExpressionNode::Unary(un) => {
                            collect_callback_calls(syntax, parameters, un.operand, out);
                        }
                        ExpressionNode::Block(block) => {
                            for &stmt in syntax.statements.block_statements(block.statements) {
                                collect_callback_calls_stmt(syntax, parameters, stmt, out);
                            }
                            collect_callback_calls(syntax, parameters, block.tail, out);
                        }
                        _ => {}
                    }
                }
                fn collect_callback_calls_stmt(
                    syntax: &syntax_trees::SyntaxTrees,
                    parameters: &[syntax_trees::item::TypeParameter],
                    stmt_handle: syntax_trees::statement::StatementHandle,
                    out: &mut Vec<u32>,
                ) {
                    use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                    match syntax.statements.statement(stmt_handle) {
                        StatementNode::LocalData(local) => {
                            collect_callback_calls(syntax, parameters, local.initial_value, out);
                        }
                        StatementNode::Assignment(assign) => {
                            collect_callback_calls(syntax, parameters, assign.value, out);
                        }
                        StatementNode::Call(call) => {
                            collect_callback_calls(syntax, parameters, call.expression, out);
                        }
                        StatementNode::Expression(expr) => {
                            collect_callback_calls(syntax, parameters, *expr, out);
                        }
                        StatementNode::Transition(transition) => {
                            if let TransitionGuardNode::When(expr) = transition.guard {
                                collect_callback_calls(syntax, parameters, expr, out);
                            }
                            if let Some(expr) = syntax
                                .statements
                                .transition_target(transition.target)
                                .expression()
                            {
                                collect_callback_calls(syntax, parameters, expr, out);
                            }
                        }
                        StatementNode::Dispatch(dispatch_handle) => {
                            let dispatch = syntax.statements.dispatch(*dispatch_handle);
                            for &subj in syntax.statements.expression_handles(dispatch.subjects) {
                                collect_callback_calls(syntax, parameters, subj, out);
                            }
                            for arm in &dispatch.arms {
                                if let Some(expr) =
                                    syntax.statements.transition_target(arm.target).expression()
                                {
                                    collect_callback_calls(syntax, parameters, expr, out);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for &stmt in context.syntax.items.statements(state.statements) {
                    collect_callback_calls_stmt(
                        context.syntax,
                        parameters,
                        stmt,
                        &mut written_binder_order,
                    );
                }
            }
            let mut binder_cursor = 0usize;
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    if let Some(callee) = operation.kind.direct_callee()
                        && selected.contains(&Some(callee))
                    {
                        let matched = written_binder_order
                            .get(binder_cursor)
                            .copied()
                            .filter(|&b| selected.get(b as usize) == Some(&Some(callee)));
                        if let Some(binder) = matched {
                            binder_cursor += 1;
                            operation.static_reach_binding = Some(binder);
                        }
                    }
                }
            }
            Some(CallbackPlan {
                owner: *plan,
                parameters: selected,
            })
        })
        .collect()
}

fn attach_side_table_closed_reach_applications(
    mut pending: std::collections::VecDeque<CallbackPlan>,
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Checked<()> {
    use semantic_vocabulary::ServiceId;
    use terminal_psi::{
        CheckedMachineSpecialization, ClosedReachApplication, ClosedReachCall,
        ClosedReachMachineBinding, ClosedReachParameter, ContractDependency,
        NominalDeclarationIdentity, PublishedWriteFrame,
    };

    // Snapshot per-machine metadata needed when constructing callback bindings.
    struct MachineMeta {
        id: MachineId,
        identity: terminal_psi::TerminalIdentityIndex,
        contract: [u8; 32],
        may_suspend: bool,
        may_block: bool,
        crashes: [bool; 2],
        terminates: bool,
        reach: Vec<ServiceId>,
        writes: PublishedWriteFrame,
    }
    let metas: Vec<MachineMeta> = module
        .machines
        .iter()
        .filter_map(|machine| {
            let decl = machine.declaration.as_ref()?;
            let mut may_trap = false;
            let mut may_abort = false;
            for route in &machine.crash_routes {
                match route.cause {
                    semantic_vocabulary::CrashCause::Trap => may_trap = true,
                    semantic_vocabulary::CrashCause::Abort => may_abort = true,
                }
            }
            Some(MachineMeta {
                id: machine.id,
                identity: decl.semantic_declaration,
                contract: decl.contract,
                may_suspend: decl.published_may_suspend,
                may_block: decl.published_may_block,
                crashes: [may_trap, may_abort],
                terminates: machine.contract.termination
                    == semantic_vocabulary::Termination::Terminates,
                reach: machine.published_service_ceiling.clone(),
                writes: machine.contract.published_writes.clone(),
            })
        })
        .collect();

    // A forwarded call needs its callee's completed application. Revisit
    // deferred plans while newly attached applications can help; once settled,
    // also attach idle callback specializations (no direct/forwarded calls) so
    // their template commitments remain published and distinguishable.
    let mut remaining = pending.len();
    let mut allow_idle = false;
    while !pending.is_empty() {
        if remaining == 0 {
            if allow_idle {
                break;
            }
            allow_idle = true;
            remaining = pending.len();
        }
        let Some(callback) = pending.pop_front() else {
            break;
        };
        remaining -= 1;
        let plan = callback.owner;
        let parameters = &callback.parameters;
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let mut parameter_kinds: Vec<u8> = Vec::with_capacity(parameters.len());
        let mut telescope = Vec::with_capacity(parameters.len());
        for (index, &selection) in parameters.iter().enumerate() {
            if let Some(selected_id) = selection {
                let bound = context
                    .syntax
                    .items
                    .type_parameters(
                        context.effective_machine_type_parameters(Some(plan.source), machine_decl),
                    )
                    .get(index)
                    .and_then(|parameter| {
                        let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                            parameter.kind
                        else {
                            return None;
                        };
                        declarations::resolve_callback_bound_signature(context, type_reference)
                    });
                let meta = metas
                    .iter()
                    .find(|entry| entry.id == selected_id)
                    .ok_or_else(|| {
                        refuse(
                            plan.machine_id,
                            Construct::Machine,
                            Unserved::Machine("selected callback lost its declaration"),
                        )
                    })?;
                parameter_kinds.push(3);
                telescope.push(ClosedReachParameter::Machine(ClosedReachMachineBinding {
                    nominal_requirement: None,
                    requirement_parameter_kinds: Vec::new(),
                    requirement_arguments: Vec::new(),
                    upper_bound: None,
                    // Applied and synthesized callback types may have no standalone
                    // source signature. Retain both effects of the exact selection then.
                    upper_bound_may_suspend: bound
                        .map_or(meta.may_suspend, |signature| signature.suspends),
                    upper_bound_may_block: bound
                        .map_or(meta.may_block, |signature| signature.blocks),
                    upper_bound_crashes: [true, true],
                    upper_bound_terminates: false,
                    selected_may_suspend: meta.may_suspend,
                    selected_may_block: meta.may_block,
                    selected_crashes: meta.crashes,
                    selected_terminates: meta.terminates,
                    selected_identity: meta.identity,
                    selected_contract_commitment: meta.contract,
                    selected_reach: meta.reach.clone(),
                    selected_writes: meta.writes.clone(),
                    callee: Some(selected_id),
                    schema: None,
                }));
            } else {
                parameter_kinds.push(0);
                telescope.push(ClosedReachParameter::Type {
                    argument: format!("arg_{index}"),
                });
            }
        }
        let Some(machine_index) = module.machine_position(plan.machine_id) else {
            continue;
        };

        // Scan machine operations for calls to callback binders and non-callback callees.
        let mut calls: Vec<ClosedReachCall> = Vec::new();
        let mut called_binders: Vec<u32> = Vec::new();
        let mut concrete_services: Vec<ServiceId> = Vec::new();

        for block in &module.machines[machine_index].blocks {
            for operation in &block.operations {
                let Some(callee_id) = operation.kind.direct_callee() else {
                    continue;
                };
                if let Some(binder) = operation.static_reach_binding {
                    calls.push(ClosedReachCall {
                        site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                        binder,
                        application: None,
                    });
                    if !called_binders.contains(&binder) {
                        called_binders.push(binder);
                    }
                } else if callee_id != plan.machine_id
                    && let Some(meta) = metas.iter().find(|entry| entry.id == callee_id)
                {
                    for &service_id in &meta.reach {
                        if !concrete_services.contains(&service_id) {
                            concrete_services.push(service_id);
                        }
                    }
                }
            }
        }
        let mut forwarded_calls = Vec::new();
        for invocation in module.machines[machine_index].module_invocations() {
            if invocation.static_reach_binding.is_some() {
                continue;
            }
            let callee = invocation.inputs.callee;
            let Some(application) = module
                .machine(callee)
                .and_then(|callee| callee.closed_reach_application.as_ref())
            else {
                continue;
            };
            let mut bindings = Vec::new();
            let Some(target) = context
                .machine_plan(callee)
                .and_then(|candidate| candidate.spec_id)
                .and_then(|spec| context.prepared.specialization(spec))
            else {
                continue;
            };
            let Some(caller) = plan
                .spec_id
                .and_then(|spec| context.prepared.specialization(spec))
            else {
                continue;
            };
            let caller_slots = caller.type_args.as_usize_range();
            let target_slots = target.type_args.as_usize_range();
            for &binder in &application.reach_dependency.parameters {
                let Some(ClosedReachParameter::Machine(selection)) = application.parameter(binder)
                else {
                    continue;
                };
                // Equal selected machines do not imply that the caller forwarded its binder.
                let Some(destination) = target_slots
                    .end
                    .checked_sub(application.telescope.len())
                    .and_then(|first| first.checked_add(binder as usize))
                else {
                    continue;
                };
                let Some(first) = caller_slots.end.checked_sub(parameters.len()) else {
                    continue;
                };
                for (owner, selected) in parameters.iter().enumerate() {
                    if selected.is_some()
                        && *selected == selection.callee
                        && context
                            .callback_dependencies
                            .forwarded_slot(first + owner, destination)
                    {
                        bindings.push((binder, owner as u32));
                        called_binders.push(owner as u32);
                    }
                }
            }
            if !bindings.is_empty() {
                let site = match invocation.site {
                    semantic_vocabulary::InvocationSite::Operation(id) => {
                        terminal_psi::CallSite::Operation(id)
                    }
                    semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                    | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                    | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                        terminal_psi::CallSite::Edge(id)
                    }
                };
                forwarded_calls.push(terminal_psi::ClosedForwardedCall {
                    site,
                    callee,
                    bindings,
                });
            }
        }
        forwarded_calls.sort_unstable_by_key(|call| call.site);
        if calls.is_empty() && forwarded_calls.is_empty() && !allow_idle {
            pending.push_back(callback);
            continue;
        }
        called_binders.sort_unstable();
        called_binders.dedup();
        concrete_services.sort_unstable();
        concrete_services.dedup();

        // Ensure machine published_service_ceiling equals concrete U selected_reach(called_binders).
        let mut total_reach = concrete_services.clone();
        for &binder in &called_binders {
            if let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize) {
                for &service_id in &binding.selected_reach {
                    if !total_reach.contains(&service_id) {
                        total_reach.push(service_id);
                    }
                }
            }
        }
        total_reach.sort_unstable();
        total_reach.dedup();

        let existing_ceiling = &module.machines[machine_index].published_service_ceiling;
        if total_reach
            .iter()
            .any(|service| !existing_ceiling.contains(service))
        {
            // Preserve the original call for the checker's reach diagnostic.
            for block in &mut module.machines[machine_index].blocks {
                for operation in &mut block.operations {
                    operation.static_reach_binding = None;
                }
            }
            continue;
        }
        // The published ceiling also includes declared services and direct
        // boundary calls. A quiet callback cannot narrow that contract.
        concrete_services.extend(
            existing_ceiling
                .iter()
                .copied()
                .filter(|service| total_reach.binary_search(service).is_err()),
        );
        concrete_services.sort_unstable();

        let machine_name = machine_decl.name.as_str(context.syntax);
        let template_identity = identities.intern(&format!("template::{machine_name}"));
        let template_entry_id = identities.intern(machine_name);
        let template_callable = identities.intern(&format!("callable::{machine_name}"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let base_commitment = decl.contract;
        let invalid_dependency = |detail| {
            terminal_check_tables::Refusal::at(
                terminal_check_tables::RefusalReason::ForeignIdentity,
                machine.id.into(),
                detail,
            )
        };
        let [
            suspension_dependency,
            blocking_dependency,
            trap,
            abort,
            termination_dependency,
        ] = terminal_semantics::calls::operational_dependencies::direct_with_forwarded(
            module,
            machine,
            &forwarded_calls,
            |position| telescope.get(position as usize),
        )
        .map_err(invalid_dependency)?;
        let crash_dependencies = [trap, abort];
        let write_frame_dependency = terminal_semantics::closed_reach::body_write_dependency(
            module,
            machine,
            &forwarded_calls,
        )
        .map_err(invalid_dependency)?;

        let service_identities: Vec<(ServiceId, String)> = module
            .interfaces
            .services
            .iter()
            .filter_map(|svc| {
                identities
                    .text(svc.identity)
                    .map(|text| (svc.id, text.to_owned()))
            })
            .collect();
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |svc_id| {
                service_identities
                    .iter()
                    .find(|(id, _)| *id == svc_id)
                    .map(|(_, text)| text.as_str())
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        // Perturb the template commitment by `machine_id` and set the low bit of the last byte
        // so the specialization commitment is guaranteed non-zero and distinct per instance.
        let mut specialization_commitment = template_commitment;
        let raw_id = plan.machine_id.get().to_le_bytes();
        for i in 0..8 {
            specialization_commitment[i] ^= raw_id[i];
        }
        specialization_commitment[31] |= 0x01;

        if let Some(decl) = module.machines[machine_index].declaration.as_mut() {
            decl.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application = Some(ClosedReachApplication {
            template_identity,
            template_base_commitment: base_commitment,
            template_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment,
            parameter_kinds,
            telescope,
            capture: None,
            reach_dependency: ContractDependency {
                concrete: concrete_services,
                parameters: called_binders,
            },
            calls,
            forwarded_calls,
        });
        if !allow_idle {
            remaining = pending.len();
        }
    }
    Ok(())
}

// Bodies and contracts observe the same selected place. A type argument
// belongs to the layout query handled by preparation, never to a location.
fn storage_location_operand(
    context: &context::SideTableContext<'_>,
    handle: syntax_trees::expression::ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<(
    terminal_psi::StorageLocationQuery,
    syntax_trees::expression::ExpressionHandle,
)> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use symbol_resolved_trees::side_table::{CallRouteKind, IntrinsicDeclaration};
    use syntax_trees::expression::ExpressionNode;
    use terminal_psi::StorageLocationQuery;

    let syntax = context.syntax;
    let [operand] = syntax.expressions.expression_handles(call.arguments) else {
        return None;
    };
    if call.receiver.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || (call.callee.is_valid()
            && matches!(
                syntax.expressions.expression(call.callee),
                ExpressionNode::Name {
                    application: Some(_),
                    ..
                }
            ))
    {
        return None;
    }
    let query = match context
        .resolved
        .call_route_for_expression(context.dense_index, handle)
        .map(|route| route.kind)
    {
        Some(CallRouteKind::DataLayout(DataLayoutQueryKind::Alignment)) => {
            StorageLocationQuery::Alignment
        }
        _ => {
            let symbol = context.effective_expression_symbol(None, handle)?;
            if context.resolved.intrinsic(symbol.raw()) != Some(IntrinsicDeclaration::Address) {
                return None;
            }
            StorageLocationQuery::Address
        }
    };
    Some((query, *operand))
}

/// Marker schemas have no methods. Bind them to the exact Core file authenticated
/// at admission so a locally declared service cannot inherit its permissions.
fn core_marker_revision(
    sources: &source_symbol_table::source_inputs::SourceMap,
    source: source_text::SourceId,
    name: &str,
) -> Option<&'static [u8; 32]> {
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};

    let file = sources.bundled_core_file(source)?;
    if file == language_core::bundled_files::BundledFile::CoreProgramLaunch
        && name == "ProgramLaunch"
    {
        return file.core_revision_digest();
    }
    match CoreVocabularyCatalog::classify_bundled(file, name)? {
        CoreVocabulary::UnsafeService
        | CoreVocabulary::UnsafeAtom(_)
        | CoreVocabulary::FilesystemService(_)
        | CoreVocabulary::NetworkService(_)
        | CoreVocabulary::StandardInputService
        | CoreVocabulary::StandardOutputService
        | CoreVocabulary::StandardErrorService
        | CoreVocabulary::ProcessArgumentsService
        | CoreVocabulary::ProcessExitService
        | CoreVocabulary::WaitWakeService
        | CoreVocabulary::MachineControlService
        | CoreVocabulary::PortIoService
        | CoreVocabulary::InterruptControlService
        | CoreVocabulary::InterruptEntryService
        | CoreVocabulary::RootMemoryAccessService => file.core_revision_digest(),
        _ => None,
    }
}

fn attach_static_callback_conformance_questions(
    callback_plans: &std::collections::VecDeque<CallbackPlan>,
    context: &self::context::SideTableContext<'_>,
    elaboration: &mut terminal_check_tables::program::Elaboration,
) {
    use syntax_trees::item::{Item, TypeParameterKind};
    use syntax_trees::types::TypeReferenceNode;

    for plan in callback_plans {
        let Some(declaration) = context.machine_decl(plan.owner.source) else {
            continue;
        };
        let type_params = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        for (index, maybe_callee) in plan.parameters.iter().enumerate() {
            let Some(callee) = *maybe_callee else {
                continue;
            };
            let Some(param) = type_params.get(index) else {
                continue;
            };
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_sig = context.syntax.items.state_signature(sig_handle);
            // Only emit when the binder's callable signature has no authored requires/ensures
            // clauses so we never omit premises that the binder actually provides.
            if !state_sig.contracts.is_empty() {
                continue;
            }
            let Some(callee_machine) = elaboration.module.machine(callee) else {
                continue;
            };
            let service_reach = if state_sig.service_reach_keyword_source_spans.is_empty()
                || !state_sig.service_reaches.is_empty()
            {
                terminal_check_tables::contracts::StaticServiceCeiling::Open
            } else {
                terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
            };
            let service_reach_restricted =
                matches!(
                    service_reach,
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                ) && !callee_machine.published_service_ceiling.is_empty();
            if callee_machine.blocks.is_empty()
                || (callee_machine.contract.requires.is_empty()
                    && callee_machine.contract.crash_routes.is_empty()
                    && !service_reach_restricted)
            {
                continue;
            }
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    plan.owner.machine_id,
                    Some(declaration.name.source_span()),
                    "implementation exceeds the static requirement's authored service ceiling"
                        .to_owned(),
                ));
            }
            let already_queued = elaboration.static_conformances.iter().any(|question| {
                question.provider.is_none()
                    && question.implementation
                        == terminal_check_tables::contracts::StaticImplementation::Machine(callee)
            });
            if already_queued {
                continue;
            }
            let mut proof = callee_machine.contract.clone();
            proof.requires.clear();
            proof.source_checked_requires.clear();
            proof.membership_requires.clear();
            proof.ensures.clear();
            proof.outcome_specific_ensures.clear();
            proof.membership_ensures.clear();
            proof.crash_routes.clear();
            proof.declared_crash_routes = Some(Vec::new());
            let required = terminal_check_tables::contracts::CallableHeader {
                parameter_order: callee_machine.parameter_order.clone(),
                scalar_parameters: callee_machine.parameters.clone(),
                structural_parameters: callee_machine.structural_parameters.clone(),
                result: callee_machine.result.clone(),
                proof,
                crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
            };
            let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
                service_reach,
                invocations: Vec::new(),
                suspends: state_sig.suspends,
                blocks: state_sig.blocks,
                termination: if state_sig.terminates_guarantee {
                    terminal_psi::TerminalCallableTermination::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    terminal_psi::TerminalCallableTermination::NotGuaranteed
                },
            };
            let param_name = param.name.as_str(context.syntax);
            let owner_name = declaration.name.as_str(context.syntax);
            let decl_handle = symbols::SymbolHandle::from_parts(callee.get() as u32, 1);
            let req_handle = symbols::SymbolHandle::from_parts((index as u32) + 1, 1);
            elaboration.static_conformances.push(
                terminal_check_tables::contracts::StaticConformanceQuestion {
                    declaration: decl_handle,
                    requirement: req_handle,
                    application: format!("{owner_name}::{param_name}"),
                    implementation: terminal_check_tables::contracts::StaticImplementation::Machine(
                        callee,
                    ),
                    captured_scalars: Vec::new(),
                    required,
                    envelope,
                    provider: None,
                },
            );
        }
    }

    // Also check provider specializations for specialized generic boundary methods
    // (`plan.synthetic_spec.is_some()`), which are not tracked in `callback_plans` because
    // they carry synthetic specs rather than Stage 04 `SpecId`s.
    for plan in &context.machine_plans {
        if plan.state_index != 0 || plan.synthetic_spec.is_none() {
            continue;
        }
        let arguments = context.plan_type_args(plan);
        let Some(declaration) = context.machine_decl(plan.source) else {
            continue;
        };
        let type_params = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        for (index, param) in type_params.iter().enumerate() {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(&raw_arg) = arguments.get(index) else {
                continue;
            };
            let Some(callee) = context.callback_machine(raw_arg, arguments) else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_sig = context.syntax.items.state_signature(sig_handle);
            if !state_sig.contracts.is_empty() {
                continue;
            }
            let Some(callee_machine) = elaboration.module.machine(callee) else {
                continue;
            };
            let service_reach = if state_sig.service_reach_keyword_source_spans.is_empty()
                || !state_sig.service_reaches.is_empty()
            {
                terminal_check_tables::contracts::StaticServiceCeiling::Open
            } else {
                terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
            };
            let service_reach_restricted =
                matches!(
                    service_reach,
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                ) && !callee_machine.published_service_ceiling.is_empty();
            if service_reach_restricted {
                elaboration.callback_bound_violations.push((
                    plan.machine_id,
                    Some(declaration.name.source_span()),
                    "implementation exceeds the static requirement's authored service ceiling"
                        .to_owned(),
                ));
            }
        }
    }

    // Polymorphic callback binders (`const V: Visitor` where `Visitor = machine<T>`) pass an
    // unspecialized machine symbol (`encode_spec_symbol`) whose specializations are discovered
    // inside the generic machine body. Check each lowered specialization against the binder.
    for owner_plan in &context.machine_plans {
        if owner_plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = owner_plan.spec_id else {
            continue;
        };
        let Some(declaration) = context.machine_decl(owner_plan.source) else {
            continue;
        };
        let type_params = context
            .syntax
            .items
            .type_parameters(declaration.type_parameters);
        let spec_args = context.prepared.specialization_type_args(spec_id);
        for (index, (param, &raw_arg)) in type_params.iter().zip(spec_args.iter()).enumerate() {
            let TypeParameterKind::Const { type_reference } = param.kind else {
                continue;
            };
            let Some(poly_sym) = prepared_source::side_table::decode_spec_symbol(raw_arg) else {
                continue;
            };
            let Some(sig_handle) = (match context
                .syntax
                .type_references
                .type_reference(type_reference)
            {
                TypeReferenceNode::Callable { signature } => Some(*signature),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference)
                    .and_then(|sym| context.item_for_symbol(sym.raw()))
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::TypeAlias(alias) => {
                            let target_ref = if alias.expansion.is_valid() {
                                alias.expansion
                            } else {
                                alias.authored_expansion
                            };
                            match context.syntax.type_references.type_reference(target_ref) {
                                TypeReferenceNode::Callable { signature } => Some(*signature),
                                _ => None,
                            }
                        }
                        _ => None,
                    }),
                _ => None,
            }) else {
                continue;
            };
            let state_sig = context.syntax.items.state_signature(sig_handle);
            if !state_sig.contracts.is_empty() {
                continue;
            }
            // A direct call elsewhere can specialize the same visitor with
            // different premises. Other binders retain the full check.
            let selected =
                context
                    .prepared
                    .record_visitors
                    .iter()
                    .filter_map(|&(visit, visitor)| {
                        (visit == spec_id
                            && context
                                .prepared
                                .specialization(visitor)?
                                .declaration_symbol_id
                                == poly_sym)
                            .then_some(visitor)
                    });
            let has_selection = selected.clone().next().is_some();
            for target_plan in &context.machine_plans {
                if target_plan.state_index != 0 {
                    continue;
                }
                let matches_sym = target_plan
                    .spec_id
                    .and_then(|sid| context.prepared.specialization(sid))
                    .is_some_and(|entry| entry.declaration_symbol_id == poly_sym);
                if !matches_sym
                    || (has_selection
                        && !selected
                            .clone()
                            .any(|visitor| Some(visitor) == target_plan.spec_id))
                {
                    continue;
                }
                let callee = target_plan.machine_id;
                let Some(callee_machine) = elaboration.module.machine(callee) else {
                    continue;
                };
                let service_reach = if state_sig.service_reach_keyword_source_spans.is_empty()
                    || !state_sig.service_reaches.is_empty()
                {
                    terminal_check_tables::contracts::StaticServiceCeiling::Open
                } else {
                    terminal_check_tables::contracts::StaticServiceCeiling::Closed(Vec::new())
                };
                let service_reach_restricted =
                    matches!(
                        service_reach,
                        terminal_check_tables::contracts::StaticServiceCeiling::Closed(_)
                    ) && !callee_machine.published_service_ceiling.is_empty();
                if callee_machine.blocks.is_empty()
                    || (callee_machine.contract.requires.is_empty()
                        && callee_machine.contract.crash_routes.is_empty()
                        && !service_reach_restricted)
                {
                    continue;
                }
                if service_reach_restricted {
                    elaboration.callback_bound_violations.push((
                        owner_plan.machine_id,
                        Some(declaration.name.source_span()),
                        "implementation exceeds the static requirement's authored service ceiling"
                            .to_owned(),
                    ));
                }
                let already_queued = elaboration.static_conformances.iter().any(|question| {
                    question.provider.is_none()
                        && question.implementation
                            == terminal_check_tables::contracts::StaticImplementation::Machine(
                                callee,
                            )
                });
                if already_queued {
                    continue;
                }
                let mut proof = callee_machine.contract.clone();
                proof.requires.clear();
                proof.source_checked_requires.clear();
                proof.membership_requires.clear();
                proof.ensures.clear();
                proof.outcome_specific_ensures.clear();
                proof.membership_ensures.clear();
                proof.crash_routes.clear();
                proof.declared_crash_routes = Some(Vec::new());
                let required = terminal_check_tables::contracts::CallableHeader {
                    parameter_order: callee_machine.parameter_order.clone(),
                    scalar_parameters: callee_machine.parameters.clone(),
                    structural_parameters: callee_machine.structural_parameters.clone(),
                    result: callee_machine.result.clone(),
                    proof,
                    crash_policy: semantic_vocabulary::CallableCrashPolicy::Closed,
                };
                let envelope = terminal_check_tables::contracts::StaticCallableEnvelope {
                    service_reach,
                    invocations: Vec::new(),
                    suspends: state_sig.suspends,
                    blocks: state_sig.blocks,
                    termination: if state_sig.terminates_guarantee {
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        }
                    } else {
                        terminal_psi::TerminalCallableTermination::NotGuaranteed
                    },
                };
                let param_name = param.name.as_str(context.syntax);
                let owner_name = declaration.name.as_str(context.syntax);
                let decl_handle = symbols::SymbolHandle::from_parts(callee.get() as u32, 1);
                let req_handle = symbols::SymbolHandle::from_parts((index as u32) + 1, 1);
                elaboration.static_conformances.push(
                    terminal_check_tables::contracts::StaticConformanceQuestion {
                        declaration: decl_handle,
                        requirement: req_handle,
                        application: format!("{owner_name}::{param_name}"),
                        implementation:
                            terminal_check_tables::contracts::StaticImplementation::Machine(callee),
                        captured_scalars: Vec::new(),
                        required,
                        envelope,
                        provider: None,
                    },
                );
            }
        }
    }
}

fn attach_boundary_slot_specialization_identities(
    context: &self::context::SideTableContext<'_>,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    use semantic_vocabulary::ServiceId;
    use syntax_trees::item::Item;
    use terminal_psi::{
        CheckedMachineSpecialization, ClosedReachApplication, ClosedReachParameter,
        ContractDependency, NominalDeclarationIdentity,
    };

    for plan in &context.machine_plans {
        if plan.state_index != 0 {
            continue;
        }
        let Some(spec_id) = plan.spec_id else {
            continue;
        };
        let spec_args = context.prepared.specialization_type_args(spec_id);
        if spec_args.is_empty() {
            continue;
        }
        let has_boundary_slot_arg = spec_args.iter().any(|&raw_arg| {
            prepared_source::side_table::decode_spec_symbol(raw_arg)
                .and_then(|sym| context.item_for_symbol(sym))
                .is_some_and(|item| {
                    matches!(
                        context.syntax.items.item(item),
                        Item::Trait(trait_def) if trait_def.is_boundary
                    )
                })
        });
        if !has_boundary_slot_arg {
            continue;
        }
        let Some(machine_index) = module.machine_position(plan.machine_id) else {
            continue;
        };
        if module.machines[machine_index]
            .declaration
            .as_ref()
            .is_none_or(|decl| decl.specialization.is_some())
            || module.machines[machine_index]
                .closed_reach_application
                .is_some()
        {
            continue;
        }
        let Some(machine_decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let template_name = machine_decl.name.as_str(context.syntax);
        let template_identity = identities.intern(template_name);
        let template_entry_id = identities.intern(&format!("{template_name}::entry"));

        let machine = &module.machines[machine_index];
        let Some(decl) = machine.declaration.as_ref() else {
            continue;
        };
        let template_callable = decl.callable;
        let Some(callable_text) = identities.text(template_callable).map(str::to_owned) else {
            continue;
        };

        let type_params = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        let mut parameter_kinds = Vec::with_capacity(type_params.len());
        let mut telescope: Vec<ClosedReachParameter> = Vec::with_capacity(type_params.len());
        let Ok(mut app_commitment) =
            application_identity::conformance_identity::MachineApplicationCommitment::new(
                &callable_text,
            )
        else {
            continue;
        };
        let mut built_ok = true;
        for (param, &raw_arg) in type_params.iter().zip(spec_args.iter()) {
            match param.kind {
                syntax_trees::item::TypeParameterKind::Type => {
                    let arg_text = if let Some(ty) = typed_trees::side_table::TypeId::new(raw_arg) {
                        if let Some(name) = context.typed.type_pool.scalar_name(ty) {
                            name.to_owned()
                        } else if let Some(row) = context.typed.type_pool.row(ty)
                            && row.kind == typed_trees::side_table::TypeKind::Data
                            && let Some(item) = context.item_for_symbol(row.data_first)
                            && let Item::Data(data_def) = context.syntax.items.item(item)
                        {
                            data_def.name.as_str(context.syntax).to_owned()
                        } else {
                            format!("type#{raw_arg}")
                        }
                    } else {
                        format!("type#{raw_arg}")
                    };
                    if app_commitment.type_argument(&arg_text).is_err() {
                        built_ok = false;
                        break;
                    }
                    parameter_kinds.push(0u8);
                    telescope.push(ClosedReachParameter::Type { argument: arg_text });
                }
                syntax_trees::item::TypeParameterKind::Const { .. } => {
                    let arg_name = if let Some(sym) =
                        prepared_source::side_table::decode_spec_symbol(raw_arg)
                        && let Some(item) = context.item_for_symbol(sym)
                        && let Item::Trait(trait_def) = context.syntax.items.item(item)
                    {
                        format!("boundary_trait::{}", trait_def.name.as_str(context.syntax))
                    } else {
                        format!("const#{raw_arg}")
                    };
                    let Some(const_value) =
                        application_identity::const_value::CanonicalConstValue::from_decoded(
                            &application_identity::const_value::DecodedCanonicalConstValue::Record {
                                type_name: arg_name.clone(),
                                fields: Vec::new(),
                            },
                            &arg_name,
                        )
                    else {
                        built_ok = false;
                        break;
                    };
                    if app_commitment.const_argument(&const_value).is_err() {
                        built_ok = false;
                        break;
                    }
                    parameter_kinds.push(1u8);
                    telescope.push(ClosedReachParameter::Const {
                        argument: const_value,
                    });
                }
                _ => {
                    built_ok = false;
                    break;
                }
            }
        }
        if !built_ok || telescope.len() != type_params.len() {
            continue;
        }
        let specialization_commitment = app_commitment.finish();

        let mut base_hasher = wire::crypto::blake3::Hasher::new();
        base_hasher.update(b"omega.boundary_slot_template.v1\0");
        base_hasher.update(template_name.as_bytes());
        let mut base_commitment: [u8; 32] = *base_hasher.finalize().as_bytes();
        base_commitment[31] |= 0x01;

        let published_may_suspend = decl.published_may_suspend;
        let published_may_block = decl.published_may_block;
        let published_crashes =
            terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
        let published_may_diverge =
            machine.contract.termination != semantic_vocabulary::Termination::Terminates;
        let concrete_services = machine.published_service_ceiling.clone();
        let suspension_dependency = ContractDependency {
            concrete: published_may_suspend,
            parameters: Vec::new(),
        };
        let blocking_dependency = ContractDependency {
            concrete: published_may_block,
            parameters: Vec::new(),
        };
        let crash_dependencies = [
            ContractDependency {
                concrete: published_crashes[0],
                parameters: Vec::new(),
            },
            ContractDependency {
                concrete: published_crashes[1],
                parameters: Vec::new(),
            },
        ];
        let termination_dependency = ContractDependency {
            concrete: published_may_diverge,
            parameters: Vec::new(),
        };
        let Ok(write_frame_dependency) =
            terminal_semantics::closed_reach::body_write_dependency(module, machine, &[])
        else {
            continue;
        };
        let service_identities: Vec<(ServiceId, String)> = module
            .interfaces
            .services
            .iter()
            .filter_map(|svc| {
                identities
                    .text(svc.identity)
                    .map(|text| (svc.id, text.to_owned()))
            })
            .collect();
        module.identities = std::mem::take(identities).build();
        let template_commitment = terminal_psi::closed_reach_template_commitment(
            base_commitment,
            &telescope,
            &suspension_dependency,
            &blocking_dependency,
            &crash_dependencies,
            &termination_dependency,
            &write_frame_dependency,
            |svc_id| {
                service_identities
                    .iter()
                    .find(|(id, _)| *id == svc_id)
                    .map(|(_, text)| text.as_str())
            },
            |formal, fields| {
                terminal_semantics::borrowed_storage::portable_write_path(
                    module,
                    &module.machines[machine_index].contract,
                    formal,
                    fields,
                )
            },
        );
        *identities = std::mem::take(&mut module.identities).into_builder();
        let Ok(template_commitment) = template_commitment else {
            continue;
        };

        if let Some(decl_mut) = module.machines[machine_index].declaration.as_mut() {
            decl_mut.specialization = Some(CheckedMachineSpecialization {
                capture: None,
                template: NominalDeclarationIdentity::new(template_identity),
                template_entry: NominalDeclarationIdentity::new(template_entry_id),
                template_callable,
                template_semantic_declaration: template_identity,
                commitment: specialization_commitment,
            });
        }
        module.machines[machine_index].closed_reach_application = Some(ClosedReachApplication {
            template_identity,
            template_base_commitment: base_commitment,
            template_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment,
            parameter_kinds,
            telescope,
            capture: None,
            reach_dependency: ContractDependency {
                concrete: concrete_services,
                parameters: Vec::new(),
            },
            calls: Vec::new(),
            forwarded_calls: Vec::new(),
        });
    }
}
