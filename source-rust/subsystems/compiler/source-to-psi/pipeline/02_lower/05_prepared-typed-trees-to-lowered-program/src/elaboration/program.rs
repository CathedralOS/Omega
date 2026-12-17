//! Lowering already-read machine bodies into a Terminal Psi module, its check
//! tables, and source-origin correspondence.

use super::storage::finish_storage;
use crate::body::{self, Body, RecordType, Signature, Termination, ValueType};
use crate::publication::reach::ServiceReach;
use crate::publication::{PreparedProgram, SourceFormCorrespondence, SourceOrigin};
use crate::source_state::TypedTrees;
use crate::{
    Elaboration, Unpositioned, callables, components, declare, lower, publication, qualifications,
    read, references,
};
use arena::IdTable;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use terminal_check_tables::contracts::RequirementCeilings;
use terminal_check_tables::{CheckTables, Checked, Construct};
use terminal_psi::TerminalModule;

/// Refuses a broken internal lowering/elaboration table invariant rather than
/// reporting it as an unimplemented language feature.
fn foreign(machine: MachineId, detail: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

/// Lowers closed bodies that were already read; `entry` is machine 1.
/// `elaborate` reads typed trees and then calls this; a checker's tests call
/// it directly to state programs. `records` holds every record type the
/// bodies and signatures name, a nested record before its owner; a scalar
/// program passes an empty table. A call cycle is lowered as a loop when
/// `components` serves it and refused by name otherwise. `machines` is left empty: these bodies have no typed-tree
/// machine.
#[cfg(any(test, feature = "test-support"))]
pub fn lower_bodies(
    entry: MachineId,
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    records: &IdTable<StructuralTypeId, RecordType>,
) -> Checked<Elaboration> {
    lower_generic(entry, bodies, signatures, records, &[])
}

/// `lower_bodies` for the generic check form: a generic body lowered once
/// with each of its machine parameters left rigid. A machine listed in
/// `requirements` is such a parameter. It has a signature, which is the
/// requirement's contract, and no body: its row in `bodies` holds its
/// formals as slots and no statement, and it lowers to a machine with no
/// block. A call of it is an ordinary direct call, so the caller's
/// obligations and knowledge are stated against the requirement's contract
/// by the same route as any callee's.
///
/// A requirement that leaves `crashes` to its selected member (generics.md,
/// "Requirements and conformance evidence": "omitted `crashes` defers to its
/// published routes") publishes no route here, and the dependency has no
/// row: the generic form then decides nothing about crashes through that
/// call. Each specialization is a concrete module, where the selected
/// member's own routes are read and a `crashes none` they break is refused.
pub fn lower_generic(
    entry: MachineId,
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    records: &IdTable<StructuralTypeId, RecordType>,
    requirements: &[MachineId],
) -> Checked<Elaboration> {
    // This model-level entrance borrows its caller's headers. Source preparation
    // above already owns and completes the same signature table in place.
    lower_generic_for(
        Some(entry),
        bodies,
        body::Signatures {
            theorems: &[],
            declarations: &IdTable::default(),
            declaration_aliases: None,
            binder_crash_relaxations: None,
            machines: signatures,
            boundaries: &declare::boundaries::BoundaryNamespace::default(),
        },
        records,
        requirements,
        terminal_codec::TerminalPublication::Portable,
        None,
    )
    .and_then(PreparedProgram::into_check_form)
}

/// Lowers side-table-produced bodies, signatures, records, callable contracts/descriptors,
/// and boundary declarations into canonical Terminal Psi (`Elaboration`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_side_table_program(
    entry: MachineId,
    domains: &[qualifications::ScalarApplication],
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    records: &IdTable<StructuralTypeId, RecordType>,
    callables: &callables::CallableNamespace,
    boundaries: &declare::boundaries::BoundaryNamespace,
    field_openings: &read::field_openings::FieldOpenings,
    schemas: &[terminal_psi::TerminalPackageSchema],
    nominal: &[qualifications::NominalApplication],
    issued_domains: &[crate::side_table_lowering::access::IssuedDomain],
    publication: terminal_codec::TerminalPublication,
) -> Checked<Elaboration> {
    let mut machine_signatures = signatures.clone();
    let components = prepare_call_components(
        bodies,
        &mut machine_signatures,
        &[],
        std::iter::empty(),
        publication,
        Some(entry),
        &|_| None,
    )?;
    let sigs = body::Signatures {
        theorems: &[],
        declarations: &IdTable::default(),
        declaration_aliases: None,
        binder_crash_relaxations: None,
        machines: &machine_signatures,
        boundaries,
    };
    lower_program_with_parallel(
        Some(entry),
        bodies,
        &components,
        sigs,
        records,
        &[],
        callables,
        boundaries,
        &publication::reach::ServiceMap::default(),
        &declare::external_providers::ExternalProviderNamespace::default(),
        &callables::static_contracts::StaticContracts::default(),
        publication,
        None,
        None,
        Some((field_openings, schemas)),
        nominal,
        domains,
        issued_domains,
        worker_budget::current_workers() > 1,
    )
    .and_then(PreparedProgram::into_check_form)
}

fn lower_generic_for<'source>(
    entry: Option<MachineId>,
    bodies: &IdTable<MachineId, Body>,
    signatures: body::Signatures<'_>,
    records: &IdTable<StructuralTypeId, RecordType>,
    requirements: &[MachineId],
    publication: terminal_codec::TerminalPublication,
    source: Option<&'source read::Program<'source>>,
) -> Checked<PreparedProgram<'source>> {
    let mut machine_signatures = signatures.machines.clone();
    let components = prepare_call_components(
        bodies,
        &mut machine_signatures,
        signatures.theorems,
        std::iter::empty(),
        publication,
        entry,
        &|_| None,
    )?;
    let signatures = body::Signatures {
        machines: &machine_signatures,
        ..signatures
    };
    lower_program(
        entry,
        bodies,
        &components,
        signatures,
        records,
        requirements,
        &callables::CallableNamespace::default(),
        &declare::boundaries::BoundaryNamespace::default(),
        &publication::reach::ServiceMap::default(),
        &declare::external_providers::ExternalProviderNamespace::default(),
        &callables::static_contracts::StaticContracts::default(),
        publication,
        source.map(|source| source.typed),
        source,
    )
}

/// Validate call positions and prepare the graph once for this body closure.
/// Progress inference and lowering borrow the same component/ranking data.
pub(crate) fn prepare_call_components<'a>(
    bodies: &IdTable<MachineId, Body>,
    signatures: &mut IdTable<MachineId, Signature>,
    theorems: &[terminal_psi::TheoremParameter],
    const_scopes: impl Iterator<Item = (MachineId, &'a [read::ConstBinding])>,
    publication: terminal_codec::TerminalPublication,
    runtime_entry: Option<MachineId>,
    describe: &dyn Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
) -> Checked<components::Components> {
    for (machine, body) in bodies.iter() {
        lower::operational::positions(machine, body)?;
    }
    components::components(
        bodies,
        signatures,
        theorems,
        const_scopes,
        publication != terminal_codec::TerminalPublication::Portable,
        runtime_entry,
        describe,
    )
}

pub(crate) fn lower_program<'source>(
    entry: Option<MachineId>,
    bodies: &IdTable<MachineId, Body>,
    components: &components::Components,
    signatures: body::Signatures<'_>,
    records: &IdTable<StructuralTypeId, RecordType>,
    requirements: &[MachineId],
    callables: &callables::CallableNamespace,
    boundaries: &declare::boundaries::BoundaryNamespace,
    services: &publication::reach::ServiceMap,
    external_providers: &declare::external_providers::ExternalProviderNamespace,
    static_contracts: &callables::static_contracts::StaticContracts,
    publication: terminal_codec::TerminalPublication,
    typed_source: Option<&'source TypedTrees>,
    declarations: Option<&read::Program<'source>>,
) -> Checked<PreparedProgram<'source>> {
    lower_program_with_parallel(
        entry,
        bodies,
        components,
        signatures,
        records,
        requirements,
        callables,
        boundaries,
        services,
        external_providers,
        static_contracts,
        publication,
        typed_source,
        declarations,
        declarations.map(|program| (&program.field_openings, program.package_schemas.as_slice())),
        &[],
        &[],
        &[],
        worker_budget::current_workers() > 1,
    )
}

/// For each generic forwarding call (such as `forward2<G>` calling `forward::<G>`),
/// remap any opaque callback result-relation declarations in the callee's published
/// `ensures` from the callee's binder identities to the caller's binder identities,
/// scoped to that exact invocation site.
pub(super) fn publish_forwarded_callback_relations(
    program: &read::Program<'_>,
    elaboration: &mut Elaboration,
) {
    if program.callback_result_relations.is_empty()
        || elaboration.static_reach_applications.is_empty()
    {
        return;
    }
    let relation_of = |req: MachineId| {
        program
            .callback_result_relations
            .iter()
            .find(|(id, _, _)| *id == req)
            .map(|(_, decl, _)| *decl)
    };
    let mut remap = Vec::new();
    for application in &elaboration.static_reach_applications {
        remap.clear();
        for argument in &application.arguments {
            if let (Some(callee_decl), Some(caller_decl)) = (
                relation_of(argument.requirement),
                relation_of(argument.selected),
            ) {
                remap.push((callee_decl, caller_decl));
            }
        }
        if remap.is_empty() {
            continue;
        }
        let Some(callee_machine) = elaboration.module.machine(application.callee) else {
            continue;
        };
        if callee_machine.contract.ensures.is_empty() {
            continue;
        }
        let Some(caller_tables) = elaboration.tables.machines.get_mut(application.caller) else {
            continue;
        };
        for clause in &callee_machine.contract.ensures {
            if !proposition_mentions_remap(&clause.proposition, &remap) {
                continue;
            }
            let mut statement = clause.proposition.clone();
            if remap_callback_relation_proposition(&mut statement, &remap) {
                caller_tables
                    .applied_operations
                    .push(terminal_check_tables::AppliedOperation {
                        callee: application.callee,
                        site: Some(application.site),
                        statement,
                    });
            }
        }
    }
}

fn proposition_mentions_remap(
    proposition: &semantic_vocabulary::Proposition,
    remap: &[(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::ClauseDeclaration,
    )],
) -> bool {
    use semantic_vocabulary::{ClauseOperand, Proposition};
    match proposition {
        Proposition::DeclarationIdentity(identity) => identity.values.iter().any(|value| {
            matches!(
                &value.operand,
                ClauseOperand::Application { declaration, .. }
                    if remap.iter().any(|&(from, _)| from == *declaration)
            )
        }),
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => parts
            .iter()
            .any(|part| proposition_mentions_remap(part, remap)),
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            proposition_mentions_remap(premise, remap)
                || proposition_mentions_remap(conclusion, remap)
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => proposition_mentions_remap(inner, remap),
        _ => false,
    }
}

fn remap_callback_relation_proposition(
    proposition: &mut semantic_vocabulary::Proposition,
    remap: &[(
        semantic_vocabulary::ClauseDeclaration,
        semantic_vocabulary::ClauseDeclaration,
    )],
) -> bool {
    use semantic_vocabulary::{ClauseOperand, Proposition};
    match proposition {
        Proposition::DeclarationIdentity(identity) => {
            let mut changed = false;
            for value in &mut identity.values {
                if let ClauseOperand::Application { declaration, .. } = &mut value.operand
                    && let Some(&(_, replacement)) =
                        remap.iter().find(|&&(from, _)| from == *declaration)
                {
                    *declaration = replacement;
                    changed = true;
                }
            }
            changed
        }
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter_mut().fold(false, |acc, part| {
                acc | remap_callback_relation_proposition(part, remap)
            })
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            remap_callback_relation_proposition(premise, remap)
                | remap_callback_relation_proposition(conclusion, remap)
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            remap_callback_relation_proposition(inner, remap)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_program_with_parallel<'source>(
    entry: Option<MachineId>,
    bodies: &IdTable<MachineId, Body>,
    components: &components::Components,
    signatures: body::Signatures<'_>,
    records: &IdTable<StructuralTypeId, RecordType>,
    requirements: &[MachineId],
    callables: &callables::CallableNamespace,
    boundaries: &declare::boundaries::BoundaryNamespace,
    services: &publication::reach::ServiceMap,
    external_providers: &declare::external_providers::ExternalProviderNamespace,
    static_contracts: &callables::static_contracts::StaticContracts,
    publication: terminal_codec::TerminalPublication,
    typed_source: Option<&'source TypedTrees>,
    declarations: Option<&read::Program<'source>>,
    packages: Option<(
        &read::field_openings::FieldOpenings,
        &[terminal_psi::TerminalPackageSchema],
    )>,
    nominal: &[qualifications::NominalApplication],
    domains: &[qualifications::ScalarApplication],
    issued_domains: &[crate::side_table_lowering::access::IssuedDomain],
    parallel: bool,
) -> Checked<PreparedProgram<'source>> {
    let diagnostic = entry.unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
    let requirements_strictly_ascending =
        requirements.len() <= 1 || requirements.windows(2).all(|pair| pair[0] < pair[1]);
    let duplicate_requirement = if requirements_strictly_ascending {
        false
    } else {
        match requirements {
            [first, second] => first == second,
            many => {
                let mut required_ids = many.to_vec();
                required_ids.sort_unstable();
                required_ids.windows(2).any(|pair| pair[0] == pair[1])
            }
        }
    };
    if duplicate_requirement {
        return Err(foreign(
            diagnostic,
            "abstract requirements repeat a declaration identity",
        ));
    }
    for requirement in requirements {
        signatures.get((*requirement).into(), diagnostic)?;
        let body =
            terminal_check_tables::row(bodies, *requirement, diagnostic, Construct::Machine)?;
        if !body.statements.is_empty() {
            return Err(foreign(*requirement, "requirement with a body"));
        }
    }
    let requirement_ceilings = if requirements.is_empty() {
        IdTable::default()
    } else {
        if !signatures.machines.keys().eq(bodies.keys()) {
            return Err(foreign(
                diagnostic,
                "abstract signature clauses do not cover the exact body namespace",
            ));
        }
        signatures.machines.map(|_, signature| RequirementCeilings {
            reaches: signature.reaches.clone(),
            invokes: signature.invokes.clone(),
            envelope: None,
            suspension: signature.operational.suspension,
            blocking: signature.operational.blocking,
            // The signature reader refuses unsupported progress premises before
            // lowering. A missing promise remains NoGuarantee, never a body proof.
            termination: match signature.termination {
                Termination::Silent => terminal_psi::TerminalCallableTermination::NotGuaranteed,
                Termination::Promised => terminal_psi::TerminalCallableTermination::Terminates {
                    premises: Vec::new(),
                },
            },
        })
    };
    let local_outcome_bodies = declarations
        .map(|source| source.local_outcome_bodies(entry))
        .transpose()?;
    let mut module = match entry {
        Some(entry) => TerminalModule::for_entry(entry),
        None => TerminalModule::declarations(),
    };
    // Terminal Psi declares each record type once for the module, with the
    // interned identity its declaration form requires. A module with no
    // record declares none and keeps the empty identity table.
    let identities = match publication {
        terminal_codec::TerminalPublication::Portable => {
            terminal_psi::TerminalIdentityTableBuilder::default()
        }
        terminal_codec::TerminalPublication::Invocation
        | terminal_codec::TerminalPublication::LayoutPolicyInvocation => {
            terminal_psi::TerminalIdentityTableBuilder::for_invocation()
        }
    };
    let mut declared = lower::places::declare(
        diagnostic,
        records,
        bodies,
        signatures
            .machines
            .values()
            .chain(
                signatures
                    .declarations
                    .values()
                    .map(|contract| &contract.signature),
            )
            .chain(
                callables
                    .contracts
                    .values()
                    .map(|contract| &contract.signature),
            )
            .chain(boundaries.rows.values().map(|boundary| &boundary.signature))
            .chain(
                external_providers
                    .rows
                    .iter()
                    .map(|provider| &provider.signature),
            )
            .chain(
                static_contracts
                    .conformances
                    .iter()
                    .map(|question| &question.signature),
            ),
        declarations.map_or(&[][..], |source| source.byte_domains.as_slice()),
        typed_source,
        identities,
    )?;
    if let Some((openings, _)) = packages {
        declared.records.field_openings.clone_from(openings);
    }
    let outcomes = body::outcome::outcomes(
        bodies,
        signatures,
        requirements,
        declarations.map_or(&[][..], |source| {
            source.non_returning_requirements.as_slice()
        }),
        callables,
        local_outcome_bodies.as_deref(),
        &declared.records.inhabitation,
        components,
    )?;
    // Declaration checking publishes no executable arrival or root reach.
    if let Some(entry) = entry {
        module.interfaces.root_service_reach.concrete =
            terminal_check_tables::row(&outcomes, entry, entry, Construct::Machine)?
                .service_reach
                .clone();
    }
    if !nominal.is_empty() {
        let mut identities = declared.identities.into_builder();
        declared
            .structural_domains
            .append_nominal(diagnostic, nominal, &mut identities)?;
        declared.identities = identities.build();
    }
    module.identities = declared.identities;
    module.types.structural_types = declared.structural_types;
    module.layouts.native_layouts = declared.native_layouts;
    let mut source_records = Vec::new();
    if let Some(program) = declarations {
        source_records = program.source_record_correspondence(diagnostic)?;
        program.publish_source_declarations(diagnostic, &source_records, &mut module)?;
    }
    let mut tables = CheckTables::default();
    if let Some(program) = declarations {
        tables
            .evidence_field_citations
            .extend(program.evidence_field_citations.iter().cloned());
    }
    let mut plain_primitives: Vec<_> = declared
        .records
        .primitive_types()
        .filter_map(|(value_type, structural_type)| match value_type {
            ValueType::Scalar(scalar_type, qualifier) if qualifier.is_none() => {
                Some((scalar_type, structural_type))
            }
            _ => None,
        })
        .collect();
    if plain_primitives.len() > 1 {
        if !plain_primitives.is_sorted() {
            plain_primitives.sort_unstable();
        }
        plain_primitives.dedup();
    }
    let mut qualifications = qualifications::Qualifications::declare(
        diagnostic,
        declarations,
        std::mem::take(&mut module.identities),
        declared.structural_domains,
        &plain_primitives,
    )?;
    qualifications.declare_applications(diagnostic, domains)?;
    qualifications.declare_issued_domains(diagnostic, issued_domains, records)?;
    for (_, record) in records.iter() {
        for field in record
            .fields()
            .iter()
            .chain(record.cases().iter().flat_map(|case| &case.fields))
        {
            // An atomic field is stored inline; its resident's domains are
            // the field's, as a scalar field's are.
            let resident = match field.value_type {
                ValueType::Record(cell, _, _) => match records.get(cell).map(|row| &row.shape) {
                    Some(crate::StorageShape::AtomicCell(cell, qualifier)) => {
                        Some((cell.scalar_type(), *qualifier))
                    }
                    _ => None,
                },
                ValueType::Scalar(scalar_type, qualifier) => Some((scalar_type, qualifier)),
                ValueType::Rigid(_) => None,
            };
            if let Some((scalar_type, qualifier)) = resident {
                let set = qualifications.scalar(diagnostic, scalar_type, qualifier)?;
                if !set.is_empty() {
                    qualifications
                        .catalog
                        .fields
                        .push(terminal_psi::ScalarFieldQualification {
                            field: field.id,
                            value_type: semantic_vocabulary::QualifiedScalarType {
                                scalar_type,
                                qualifications: set,
                            },
                        });
                }
            }
        }
    }
    if qualifications.catalog.fields.len() > 1
        && !qualifications
            .catalog
            .fields
            .is_sorted_by_key(|field| field.field)
    {
        qualifications
            .catalog
            .fields
            .sort_unstable_by_key(|field| field.field);
    }
    for (value_type, structural_type) in declared.records.primitive_types() {
        if let ValueType::Scalar(scalar_type, qualifier) = value_type {
            let set = qualifications.scalar(diagnostic, scalar_type, qualifier)?;
            let is_policy_fixed_array_element = qualifier.policy.is_some()
                && qualifier.domains.is_empty()
                && records.iter().any(|(_, record)| {
                    matches!(
                        record.shape,
                        crate::StorageShape::FixedArray { element, .. } if element == structural_type
                    )
                });
            if !set.is_empty() && !is_policy_fixed_array_element {
                qualifications.catalog.primitives.push(
                    terminal_psi::ScalarPrimitiveQualification {
                        structural_type,
                        value_type: semantic_vocabulary::QualifiedScalarType {
                            scalar_type,
                            qualifications: set,
                        },
                    },
                );
            }
        }
    }
    for (_, record) in records.iter() {
        if let crate::StorageShape::PrimitiveScalar {
            scalar_type,
            qualification,
        } = record.shape
            && qualification.policy.is_some()
        {
            let _ = qualifications.scalar(diagnostic, scalar_type, qualification)?;
        }
    }
    qualifications.mirror_policy_primitive_domains(diagnostic, records)?;
    // A standalone atomic cell is a primitive home of its resident. Every
    // atomic cell starts at zero, so each resident domain must hold of zero
    // (concurrency.md, "Atomic operations").
    for (structural_type, record) in records.iter() {
        if let crate::StorageShape::AtomicCell(cell, qualifier) = record.shape {
            let scalar_type = cell.scalar_type();
            let set = qualifications.scalar(diagnostic, scalar_type, qualifier)?;
            let domains = &qualifications.catalog.domains;
            let admits_zero = qualifications
                .catalog
                .sets
                .iter()
                .filter(|row| row.id == set)
                .flat_map(|row| row.domains.iter())
                .all(|id| {
                    domains
                        .iter()
                        .find(|domain| domain.id == *id)
                        .and_then(|domain| domain.required_domain_closure(domains))
                        .is_some_and(|closure| {
                            closure
                                .iter()
                                .all(|domain| terminal_semantics::scalar_domain_admits_zero(domain))
                        })
                });
            if !admits_zero {
                return Err(crate::reject(
                    diagnostic,
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "an atomic cell starts at zero, but zero is not in every domain of the \
                         resident of `{}`; an atomic resident's domains must admit zero",
                        record.identity
                    ),
                ));
            }
            if !set.is_empty() {
                qualifications.catalog.primitives.push(
                    terminal_psi::ScalarPrimitiveQualification {
                        structural_type,
                        value_type: semantic_vocabulary::QualifiedScalarType {
                            scalar_type,
                            qualifications: set,
                        },
                    },
                );
            }
        }
    }
    if qualifications.catalog.primitives.len() > 1
        && !qualifications
            .catalog
            .primitives
            .is_sorted_by_key(|row| row.structural_type)
    {
        qualifications
            .catalog
            .primitives
            .sort_unstable_by_key(|row| row.structural_type);
    }
    let mut sources = IdTable::default();
    let mut declaration_envelopes = Vec::new();
    if let Some(source) = declarations {
        for (id, original) in source.declaration_representatives.iter() {
            let contract = terminal_check_tables::row(
                &source.declarations,
                *original,
                diagnostic,
                Construct::Machine,
            )?;
            declaration_envelopes.push(terminal_psi::TerminalDeclarationEnvelope {
                contract: id,
                envelope: services.envelope(diagnostic, &contract.envelope)?,
            });
            module
                .execution
                .declaration_contracts
                .push(lower::declaration_contract(
                    diagnostic,
                    id,
                    &contract.signature,
                    contract.selection.as_ref().map(|selection| selection.body),
                    signatures,
                    &outcomes,
                    &declared.records,
                    callables,
                    &mut qualifications,
                )?);
        }
    }
    let mut source = SourceFormCorrespondence {
        records: source_records,
        ..SourceFormCorrespondence::default()
    };
    let mut clause_applications = Vec::new();
    if let Some(program) = declarations {
        for (id, signature, calls) in &program.clause_applications {
            clause_applications.push(lower::clause_applications(
                *id,
                signature,
                calls,
                signatures,
                &outcomes,
                &declared.records,
                callables,
                boundaries,
                &qualifications,
            )?);
        }
    }
    let loop_rows = std::sync::Mutex::new(terminal_check_tables::LoopCheckingRows::default());
    let mut static_reach_applications = Vec::new();
    let mut forwarded_calls = IdTable::default();
    let mut installed_interrupt_sites = Vec::new();
    let decl_contracts_len = module.execution.declaration_contracts.len();
    let prepared_type_defaults =
        terminal_semantics::structural_qualifications::PreparedTypeDefaults::new(
            &module.types.structural_types,
        )
        .ok();
    let lower_one = |position: usize| -> Checked<lower::Lowered> {
        let id = MachineId::new(position as u64)
            .ok_or_else(|| foreign(diagnostic, "identity overflow"))?;
        let component = components.invocation_members(id)?;
        let non_tail_component = components.non_tail_members(id)?;
        let contract = u64::try_from(decl_contracts_len)
            .ok()
            .and_then(|count| count.checked_add(id.get()))
            .and_then(semantic_vocabulary::ContractId::new)
            .ok_or_else(|| foreign(id, "contract identity overflow"))?;
        let mut realized_guarantees = Vec::new();
        if let (Some(source), Some(typed)) = (declarations, typed_source)
            && let Some(own) = source.symbols.get(id)
            && let Some((implementation, _)) = typed.owned_conformance_realization(*own)
        {
            for (member, ensures) in &source.realized_ensures {
                if member == own
                    || typed
                        .owned_conformance_realization(*member)
                        .is_none_or(|(other, _)| other.symbol != implementation.symbol)
                {
                    continue;
                }
                // Every reading of the member: a call names one of them.
                for (callee, _) in source
                    .symbols
                    .iter()
                    .filter(|(_, symbol)| *symbol == member)
                {
                    for (clause, statement) in ensures.iter().enumerate() {
                        realized_guarantees.push(terminal_check_tables::RealizedGuarantee {
                            callee,
                            clause: u32::try_from(clause)
                                .map_err(|_| crate::read::unavailable(id, "clause position"))?,
                            statement: statement.clone(),
                        });
                    }
                }
            }
        }
        let is_requirement = if requirements_strictly_ascending && requirements.len() > 8 {
            requirements.binary_search(&id).is_ok()
        } else {
            requirements.contains(&id)
        };
        let lower_members = |component: &[MachineId]| {
            lower::machine_with_read_only_qualifications(
                id,
                contract,
                bodies,
                component,
                non_tail_component,
                components.has_separate_entry(id),
                &components.forwarded_consts,
                &components.frame_types,
                signatures,
                &outcomes,
                &declared.records,
                &module.types.structural_types,
                prepared_type_defaults.as_ref(),
                callables,
                boundaries,
                is_requirement,
                &realized_guarantees,
                &qualifications,
            )
        };
        let mut lowered = if components.needs_rank_identity(id)
            && let Ok(entry) = lower_members(&[])
            && components::preserves_entry_rank(&entry, component, signatures.machines)
        {
            entry
        } else {
            lower_members(component)?
        };
        lowered.tables.has_body_law_contract = declarations
            .and_then(|source| source.machine_context(id))
            .is_some_and(|context| context.has_body_law_contract);
        if let Some(typed) = typed_source {
            lower::operational::retain_callee_spans(typed, &mut lowered);
        }
        if let Some(bounds) =
            declarations.and_then(|source| source.declared_operational_ceilings(id))
        {
            lowered.machine.declared_suspension = bounds.suspension;
            lowered.machine.declared_blocking = bounds.blocking;
        }
        // A family member keeps its own entry, edges, roots and proof obligations.
        // Share equal machine-local rows before retaining the completed body.
        if component.len() > 1 {
            loop_rows
                .lock()
                .expect("loop row storage poisoned")
                .retain(&mut lowered.tables);
        }
        Ok(lowered)
    };
    let lowered_machines: Vec<Checked<lower::Lowered>> = if parallel && bodies.len() >= 32 {
        use worker_budget::prelude::*;
        (0..bodies.len())
            .into_par_iter()
            .with_max_len(1)
            .map(|index| lower_one(index + 1))
            .collect()
    } else {
        (1..=bodies.len()).map(lower_one).collect()
    };
    drop(loop_rows);
    let resolved_applied_operations: Vec<(
        MachineId,
        bool,
        MachineId,
        &semantic_vocabulary::Proposition,
    )> = declarations.map_or_else(Vec::new, |source| {
        if source.applied_operations.is_empty() {
            return Vec::new();
        }
        let symbol_to_machine: Option<Vec<((u32, u32), MachineId)>> =
            if source.applied_operations.len() > 1 && source.symbols.len() > 16 {
                let mut entries: Vec<_> = source
                    .symbols
                    .iter()
                    .map(|(id, symbol)| ((symbol.arena_index(), symbol.generation()), id))
                    .collect();
                if !entries.is_sorted() {
                    entries.sort_unstable();
                }
                Some(entries)
            } else {
                None
            };
        let find_machine = |target: symbols::SymbolHandle| -> Option<MachineId> {
            match &symbol_to_machine {
                Some(entries) => {
                    let key = (target.arena_index(), target.generation());
                    let pos = entries.partition_point(|(existing, _)| *existing < key);
                    entries
                        .get(pos)
                        .filter(|(existing, _)| *existing == key)
                        .map(|&(_, id)| id)
                }
                None => source
                    .symbols
                    .iter()
                    .find_map(|(id, symbol)| (*symbol == target).then_some(id)),
            }
        };
        source
            .applied_operations
            .iter()
            .filter_map(|applied| {
                let callee = if applied.realization == applied.requirement {
                    source
                        .static_contracts
                        .record_binding(applied.supplier)
                        .and_then(|binding| {
                            binding.account.members.iter().find_map(|member| {
                                member.instances.iter().find_map(|instance| {
                                    (source.symbols.get(instance.machine)
                                        == Some(&applied.requirement))
                                    .then_some(instance.machine)
                                })
                            })
                        })
                        .or_else(|| find_machine(applied.realization))?
                } else {
                    find_machine(applied.realization)?
                };
                Some((
                    applied.owner,
                    applied.everywhere,
                    callee,
                    &applied.statement,
                ))
            })
            .collect()
    });
    if let Some((_, schemas)) = packages {
        module.execution.packages.schemas.extend_from_slice(schemas);
        if module.execution.packages.schemas.len() > 1
            && !module
                .execution
                .packages
                .schemas
                .is_sorted_by_key(|schema| schema.record)
        {
            module
                .execution
                .packages
                .schemas
                .sort_unstable_by_key(|schema| schema.record);
        }
    }
    for lowered in lowered_machines {
        let mut lowered = lowered?;
        let catalog = &mut module.execution.packages;
        let base = u32::try_from(catalog.openings.len())
            .map_err(|_| read::unavailable(lowered.machine.id, "too many package openings"))?;
        catalog.openings.append(&mut lowered.packages.openings);
        for mut site in lowered.packages.sites.drain(..) {
            use terminal_psi::TerminalPackageEvent;
            match &mut site.event {
                TerminalPackageEvent::Project { opening, .. }
                | TerminalPackageEvent::Store { opening, .. }
                | TerminalPackageEvent::Invoke { opening } => {
                    *opening = opening.checked_add(base).ok_or_else(|| {
                        read::unavailable(
                            lowered.machine.id,
                            "package opening index exceeds its table",
                        )
                    })?;
                }
                TerminalPackageEvent::Construct { .. } => {}
            }
            catalog.sites.push(site);
        }
        lower::apply_machine_qualifications(&mut lowered, &mut qualifications)?;
        let lowered_id = lowered.machine.id;
        if let Some(source) = declarations
            && matches!(
                lowered.machine.result,
                terminal_psi::TerminalMachineResult::Unit
            )
            && lowered.machine.structural_parameters.iter().any(|param| {
                param.access == terminal_psi::StructuralAccess::Owned
                    && param.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            })
        {
            let is_ack_completion = source
                .symbols
                .get(lowered_id)
                .and_then(|&symbol| source.typed.machine_by_symbol(symbol))
                .and_then(|src_machine| {
                    source
                        .conformer_requirement(lowered_id, src_machine)
                        .ok()
                        .flatten()
                })
                .is_some_and(|(_, requirement)| {
                    let req_template = source
                        .typed
                        .closed_requirement_application(requirement.symbol)
                        .map_or(requirement.symbol, |closed| closed.template);
                    source.typed.core_vocabulary(req_template)
                        == Some(
                            language_core::core_vocabulary::CoreVocabulary::InterruptAcknowledgementCompletionComplete,
                        )
                });
            let exits_via_privilege_exit = if is_ack_completion {
                false
            } else {
                let mut has_privilege_exit = false;
                let mut has_return = false;
                for block in &lowered.machine.blocks {
                    match block.terminator {
                        terminal_psi::Terminator::PrivilegeExit { .. } => {
                            has_privilege_exit = true;
                        }
                        terminal_psi::Terminator::Return { .. }
                        | terminal_psi::Terminator::ReturnUnit { .. }
                        | terminal_psi::Terminator::ReturnStructural { .. } => {
                            has_return = true;
                            break;
                        }
                        _ => {}
                    }
                }
                has_privilege_exit && !has_return
            };
            if (is_ack_completion || exits_via_privilege_exit)
                && lowered.machine.operations().any(|op| {
                    matches!(
                        op.kind,
                        terminal_psi::OperationKind::PortWrite { .. }
                            | terminal_psi::OperationKind::RegisterAccess {
                                event: terminal_psi::RegisterAccessEvent::PortWrite { .. }
                                    | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. },
                                ..
                            }
                    )
                })
            {
                for param in &lowered.machine.structural_parameters {
                    if param.access == terminal_psi::StructuralAccess::Owned
                        && param.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                        && (is_ack_completion
                            || source.has_pending_interrupt_acknowledgement_parameter(
                                lowered_id,
                                param.structural_type,
                            ))
                    {
                        module.proofs.assembly_linear_disposals.push(
                            terminal_psi::AssemblyLinearDisposal {
                                machine: lowered_id,
                                parameter: param.place,
                            },
                        );
                    }
                }
            }
        }
        module.machines.push(lowered.machine);
        // Machines are lowered in identity order and each machine's heads in
        // block order, which is the order the module's roster requires.
        module
            .proofs
            .scalar_block_invariants
            .extend(lowered.invariants);
        module
            .proofs
            .theorem_applications
            .extend(lowered.theorem_applications);
        if let Some(source) = declarations {
            if !source.quotient_soundness.is_empty() {
                lowered.tables.quotient_soundness.extend(
                    source
                        .quotient_soundness
                        .iter()
                        .filter(|(machine, _)| *machine == lowered_id)
                        .map(|(_, row)| row.clone()),
                );
            }
            if !source.restated_ensures.is_empty() {
                lowered.tables.restated_ensures.extend(
                    source
                        .restated_ensures
                        .iter()
                        .filter(|(owner, ..)| *owner == lowered_id)
                        .map(|&(_, written, unfolded)| (written, unfolded)),
                );
            }
            // A callee that was never lowered is never called here.
            if !resolved_applied_operations.is_empty() {
                lowered.tables.applied_operations.extend(
                    resolved_applied_operations
                        .iter()
                        .filter(|&&(owner, everywhere, ..)| owner == lowered_id || everywhere)
                        .map(|&(_, _, callee, statement)| {
                            terminal_check_tables::AppliedOperation {
                                callee,
                                site: None,
                                statement: statement.clone(),
                            }
                        }),
                );
            }
            // Each abstract static callback requirement establishes its opaque
            // per-invocation result relation `F::ensures(args, r)` on normal return.
            if !source.callback_result_relations.is_empty() {
                lowered.tables.applied_operations.extend(
                    source
                        .callback_result_relations
                        .iter()
                        .map(
                            |(callee, _, statement)| terminal_check_tables::AppliedOperation {
                                callee: *callee,
                                site: None,
                                statement: statement.clone(),
                            },
                        ),
                );
            }
        }
        tables.machines.push(lowered.tables);
        sources.push(lowered.sources);
        source.designated.push(lowered.designated);
        module
            .proofs
            .theorem_citations
            .extend(lowered.theorem_citations);
        source.calls.extend(lowered.source_calls);
        static_reach_applications.extend(lowered.static_reach_applications);
        forwarded_calls.push(lowered.forwarded_calls);
        for (operation, site) in lowered.installed_interrupts {
            installed_interrupt_sites.push((lowered_id, operation, site));
        }
        source.constructions.extend(lowered.source_constructions);
        source.folded_calls.extend(lowered.source_folded_calls);
    }
    if let Some(typed) = typed_source {
        source.dependency_calls = extract_dependency_call_summaries(typed, &source.calls);
    }
    if module.execution.packages.sites.len() > 1
        && !module
            .execution
            .packages
            .sites
            .is_sorted_by_key(|site| (site.machine, site.operation))
    {
        module
            .execution
            .packages
            .sites
            .sort_unstable_by_key(|site| (site.machine, site.operation));
    }
    if let Some(source) = declarations {
        let proof_scope = std::mem::take(&mut module.scalars.scalar_applications.proof_scope);
        let conditions = std::mem::take(&mut module.scalars.scalar_applications.conditions);
        module.scalars.scalar_applications = source
            .scalar_applications
            .published()
            .map_err(|reason| foreign(MachineId::new(1).expect("nonzero identity"), reason))?;
        module.scalars.scalar_applications.proof_scope = proof_scope;
        module.scalars.scalar_applications.conditions = conditions;
    }
    qualifications.mirror_policy_primitive_domains(diagnostic, records)?;
    module.identities = std::mem::take(&mut qualifications.identities).build();
    module.types.scalar_qualifications = qualifications.catalog.clone();
    boundaries.publish(
        diagnostic,
        signatures.machines,
        &outcomes,
        &declared.records,
        callables,
        services,
        &mut qualifications,
        &mut module,
        declarations,
    )?;
    callables.publish(
        diagnostic,
        signatures.machines,
        &outcomes,
        &declared.records,
        boundaries,
        &tables,
        services,
        &mut qualifications,
        &mut module,
        declarations,
    )?;
    module.execution.callables.declaration_envelopes = declaration_envelopes;
    let external_provider_candidates = external_providers.publish(
        diagnostic,
        signatures.machines,
        &outcomes,
        &declared.records,
        callables,
        boundaries,
        services,
        &mut qualifications,
        &mut module,
        typed_source,
    )?;
    let (static_schemas, static_conformances) = static_contracts.publish(
        diagnostic,
        signatures.machines,
        &outcomes,
        &declared.records,
        callables,
        boundaries,
        services,
        &mut qualifications,
        &mut module,
        declarations,
        &external_provider_candidates,
    )?;
    module.types.scalar_qualifications = qualifications.catalog;
    module.types.structural_domains = qualifications.structural;
    if qualifications.structural_changes.len() > 1
        && !qualifications
            .structural_changes
            .is_sorted_by_key(|change| (change.machine, change.edge, change.argument_ordinal))
    {
        qualifications
            .structural_changes
            .sort_unstable_by_key(|change| (change.machine, change.edge, change.argument_ordinal));
    }
    module.types.structural_qualification_changes = qualifications.structural_changes;
    // Formation questions come from the completed module, including unread
    // structural headers. This emits questions only; the actual static-binder
    // roster arrives with source preparation and the checker admits it before
    // deciding these ordinary entry goals.
    let widths = terminal_check_tables::obligations::integer_width_parameters(&module)
        .map_err(|(machine, detail)| foreign(machine, detail))?;
    for (machine, (owner, parameters)) in module.machines.iter().zip(widths) {
        if parameters.is_empty() {
            continue;
        }
        if owner != machine.id || !machine.blocks.iter().any(|block| block.id == machine.entry) {
            return Err(foreign(
                owner,
                "integer width formation without an owning entry",
            ));
        }
        let minted = tables
            .machines
            .get_mut(owner)
            .ok_or_else(|| foreign(owner, "integer width formation without machine tables"))?;
        let source = sources
            .get_mut(owner)
            .ok_or_else(|| foreign(owner, "integer width formation without source coordinates"))?;
        for parameter in parameters {
            let obligation =
                minted
                    .obligations
                    .push(terminal_check_tables::obligations::ObligationRow {
                    kind:
                        terminal_check_tables::obligations::ObligationKind::IntegerWidthPositive {
                            parameter,
                        },
                    created_at: terminal_check_tables::ProgramPoint::BlockEntry(machine.entry),
                });
            if source
                .obligations
                .push(SourceOrigin::Unpositioned(Unpositioned::MachineEntry).into())
                != obligation
            {
                return Err(foreign(
                    owner,
                    "integer width question/source identity mismatch",
                ));
            }
        }
    }
    if let Some(program) = declarations {
        for (owner, proposition, origin) in &program.record_index_compatibilities {
            let Some(machine) = module.machine(*owner) else {
                continue;
            };
            let minted = tables.machines.get_mut(*owner).ok_or_else(|| {
                foreign(*owner, "record index compatibility without machine tables")
            })?;
            let source_table = sources.get_mut(*owner).ok_or_else(|| {
                foreign(
                    *owner,
                    "record index compatibility without source coordinates",
                )
            })?;
            let index = u32::try_from(minted.record_index_equalities.len())
                .map_err(|_| foreign(*owner, "too many record index compatibility obligations"))?;
            if minted.index_arguments.is_none()
                && matches!(
                    proposition,
                    semantic_vocabulary::Proposition::DeclarationIdentity(_)
                )
            {
                minted.index_arguments = Some(Box::new(program.index_arguments(*owner)));
            }
            minted.record_index_equalities.push(proposition.clone());
            let obligation = minted
                .obligations
                .push(terminal_check_tables::obligations::ObligationRow {
                kind:
                    terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility {
                        index,
                    },
                created_at: terminal_check_tables::ProgramPoint::BlockEntry(machine.entry),
            });
            if source_table.obligations.push((*origin).into()) != obligation {
                return Err(foreign(
                    *owner,
                    "record index compatibility question/source identity mismatch",
                ));
            }
        }
    }
    let mut prepared = PreparedProgram {
        outcomes,
        source_envelopes: IdTable::default(),
        has_type_alternative: false,
        source,
        selected_calls: Vec::new(),
        prepared_applications: Vec::new(),
        forwarded_calls,
        callback_witnesses: Vec::new(),
        selected_boundary_providers: Default::default(),
        installed_interrupt_sites,
        pending_publication: None,
        program: Elaboration {
            installation_bound_refinement: None,
            module,
            tables,
            sources: sources.into(),
            boundaries: IdTable::default(),
            boundary_owners: IdTable::default(),
            names: Default::default(),
            domain_sources: qualifications.domain_sources,
            calling_relationship_spans: Vec::new(),
            machines: IdTable::default(),
            private_inputs: Vec::new(),
            private_helpers: Vec::new(),
            requirements: requirements.to_vec(),
            root_witness_callees: Vec::new(),
            requirement_ceilings,
            selections: Vec::new(),
            applications: Vec::new(),
            value_parameters: IdTable::default(),
            generic_binders: Vec::new(),
            generic_storage: Vec::new(),
            nominal_calls: Vec::new(),
            nominal_types: Vec::new(),
            value_arguments: IdTable::default(),
            generic_templates: Vec::new(),
            conformance_witnesses: Vec::new(),
            supplied: Vec::new(),
            provider_candidate_intents: Vec::new(),
            witness_boundary_conformances: Vec::new(),
            undeclared: Vec::new(),
            check_form_envelopes: Vec::new(),
            static_reach_parameters: Vec::new(),
            static_reach_applications,
            static_reach_summaries: Vec::new(),
            generic_callable_declarations: Vec::new(),
            reach: ServiceReach::default(),
            external_provider_candidates,
            static_schemas,
            static_conformances,
            predicate_sources: Vec::new(),
            clause_applications,
        },
    };
    if declarations.is_none() {
        let carried = references::results::publish(&mut prepared.program, &[], parallel)?;
        finish_storage(
            diagnostic,
            &mut prepared.program,
            &mut Vec::new(),
            carried,
            parallel,
        )?;
    }
    Ok(prepared)
}

fn extract_dependency_call_summaries(
    typed: &crate::source_state::TypedTrees,
    calls: &[crate::source_state::SourceCallCorrespondence],
) -> Vec<crate::SourceDependencyCallSummary> {
    let mut summaries = Vec::new();
    for call in calls {
        let Some((path, span)) = dependency_call_path(typed, call.source) else {
            continue;
        };
        let origin =
            typed
                .symbols
                .dependency_file_use(span.source_id, path)
                .map(|(alias, package)| {
                    semantic_vocabulary::dependency_reach::DependencyCallOrigin {
                        alias: alias.to_owned(),
                        package,
                    }
                });
        summaries.push(crate::SourceDependencyCallSummary {
            machine: call.machine,
            site: call.site,
            path: path.to_owned(),
            span,
            origin,
        });
    }
    summaries
}

fn dependency_call_path(
    typed: &crate::source_state::TypedTrees,
    source: crate::source_state::SourceNode,
) -> Option<(&str, source_text::SourceSpan)> {
    use crate::source_state::{
        SourceNode,
        expression::ExpressionNode,
        statement::{StatementNode, TransitionTargetNode},
    };
    match source {
        SourceNode::Expression(expression) => {
            let ExpressionNode::Call(node) = typed.expression_table.expression(expression) else {
                return None;
            };
            let path = if node.target.as_str().starts_with('|') {
                node.target.as_str()
            } else if node.receiver.is_valid()
                && let Some(receiver) = typed.expression_table.name_path_node(node.receiver)
                && let Some(first) = typed
                    .expression_table
                    .name_path_members(receiver.members)
                    .first()
            {
                first.as_str()
            } else {
                node.target.as_str()
            };
            Some((path, typed.expression_table.source_span(expression)))
        }
        SourceNode::Statement(statement) => match typed.statement_table.statement(statement) {
            StatementNode::Call(node) => {
                let path = if node.target.as_str().starts_with('|') {
                    node.target.as_str()
                } else if let Some(first) = typed
                    .statement_table
                    .name_path_members(node.receiver)
                    .first()
                {
                    first.as_str()
                } else {
                    node.target.as_str()
                };
                Some((path, node.source_span))
            }
            StatementNode::Transition(transition) => {
                let TransitionTargetNode::Named {
                    path, source_span, ..
                } = typed.statement_table.transition_target(transition.target)
                else {
                    return None;
                };
                let first = typed
                    .statement_table
                    .name_path_members(path.members)
                    .first()?;
                Some((first.as_str(), *source_span))
            }
            _ => None,
        },
    }
}

#[cfg(test)]
mod publication_scope_tests {
    use super::*;
    use crate::CrashCeiling;

    #[test]
    fn invocation_scope_is_minted_before_lowering_even_without_records() {
        let entry = MachineId::new(1).unwrap();
        let mut bodies = IdTable::default();
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: Vec::new(),
        });
        let mut signatures = IdTable::default();
        signatures.push(Signature {
            operational: Default::default(),
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: CrashCeiling::Authored(Vec::new()),
            termination: Termination::Silent,
            ranking: None,
        });
        let lower = |publication| {
            let mut signatures = signatures.clone();
            let components = prepare_call_components(
                &bodies,
                &mut signatures,
                &[],
                std::iter::empty(),
                publication,
                Some(entry),
                &|_| None,
            )
            .unwrap();
            lower_program(
                Some(entry),
                &bodies,
                &components,
                body::Signatures {
                    theorems: &[],
                    declarations: &IdTable::default(),
                    declaration_aliases: None,
                    binder_crash_relaxations: None,
                    machines: &signatures,
                    boundaries: &declare::boundaries::BoundaryNamespace::default(),
                },
                &IdTable::default(),
                &[],
                &callables::CallableNamespace::default(),
                &declare::boundaries::BoundaryNamespace::default(),
                &publication::reach::ServiceMap::default(),
                &declare::external_providers::ExternalProviderNamespace::default(),
                &callables::static_contracts::StaticContracts::default(),
                publication,
                None,
                None,
            )
            .unwrap()
            .program
        };
        let first = lower(terminal_codec::TerminalPublication::Invocation);
        let second = lower(terminal_codec::TerminalPublication::Invocation);
        let portable = lower(terminal_codec::TerminalPublication::Portable);
        assert!(portable.module.identities.invocation_scope().is_none());
        let first_scope = first.module.identities.invocation_scope().unwrap();
        let second_scope = second.module.identities.invocation_scope().unwrap();
        assert_ne!(first_scope, second_scope);
        let first_code = terminal_codec::InvocationTerminalCode::new(first.module).unwrap();
        let second_code = terminal_codec::InvocationTerminalCode::new(second.module).unwrap();
        assert_ne!(
            first_code.view().custody_identity(),
            second_code.view().custody_identity()
        );
    }

    #[test]
    fn malformed_abstract_requirements_reject_as_foreign_identity() {
        use terminal_check_tables::RefusalReason::ForeignIdentity;

        let entry = MachineId::new(1).unwrap();
        let mut bodies = IdTable::default();
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: Vec::new(),
        });
        let mut signatures = IdTable::default();
        signatures.push(Signature {
            operational: Default::default(),
            parameters: Vec::new(),
            erased: Vec::new(),
            borrowed: Vec::new(),
            result: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            termination_premises: Vec::new(),
            content_ensures: Vec::new(),
            reaches: crate::Ceiling::Inferred,
            invokes: crate::Ceiling::Inferred,
            crashes: CrashCeiling::Authored(Vec::new()),
            termination: Termination::Silent,
            ranking: None,
        });
        // Duplicate requirement identity rejects as ForeignIdentity.
        let dup = lower_generic(
            entry,
            &bodies,
            &signatures,
            &IdTable::default(),
            &[entry, entry],
        )
        .err()
        .unwrap();
        assert_eq!(dup.reason, ForeignIdentity);

        // Abstract requirement carrying executable statements rejects as ForeignIdentity.
        let mut body_with_stmt = IdTable::default();
        body_with_stmt.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![crate::Statement::Witness {
                slot: 0,
                term: crate::Expression {
                    call_context: None,
                    kind: crate::ExpressionKind::Boolean(true),
                    result: Some(ValueType::plain(semantic_vocabulary::ScalarType::Boolean)),
                    source: SourceOrigin::Unpositioned(Unpositioned::SpanAbsent),
                },
            }],
        });
        let with_body = lower_generic(
            entry,
            &body_with_stmt,
            &signatures,
            &IdTable::default(),
            &[entry],
        )
        .err()
        .unwrap();
        assert_eq!(with_body.reason, ForeignIdentity);
    }

    #[test]
    fn proposition_mentions_remap_matches_callback_remapping_across_connectives() {
        use semantic_vocabulary::{
            ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue,
            Proposition, ScalarType,
        };

        let decl_from = ClauseDeclaration::Source {
            member: (1, 1),
            supplier: Some((2, 1)),
        };
        let decl_to = ClauseDeclaration::Source {
            member: (3, 1),
            supplier: Some((4, 1)),
        };
        let decl_other = ClauseDeclaration::Source {
            member: (9, 1),
            supplier: None,
        };
        let remap = [(decl_from, decl_to)];

        let make_app_prop = |declaration| {
            Proposition::DeclarationIdentity(ClauseIdentity {
                values: vec![ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Boolean),
                    operand: ClauseOperand::Application {
                        declaration,
                        arguments: Vec::new(),
                    },
                }],
                left: 0,
                right: 0,
            })
        };

        let unrelated = Proposition::Conjunction(vec![make_app_prop(decl_other)]);
        assert!(!proposition_mentions_remap(&unrelated, &remap));
        let mut unrelated_clone = unrelated.clone();
        assert!(!remap_callback_relation_proposition(
            &mut unrelated_clone,
            &remap
        ));

        let mut nested = Proposition::Implication {
            premise: Box::new(make_app_prop(decl_other)),
            conclusion: Box::new(Proposition::Boxed(Box::new(make_app_prop(decl_from)))),
        };
        assert!(proposition_mentions_remap(&nested, &remap));
        assert!(remap_callback_relation_proposition(&mut nested, &remap));
        assert!(!proposition_mentions_remap(&nested, &remap));
    }
}
