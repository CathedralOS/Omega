use crate::callables::PublishCallableNamespace;
use crate::declare::boundaries::PublishBoundaryNamespace;
// Lowers already-read machine bodies, signatures, records, boundaries, and
// callables into a Terminal Psi module, `CheckTables`, and `MachineSources`.

use super::storage::finish_storage;
use crate::body::{self, Body, RecordType, Signature, Termination, ValueType};
use crate::publication::SourceOrigin;
use crate::{
    Elaboration, Unpositioned, callables, components, declare, lower, qualifications, read,
    references,
};
use arena::{IdSet, IdTable};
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
        detail: detail.into().into_boxed_str(),
        obligation: None,
    }
}

pub(crate) type TailIdentityCapture<'a> = (
    MachineId,
    MachineId,
    &'a mut Option<(
        terminal_psi::TerminalIdentityTable,
        Vec<std::sync::Arc<str>>,
    )>,
);

/// Optional metadata and prelude-reuse hooks for [`lower_side_table_program`].
#[derive(Default)]
pub(crate) struct SideTableProgramOptions<'a> {
    pub(crate) entry: Option<MachineId>,
    pub(crate) declarations: &'a mut [crate::handoff::PlannedDeclaration],
    pub(crate) domains: &'a [qualifications::ScalarApplication],
    pub(crate) theorems: &'a [terminal_psi::TheoremParameter],
    pub(crate) records: Option<&'a IdTable<StructuralTypeId, RecordType>>,
    pub(crate) requirements: &'a [MachineId],
    pub(crate) binder_crash_relaxations: Option<&'a IdTable<MachineId, [bool; 2]>>,
    pub(crate) callables: Option<&'a callables::CallableNamespace>,
    pub(crate) boundaries: Option<&'a declare::boundaries::BoundaryNamespace>,
    pub(crate) field_openings: Option<&'a read::field_openings::FieldOpenings>,
    pub(crate) schemas: &'a [terminal_psi::TerminalPackageSchema],
    pub(crate) nominal: &'a [qualifications::NominalApplication],
    pub(crate) issued_domains: &'a [crate::handoff::IssuedDomain],
    pub(crate) build_selections: &'a [terminal_check_tables::program::LoweredBuildSelection],
    pub(crate) record_declarations: &'a [crate::handoff::RecordDeclarationIdentity],
    pub(crate) publication: terminal_codec::TerminalPublication,
    pub(crate) prelude_ledger: Option<&'a super::prelude_storage::FinishedPreludeStorageLedger>,
    pub(crate) frozen_tail: Option<&'a crate::handoff::FrozenTailElaboration>,
    pub(crate) capture_tail: Option<TailIdentityCapture<'a>>,
}

/// Lowers side-table-produced bodies, signatures, records, callable contracts/descriptors,
/// and boundary declarations into canonical Terminal Psi (`Elaboration`).
pub(crate) fn lower_side_table_program(
    bodies: &mut IdTable<MachineId, Body>,
    signatures: &mut IdTable<MachineId, Signature>,
    options: SideTableProgramOptions<'_>,
) -> Checked<Elaboration> {
    let SideTableProgramOptions {
        entry,
        declarations,
        domains,
        theorems,
        records,
        requirements,
        binder_crash_relaxations,
        callables,
        boundaries,
        field_openings,
        schemas,
        nominal,
        issued_domains,
        build_selections,
        record_declarations,
        publication,
        prelude_ledger,
        frozen_tail,
        capture_tail,
    } = options;
    let empty_records = IdTable::default();
    let records = records.unwrap_or(&empty_records);
    let empty_callables = callables::CallableNamespace::default();
    let callables = callables.unwrap_or(&empty_callables);
    let empty_boundaries = declare::boundaries::BoundaryNamespace::default();
    let boundaries = boundaries.unwrap_or(&empty_boundaries);
    let empty_field_openings = read::field_openings::FieldOpenings::default();
    let field_openings = field_openings.unwrap_or(&empty_field_openings);

    // Component analysis and retry publication use the same nominal owners.
    // Synthetic machines without a declaration are absent from both sets.
    let mut eligible = IdSet::new();
    let mut park_machines = IdSet::new();
    for declaration in declarations.iter() {
        if declaration.is_core_synchronization() {
            eligible.insert(declaration.machine_id());
            if declaration.name.as_ref() == "park" {
                park_machines.insert(declaration.machine_id());
            }
        }
    }
    let components = prepare_call_components(
        bodies,
        signatures,
        theorems,
        publication,
        entry,
        &|machine| eligible.contains(machine),
        &|machine| {
            let declaration = declarations
                .iter()
                .find(|row| row.machine_id() == machine)?;
            Some((declaration.name.as_ref().to_owned(), declaration.origin?))
        },
    )?;
    let sigs = body::Signatures {
        theorems,
        declarations: &IdTable::default(),
        declaration_aliases: None,
        binder_crash_relaxations,
        machines: signatures,
        boundaries,
    };
    let mut program = lower_program(
        entry,
        bodies,
        &components,
        sigs,
        records,
        requirements,
        callables,
        boundaries,
        publication,
        declarations,
        Some((field_openings, schemas)),
        nominal,
        domains,
        issued_domains,
        build_selections,
        record_declarations,
        prelude_ledger,
        frozen_tail,
        capture_tail,
    )?;
    publish_synchronization_retry_rankings(&eligible, &park_machines, &mut program.module)?;
    Ok(program)
}

/// Validate call positions and prepare the graph once for this body closure.
/// Progress inference and lowering borrow the same component/ranking data.
pub(crate) fn prepare_call_components(
    bodies: &IdTable<MachineId, Body>,
    signatures: &mut IdTable<MachineId, Signature>,
    theorems: &[terminal_psi::TheoremParameter],
    publication: terminal_codec::TerminalPublication,
    runtime_entry: Option<MachineId>,
    sync_retry_eligible: &impl Fn(MachineId) -> bool,
    describe: &impl Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
) -> Checked<components::Components> {
    let workers = worker_budget::current_workers();
    let body_slice = bodies.as_slice();
    if workers > 1 && body_slice.len() >= 64 {
        use worker_budget::prelude::*;
        let first_raw = bodies.first_raw();
        let chunk_len = body_slice.len().div_ceil(workers);
        let chunk_results: Vec<Checked<()>> = body_slice
            .par_chunks(chunk_len)
            .enumerate()
            .map(|(chunk_index, chunk)| {
                let base = chunk_index * chunk_len;
                for (offset, body) in chunk.iter().enumerate() {
                    let machine = MachineId::new(first_raw + (base + offset) as u64)
                        .expect("dense body machine identity");
                    lower::operational::positions(machine, body)?;
                }
                Ok(())
            })
            .collect();
        for result in chunk_results {
            result?;
        }
    } else {
        for (machine, body) in bodies.iter() {
            lower::operational::positions(machine, body)?;
        }
    }
    components::components(
        bodies,
        signatures,
        theorems,
        std::iter::empty(),
        publication != terminal_codec::TerminalPublication::Portable,
        runtime_entry,
        sync_retry_eligible,
        describe,
    )
}

/// For each generic forwarding call (such as `forward2<G>` calling `forward::<G>`),
/// remap any opaque callback result-relation declarations in the callee's published
/// `ensures` from the callee's binder identities to the caller's binder identities,
/// scoped to that exact invocation site.
pub(super) fn lower_program(
    entry: Option<MachineId>,
    bodies: &mut IdTable<MachineId, Body>,
    components: &components::Components,
    signatures: body::Signatures<'_>,
    records: &IdTable<StructuralTypeId, RecordType>,
    requirements: &[MachineId],
    callables: &callables::CallableNamespace,
    boundaries: &declare::boundaries::BoundaryNamespace,
    publication: terminal_codec::TerminalPublication,
    declarations: &mut [crate::handoff::PlannedDeclaration],
    packages: Option<(
        &read::field_openings::FieldOpenings,
        &[terminal_psi::TerminalPackageSchema],
    )>,
    nominal: &[qualifications::NominalApplication],
    domains: &[qualifications::ScalarApplication],
    issued_domains: &[crate::handoff::IssuedDomain],
    build_selections: &[terminal_check_tables::program::LoweredBuildSelection],
    record_declarations: &[crate::handoff::RecordDeclarationIdentity],
    prelude_ledger: Option<&super::prelude_storage::FinishedPreludeStorageLedger>,
    frozen_tail: Option<&crate::handoff::FrozenTailElaboration>,
    mut capture_tail: Option<(
        MachineId,
        MachineId,
        &mut Option<(
            terminal_psi::TerminalIdentityTable,
            Vec<std::sync::Arc<str>>,
        )>,
    )>,
) -> Checked<Elaboration> {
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
            .chain(boundaries.rows.values().map(|boundary| &boundary.signature)),
        &[][..],
        identities,
    )?;
    if let Some((openings, _)) = packages {
        declared.records.field_openings.clone_from(openings);
    }
    let outcomes = crate::outcome::outcomes(
        bodies,
        signatures,
        requirements,
        &[][..],
        callables,
        None,
        &declared.records.inhabitation,
        components,
    )?;
    for declaration in declarations.iter_mut() {
        let outcome = terminal_check_tables::row(
            &outcomes,
            declaration.machine_id(),
            diagnostic,
            Construct::Machine,
        )?;
        if !outcome.service_reach.is_empty() || !outcome.synchronous_entries.is_empty() {
            declaration.require_service_envelope();
        }
    }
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
    let mut tables = CheckTables::default();
    let mut qualifications = qualifications::Qualifications::declare(
        std::mem::take(&mut module.identities),
        declared.structural_domains,
    );
    qualifications.declare_applications(diagnostic, domains)?;
    for entry in record_declarations {
        let target_slot = terminal_psi::types::structural_type_position(
            &module.types.structural_types,
            entry.record_id,
        );
        if let Some(declaration) =
            target_slot.and_then(|slot| module.types.structural_types.get_mut(slot))
        {
            declaration.declaration_identity = qualifications.identities.intern(&entry.declaration);
            match &mut declaration.shape {
                terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                    let mut relevant_names = entry.field_names.iter();
                    for field in fields.iter_mut() {
                        if field.relevance.is_erased() {
                            if let Some(raw_name) = qualifications
                                .identities
                                .text(field.identity)
                                .map(str::to_owned)
                            {
                                field.declaration_identity = qualifications
                                    .identities
                                    .intern(&format!("{}::{raw_name}", entry.declaration));
                            }
                        } else if let Some(field_name) = relevant_names.next() {
                            field.declaration_identity =
                                qualifications.identities.intern(field_name);
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Sum { cases, .. } => {
                    for (case_index, (case, case_name)) in
                        cases.iter_mut().zip(entry.case_names.iter()).enumerate()
                    {
                        case.declaration_identity = qualifications
                            .identities
                            .intern(&format!("{}::{case_name}", entry.declaration));
                        if let Some(case_fields) = entry.case_field_names.get(case_index) {
                            for (field, field_name) in case.fields.iter_mut().zip(case_fields) {
                                field.declaration_identity = qualifications.identities.intern(
                                    &format!("{}::{case_name}::{field_name}", entry.declaration),
                                );
                            }
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::Reference { .. }
                | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::FixedArray { .. }
                | terminal_psi::StructuralTypeShape::Mixed { .. }
                | terminal_psi::StructuralTypeShape::TargetSum { .. }
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => {}
            }
        }
    }
    qualifications.declare_issued_domains(
        diagnostic,
        issued_domains,
        declarations,
        records,
        &mut module.types.structural_types,
    )?;
    for (_, record) in records.iter() {
        for field in record
            .fields()
            .iter()
            .chain(record.cases().iter().flat_map(|case| case.fields.iter()))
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
            };
            if let Some((scalar_type, qualifier)) = resident {
                let set = qualifications.scalar(diagnostic, scalar_type, qualifier)?;
                if !set.is_empty() || qualifier.secrecy.is_secret() {
                    qualifications
                        .catalog
                        .fields
                        .push(terminal_psi::ScalarFieldQualification {
                            field: field.id,
                            value_type: semantic_vocabulary::QualifiedScalarType {
                                scalar_type,
                                qualifications: set,
                                secrecy: qualifier.secrecy,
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
    let mut fixed_array_elements = IdSet::<StructuralTypeId>::new();
    for (_, record) in records.iter() {
        if let crate::StorageShape::FixedArray { element, .. } = record.shape {
            fixed_array_elements.insert(element);
        }
    }
    let mut published_primitives = IdSet::<StructuralTypeId>::new();
    for (value_type, structural_type) in declared.records.primitive_types() {
        if let ValueType::Scalar(scalar_type, qualifier) = value_type {
            let set = qualifications.scalar(diagnostic, scalar_type, qualifier)?;
            let is_fixed_array_element = fixed_array_elements.contains(structural_type);
            if (!set.is_empty() && !is_fixed_array_element) || qualifier.secrecy.is_secret() {
                published_primitives.insert(structural_type);
                qualifications.catalog.primitives.push(
                    terminal_psi::ScalarPrimitiveQualification {
                        structural_type,
                        value_type: semantic_vocabulary::QualifiedScalarType {
                            scalar_type,
                            qualifications: set,
                            secrecy: qualifier.secrecy,
                        },
                    },
                );
            }
        }
    }
    for (structural_type, record) in records.iter() {
        if let crate::StorageShape::PrimitiveScalar {
            scalar_type,
            qualification,
        } = record.shape
            && !qualification.is_none()
        {
            let set = qualifications.scalar(diagnostic, scalar_type, qualification)?;
            if qualification.secrecy.is_secret() && !published_primitives.contains(structural_type)
            {
                published_primitives.insert(structural_type);
                qualifications.catalog.primitives.push(
                    terminal_psi::ScalarPrimitiveQualification {
                        structural_type,
                        value_type: semantic_vocabulary::QualifiedScalarType {
                            scalar_type,
                            qualifications: set,
                            secrecy: qualification.secrecy,
                        },
                    },
                );
            }
        }
    }
    qualifications.mirror_policy_primitive_domains(
        domains,
        diagnostic,
        records,
        declared.records.primitive_homes(),
    )?;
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
                let carrier = match cell {
                    semantic_vocabulary::AtomicCellType::Boolean => "bool8".to_owned(),
                    semantic_vocabulary::AtomicCellType::Integer(integer) => {
                        let prefix = match integer.sign() {
                            semantic_vocabulary::IntegerSign::Signed => 'i',
                            semantic_vocabulary::IntegerSign::Unsigned => 'u',
                        };
                        match integer.width() {
                            Some(semantic_vocabulary::IntegerWidth::Bits(bits)) => {
                                format!("{prefix}{bits}")
                            }
                            Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) => {
                                format!("{prefix}<#{}>", parameter.value.get())
                            }
                            None => prefix.to_string(),
                        }
                    }
                    semantic_vocabulary::AtomicCellType::BoundedInteger(bounds) => {
                        let integer = bounds.integer_type();
                        let prefix = match integer.sign() {
                            semantic_vocabulary::IntegerSign::Signed => 'i',
                            semantic_vocabulary::IntegerSign::Unsigned => 'u',
                        };
                        match integer.width() {
                            Some(semantic_vocabulary::IntegerWidth::Bits(bits)) => {
                                format!("{prefix}{bits}")
                            }
                            Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) => {
                                format!("{prefix}<#{}>", parameter.value.get())
                            }
                            None => prefix.to_string(),
                        }
                    }
                };
                let resident_label = record
                    .identity
                    .split_once(" in ")
                    .map(|(_, rest)| format!("Atomic<{carrier} in {rest}"))
                    .unwrap_or_else(|| format!("Atomic<{carrier}>"));
                return Err(crate::reject(
                    diagnostic,
                    crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                    format!(
                        "an atomic cell starts at zero, but zero is not in every domain of the \
                         resident of `{resident_label}`; an atomic resident's domains must admit zero"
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
                            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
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
    let declaration_envelopes = Vec::new();
    let clause_applications = Vec::new();
    let mut static_reach_applications = Vec::new();
    let mut installed_interrupt_sites = Vec::new();
    let declaration_contracts_length = module.execution.declaration_contracts.len();
    let structural_type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &module.types.structural_types,
    );
    let type_tree_has_requires = crate::lower::places::contents::compute_type_tree_has_requires(
        &module.types.structural_types,
    );
    let default_observations = crate::lower::places::contents::DefaultObservationTable::new(
        &module.types.structural_types,
        Some(&structural_type_index),
        &qualifications.structural,
    );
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
    let body_count = bodies.len();
    let mut last_body_reader_slot: Vec<usize> = (0..body_count).collect();
    // A full component can be read by many entries. Expand its shared
    // member span once, at the last such entry. Sub-loops have distinct spans.
    let mut last_full_reader = vec![0; components.component_count()];
    let mut record_readers = |slot: usize, members: &[MachineId]| {
        for &member in members {
            let member_slot = (member.get() - 1) as usize;
            if member_slot < slot {
                last_body_reader_slot[member_slot] = last_body_reader_slot[member_slot].max(slot);
            }
        }
    };
    for slot in 0..body_count {
        let machine_id = MachineId::new(slot as u64 + 1)
            .ok_or_else(|| foreign(diagnostic, "identity overflow"))?;
        let members = components.invocation_members(machine_id)?;
        if members.len() <= 1 {
            record_readers(slot, members);
            continue;
        }
        let component = components.component_of(slot);
        if std::ptr::eq(members, components.component_members(component).0) {
            last_full_reader[component] = slot;
        } else {
            record_readers(slot, members);
        }
    }
    for (component, slot) in last_full_reader.into_iter().enumerate() {
        if slot > 0 {
            record_readers(slot, components.component_members(component).0);
        }
    }
    let mut deferred_body_releases: Vec<(usize, usize)> = Vec::new();
    for (member_slot, &last_reader_slot) in last_body_reader_slot.iter().enumerate() {
        if last_reader_slot > member_slot {
            deferred_body_releases.push((last_reader_slot, member_slot));
        }
    }
    if deferred_body_releases.len() > 1 {
        deferred_body_releases.sort_unstable_by_key(|&(last_reader_slot, _)| last_reader_slot);
    }
    let mut next_deferred_release = 0usize;
    let empty_body_slots: std::sync::Arc<[crate::body::ValueType]> = std::sync::Arc::from([]);
    let empty_body_statements: std::sync::Arc<[crate::body::Statement]> = std::sync::Arc::from([]);
    let mut released_bodies: Vec<
        Option<(
            std::sync::Arc<[crate::body::ValueType]>,
            std::sync::Arc<[crate::body::Statement]>,
        )>,
    > = Vec::new();
    let take_body_slot = |bodies: &mut IdTable<MachineId, Body>,
                          slot: usize,
                          empty_slots: &std::sync::Arc<[crate::body::ValueType]>,
                          empty_statements: &std::sync::Arc<[crate::body::Statement]>,
                          released: &mut Vec<
        Option<(
            std::sync::Arc<[crate::body::ValueType]>,
            std::sync::Arc<[crate::body::Statement]>,
        )>,
    >| {
        if let Some(machine_id) = MachineId::new(slot as u64 + 1)
            && let Some(body) = bodies.get_mut(machine_id)
            && (!body.slots.is_empty() || !body.statements.is_empty())
        {
            let old_slots = std::mem::replace(&mut body.slots, std::sync::Arc::clone(empty_slots));
            let old_statements = std::mem::replace(
                &mut body.statements,
                std::sync::Arc::clone(empty_statements),
            );
            released.push(Some((old_slots, old_statements)));
        }
    };
    let frozen_range = frozen_tail.map(|tail| {
        (
            tail.first_machine_id.get() as usize,
            tail.last_machine_id.get() as usize,
        )
    });
    // Stream lowering in bounded waves so workers reuse one persistent
    // `MachineScratch` per thread, never materialize a whole-program `Lowered`
    // buffer, and release each source `Body` as soon as its last reader finishes.
    let workers = worker_budget::current_workers();
    let lower_wave = if body_count <= crate::KEEP_WARM_STORAGE_MACHINES {
        body_count.max(1)
    } else {
        (workers * 32).max(1024)
    };
    type Lane = (
        lower::places::contents::MachineScratch,
        Vec<usize>,
        Vec<(usize, Option<Checked<Option<lower::Lowered>>>)>,
    );
    let mut lanes = Vec::<Lane>::new();
    let mut wave_order: Vec<(usize, usize)> = Vec::new();
    let mut wave_slot_locations: Vec<(u32, u32)> = Vec::new();
    let mut build_selection_calls = Vec::new();
    let mut capture_pre_identities: Option<terminal_psi::TerminalIdentityTable> = None;
    let mut capture_valid = capture_tail.is_some();
    module.machines.reserve(body_count);
    let mut machine_table_rows = Vec::with_capacity(body_count);
    let mut machine_source_rows = Vec::with_capacity(body_count);
    let mut loop_rows = terminal_check_tables::LoopCheckingRows::default();
    let mut wave_start = 0usize;
    while wave_start < body_count {
        let wave_end = (wave_start + lower_wave).min(body_count);
        let wave_len = wave_end - wave_start;
        let lane_count = if wave_len >= 16 && workers > 1 {
            workers.min(wave_len)
        } else {
            1
        };
        if lanes.len() < lane_count {
            lanes.resize_with(lane_count, Default::default);
        }
        let active = &mut lanes[..lane_count];
        for (_, assigned, rows) in active.iter_mut() {
            assigned.clear();
            rows.clear();
        }
        if lane_count > 1 {
            // Balance heavy machines across persistent worker lanes by
            // descending statement count (snake-ordered LPT) so stragglers
            // never pile into a single contiguous chunk.
            let weighted = |slot: usize| (slot, bodies.as_slice()[slot].statements.len());
            if wave_len >= 256 {
                use worker_budget::prelude::*;
                wave_order.resize(wave_len, (0, 0));
                wave_order
                    .par_iter_mut()
                    .enumerate()
                    .for_each(|(offset, row)| {
                        *row = weighted(wave_start + offset);
                    });
            } else {
                wave_order.clear();
                wave_order.extend((wave_start..wave_end).map(weighted));
            }
            wave_order.sort_unstable_by(|left, right| {
                right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0))
            });
            for (rank, &(slot, _)) in wave_order.iter().enumerate() {
                let round = rank / lane_count;
                let offset = rank % lane_count;
                let lane = if round % 2 == 0 {
                    offset
                } else {
                    lane_count - 1 - offset
                };
                active[lane].1.push(slot);
            }
        } else {
            active[0].1.extend(wave_start..wave_end);
        }
        {
            let bodies_ref: &IdTable<MachineId, Body> = &*bodies;
            let structural_types_ref = &module.types.structural_types;
            let lower_one = |scratch: &mut lower::places::contents::MachineScratch,
                             position: usize|
             -> Checked<lower::Lowered> {
                let id = MachineId::new(position as u64)
                    .ok_or_else(|| foreign(diagnostic, "identity overflow"))?;
                let component = components.invocation_members(id)?;
                let non_tail_component = components.non_tail_members(id)?;
                let contract = u64::try_from(declaration_contracts_length)
                    .ok()
                    .and_then(|count| count.checked_add(id.get()))
                    .and_then(semantic_vocabulary::ContractId::new)
                    .ok_or_else(|| foreign(id, "contract identity overflow"))?;
                let realized_guarantees = Vec::new();
                let is_requirement = if requirements_strictly_ascending && requirements.len() > 8 {
                    requirements.binary_search(&id).is_ok()
                } else {
                    requirements.contains(&id)
                };
                let mut lower_members = |component: &[MachineId]| {
                    lower::machine_with_read_only_qualifications(
                        scratch,
                        id,
                        contract,
                        bodies_ref,
                        component,
                        non_tail_component,
                        components.has_separate_entry(id),
                        &components.forwarded_consts,
                        &components.frame_types,
                        signatures,
                        &outcomes,
                        &declared.records,
                        structural_types_ref,
                        Some(&structural_type_index),
                        &type_tree_has_requires,
                        &default_observations,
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
                lowered.tables.has_body_law_contract = false;
                lower::preapply_machine_qualifications_read_only(&mut lowered, &qualifications)?;
                Ok(lowered)
            };
            let lower_slot = |scratch: &mut lower::places::contents::MachineScratch,
                              slot: usize| {
                let position = slot + 1;
                if frozen_range.is_some_and(|(first, last)| (first..=last).contains(&position)) {
                    Ok(None)
                } else {
                    lower_one(scratch, position).map(Some)
                }
            };
            let fill = |(scratch, assigned, rows): &mut Lane| {
                rows.reserve(assigned.len().saturating_sub(rows.len()));
                rows.extend(
                    assigned
                        .iter()
                        .copied()
                        .map(|slot| (slot, Some(lower_slot(scratch, slot)))),
                );
            };
            if lane_count > 1 {
                use worker_budget::prelude::*;
                active.par_iter_mut().for_each(fill);
            } else {
                fill(&mut active[0]);
            }
        }
        wave_slot_locations.clear();
        wave_slot_locations.resize(wave_len, (u32::MAX, u32::MAX));
        for (lane_index, (_, _, rows)) in active.iter().enumerate() {
            for (row_index, &(slot, _)) in rows.iter().enumerate() {
                wave_slot_locations[slot - wave_start] = (lane_index as u32, row_index as u32);
            }
        }
        for (wave_offset, &(lane_index, row_index)) in wave_slot_locations.iter().enumerate() {
            let lowered = active[lane_index as usize].2[row_index as usize]
                .1
                .take()
                .expect("wave slot lowered");
            let zero_index = wave_start + wave_offset;
            let position = zero_index + 1;
            let Some(mut lowered) = lowered? else {
                let tail = frozen_tail.expect("frozen_tail present when slot skipped");
                let offset = position - (tail.first_machine_id.get() as usize);
                let frozen_entry = &tail.entries[offset];
                if offset == 0 {
                    if !super::prelude_storage::frozen_tail_prefix_identities_compatible(
                        tail,
                        qualifications.identities.as_table(),
                    ) {
                        return Err(foreign(
                            frozen_entry.machine.id,
                            "frozen prelude tail identity table prefix mismatch",
                        ));
                    }
                    for text in tail.added_identities.iter() {
                        let _ = qualifications.identities.intern(text);
                    }
                }
                module.machines.push(frozen_entry.machine.clone());
                machine_table_rows.push(frozen_entry.tables.clone());
                machine_source_rows.push(frozen_entry.sources.clone());
                continue;
            };
            // Intern equal rows in machine order, after workers release their bodies.
            // Each member still owns its entry, edges, roots and proof obligations.
            if components.invocation_members(lowered.machine.id)?.len() > 1 {
                loop_rows.retain(&mut lowered.tables);
            }
            let in_capture_tail = capture_tail.as_ref().is_some_and(|(first, last, _)| {
                position >= first.get() as usize && position <= last.get() as usize
            });
            if in_capture_tail && capture_pre_identities.is_none() {
                capture_pre_identities = Some(qualifications.identities.snapshot());
            }
            if in_capture_tail
                && (!lowered.packages.openings.is_empty()
                    || !lowered.packages.sites.is_empty()
                    || !lowered.outputs.invariants.is_empty()
                    || !lowered.outputs.theorem_applications.is_empty()
                    || !lowered.outputs.theorem_citations.is_empty()
                    || !lowered.outputs.static_reach_applications.is_empty()
                    || !lowered.outputs.installed_interrupts.is_empty()
                    || !lowered.outputs.designated.is_empty())
            {
                capture_valid = false;
            }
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
            module.machines.push(lowered.machine);
            // Machines are lowered in identity order and each machine's heads in
            // block order, which is the order the module's roster requires.
            module
                .proofs
                .scalar_block_invariants
                .extend(lowered.outputs.invariants);
            module
                .proofs
                .theorem_applications
                .extend(lowered.outputs.theorem_applications);
            machine_table_rows.push(lowered.tables);
            machine_source_rows.push(lowered.sources);
            module
                .proofs
                .theorem_citations
                .extend(lowered.outputs.theorem_citations);
            static_reach_applications.extend(lowered.outputs.static_reach_applications);
            for (operation, site) in lowered.outputs.installed_interrupts {
                installed_interrupt_sites.push((lowered_id, operation, site));
            }
            for (operation, designated) in lowered.outputs.designated {
                if let Some(index) = designated.selection_index
                    && let Some(selection) = build_selections.get(index as usize)
                {
                    build_selection_calls.push(
                        terminal_check_tables::program::LoweredBuildSelectionCall {
                            machine: lowered_id,
                            operation,
                            selection: selection.clone(),
                        },
                    );
                }
            }
        }
        for (slot, &last_reader) in last_body_reader_slot
            .iter()
            .enumerate()
            .take(wave_end)
            .skip(wave_start)
        {
            if last_reader == slot {
                take_body_slot(
                    bodies,
                    slot,
                    &empty_body_slots,
                    &empty_body_statements,
                    &mut released_bodies,
                );
            }
        }
        while next_deferred_release < deferred_body_releases.len()
            && deferred_body_releases[next_deferred_release].0 < wave_end
        {
            let (_, member_slot) = deferred_body_releases[next_deferred_release];
            take_body_slot(
                bodies,
                member_slot,
                &empty_body_slots,
                &empty_body_statements,
                &mut released_bodies,
            );
            next_deferred_release += 1;
        }
        if lane_count > 1 && released_bodies.len() >= 64 {
            use worker_budget::prelude::*;
            let drop_chunk = released_bodies.len().div_ceil(lane_count);
            released_bodies
                .par_chunks_mut(drop_chunk)
                .for_each(|chunk| {
                    for entry in chunk {
                        entry.take();
                    }
                });
        }
        released_bodies.clear();
        wave_start = wave_end;
    }
    tables.machines = IdTable::from_rows(
        machine_table_rows
            .into_iter()
            .enumerate()
            .map(|(slot, row)| (MachineId::new(slot as u64 + 1).expect("nonzero"), row)),
    )
    .expect("dense lowered machine tables");
    let mut sources = IdTable::from_rows(
        machine_source_rows
            .into_iter()
            .enumerate()
            .map(|(slot, row)| (MachineId::new(slot as u64 + 1).expect("nonzero"), row)),
    )
    .expect("dense lowered machine sources");
    if workers > 1 && lanes.len() > 1 {
        use worker_budget::prelude::*;
        lanes.into_par_iter().for_each(drop);
    } else {
        drop(lanes);
    }
    drop(default_observations);
    drop(type_tree_has_requires);
    if let Some((_, _, out_slot)) = capture_tail.as_mut()
        && capture_valid
        && let Some(pre_identities) = capture_pre_identities
    {
        let mut added_identities = Vec::new();
        let mut identity_index = 1u32;
        while pre_identities
            .text(terminal_psi::TerminalIdentityIndex(identity_index))
            .is_some()
        {
            identity_index += 1;
        }
        while let Some(text) = qualifications
            .identities
            .text(terminal_psi::TerminalIdentityIndex(identity_index))
        {
            added_identities.push(std::sync::Arc::from(text));
            identity_index += 1;
        }
        **out_slot = Some((pre_identities, added_identities));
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
    qualifications.mirror_policy_primitive_domains(
        domains,
        diagnostic,
        records,
        declared.records.primitive_homes(),
    )?;
    if !signatures.theorems.is_empty() {
        module
            .proofs
            .theorem_parameters
            .extend_from_slice(signatures.theorems);
        module
            .proofs
            .theorem_parameters
            .sort_by_key(|row| (row.machine, row.proof_position));
        let prepared_carriers = {
            let sums = terminal_semantics::theorems::module_sums(&module);
            let prepare_carrier = |parameter: &terminal_psi::TheoremParameter| {
                let expected = terminal_semantics::theorems::contract_type(
                    &parameter.contract,
                    &sums,
                    &mut mathematical_kernel::Budget::default(),
                )
                .map_err(|detail| foreign(parameter.machine, detail))?;
                let carrier_key = terminal_codec::theorem_implication_key(
                    &expected.arena,
                    &mathematical_kernel::MathematicalProofEvidence {
                        signature: expected.signature,
                        level_arity: 0,
                        context: Vec::new(),
                        term: expected.ty,
                        expected: expected.ty,
                    },
                )
                .map_err(|_| {
                    foreign(
                        parameter.machine,
                        "logical parameter has no canonical mathematical type",
                    )
                })?;
                Ok((parameter.machine, parameter.proof_position, carrier_key))
            };
            if workers > 1 && module.proofs.theorem_parameters.len() >= 16 {
                use worker_budget::prelude::*;
                module
                    .proofs
                    .theorem_parameters
                    .par_iter()
                    .map(prepare_carrier)
                    .collect::<Checked<Vec<_>>>()?
            } else {
                module
                    .proofs
                    .theorem_parameters
                    .iter()
                    .map(prepare_carrier)
                    .collect::<Checked<Vec<_>>>()?
            }
        };
        for (machine_id, proof_position, carrier_key) in prepared_carriers {
            let identity_name = format!("theorem::{}::{}", machine_id.get(), proof_position);
            let type_identity = qualifications.identities.intern(&identity_name);
            if !module
                .types
                .mathematical_carriers
                .iter()
                .any(|row| row.type_identity == type_identity)
            {
                module.types.mathematical_carriers.push(
                    terminal_psi::TerminalMathematicalCarrier {
                        type_identity,
                        carrier_key,
                    },
                );
            }
            if let Some(slot) = module.machine_position(machine_id) {
                let machine = &mut module.machines[slot];
                machine
                    .contract
                    .erased_proof_formals
                    .push(terminal_psi::ErasedProofFormal {
                        source: terminal_psi::ProofFormalSource::GenericParameter(proof_position),
                        type_identity,
                    });
            }
        }
    }
    module.identities = std::mem::take(&mut qualifications.identities).build();
    boundaries.publish_into(
        diagnostic,
        declare::boundaries::BoundaryPublishInputs {
            signatures: signatures.machines,
            outcomes: &outcomes,
            records: &declared.records,
            callables,
            structural_type_index: Some(&structural_type_index),
        },
        &module.types.structural_types,
        &mut module.identities,
        &mut module.interfaces,
        &mut qualifications,
        prelude_ledger,
    )?;
    let next_callable_obligation = callables.publish_catalog_into(
        diagnostic,
        signatures.machines,
        &outcomes,
        &declared.records,
        boundaries,
        &tables,
        &mut qualifications,
        &module.machines,
        &module.types.structural_types,
        &mut module.identities,
        &mut module.execution.callables,
        Some(&structural_type_index),
    )?;
    drop(structural_type_index);
    callables.publish_refinement_obligations(diagnostic, next_callable_obligation, &mut module)?;
    module.execution.callables.declaration_envelopes = declaration_envelopes;
    let external_provider_candidates = Vec::new();
    let (static_schemas, static_conformances): (
        Vec<terminal_check_tables::contracts::StaticSchemaQuestion>,
        Vec<terminal_check_tables::contracts::StaticConformanceQuestion>,
    ) = (Vec::new(), Vec::new());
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
    let mut program = Elaboration {
        purpose: terminal_check_tables::program::PublicationPurpose::Program,
        installation_bound_refinement: None,
        module,
        tables,
        sources: sources.into(),
        boundaries: IdTable::default(),
        boundary_owners: IdTable::default(),
        boundary_files: Vec::new(),
        build_request_boundaries: Vec::new(),
        build_record_names: Vec::new(),
        record_spans: Vec::new(),
        build_protocol_boundaries: Vec::new(),
        names: Default::default(),
        callable_requires_origins: callables
            .contracts
            .map(|_, contract| contract.requires_origins.clone()),
        data_type_requires_origins: Vec::new(),
        data_requires_origins: Vec::new(),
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
        reach: Default::default(),
        external_provider_candidates,
        static_schemas,
        static_conformances,
        predicate_sources: Vec::new(),
        clause_applications,
        build_selection_calls,
        calling_policy_requests: Vec::new(),
        callback_bound_violations: Vec::new(),
        boundary_display_names: Vec::new(),
    };
    crate::post_elaboration::publish_machine_declarations(
        declarations,
        signatures.machines,
        &mut program.module,
    )?;
    Ok(program)
}

fn publish_synchronization_retry_rankings(
    eligible: &IdSet<MachineId>,
    park_machines: &IdSet<MachineId>,
    module: &mut terminal_psi::TerminalModule,
) -> Checked<()> {
    if eligible.is_empty() {
        return Ok(());
    }
    let wait_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            boundary.declaration.as_ref().is_some_and(|decl| {
                let semantic = module
                    .identities
                    .text(decl.source.semantic_declaration)
                    .unwrap_or("");
                let callable = module.identities.text(decl.source.callable).unwrap_or("");
                semantic.contains("AtomicParking")
                    && (callable == "wait" || callable.ends_with("::wait"))
            })
        })
        .map(|boundary| boundary.id)
        .collect();
    let mismatched_cases: Vec<semantic_vocabulary::StructuralCaseId> = module
        .types
        .structural_types
        .iter()
        .filter(|ty| {
            module
                .identities
                .text(ty.identity)
                .is_some_and(|name| name.contains("AtomicCompareExchangeOutcome"))
        })
        .filter_map(|ty| match &ty.shape {
            terminal_psi::StructuralTypeShape::Sum { cases } => cases.iter().find_map(|case| {
                module
                    .identities
                    .text(case.identity)
                    .is_some_and(|name| name == "Mismatched" || name.ends_with("::Mismatched"))
                    .then_some(case.id)
            }),
            _ => None,
        })
        .collect();
    for id in eligible.iter() {
        let Some(position) = module.machine_position(id) else {
            continue;
        };
        {
            let machine = &module.machines[position];
            if machine.ranked_scc.is_some()
                || machine.contract.termination != semantic_vocabulary::Termination::Terminates
            {
                continue;
            }
        }
        let blocks =
            crate::elaboration::wave_bodies::machine_blocks_cow(module, position).into_owned();
        let machine = &mut module.machines[position];
        let Ok(components) = terminal_semantics::control_graph::control_cycle_members(machine)
        else {
            continue;
        };
        if components.is_empty() {
            continue;
        }
        let machine_has_cas = blocks.iter().any(|block| {
            block.operations.iter().any(|operation| {
                matches!(
                    &operation.kind,
                    terminal_psi::OperationKind::AtomicAccess {
                        event: terminal_psi::AtomicAccessEvent::CompareExchange { .. },
                        ..
                    }
                )
            })
        });
        let mut cycles = Vec::with_capacity(components.len());
        for members in components {
            let mut edges = Vec::new();
            for &member in &members {
                let Some(block) = blocks
                    .get(usize::try_from(member.get() - 1).unwrap_or(usize::MAX))
                    .filter(|block| block.id == member)
                else {
                    continue;
                };
                let block_parks = block.operations.iter().any(|operation| {
                    if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                        &operation.kind
                    {
                        return wait_boundaries.contains(boundary);
                    }
                    operation
                        .kind
                        .module_invocation()
                        .is_some_and(|call| park_machines.contains(call.callee))
                });
                let mismatched_edge = if machine_has_cas {
                    match &block.terminator {
                        terminal_psi::Terminator::StructuralCase { cases, .. } => {
                            cases.iter().find_map(|arm| {
                                mismatched_cases.contains(&arm.case).then_some(arm.edge)
                            })
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                for (edge_id, target) in block
                    .terminator
                    .successor_edges()
                    .into_iter()
                    .filter(|(_, target)| members.binary_search(target).is_ok())
                {
                    let kind = if block_parks {
                        terminal_psi::TerminalSynchronizationRetryKind::ParkedWait
                    } else if mismatched_edge == Some(edge_id) {
                        terminal_psi::TerminalSynchronizationRetryKind::CompareExchangeContention
                    } else {
                        terminal_psi::TerminalSynchronizationRetryKind::ControlFlow
                    };
                    edges.push(terminal_psi::TerminalSynchronizationRetryEdge {
                        edge: edge_id,
                        source: block.id,
                        target,
                        kind,
                    });
                }
            }
            cycles.push(terminal_psi::TerminalSynchronizationRetryCycle {
                blocks: members,
                edges,
            });
        }
        if !cycles.is_empty() {
            machine.ranked_scc = Some(terminal_psi::TerminalRankedScc::SynchronizationRetry(
                cycles,
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(crate) struct TailStorageCapture<'a> {
    pub(crate) first_machine_id: MachineId,
    pub(crate) last_machine_id: MachineId,
    pub(crate) pre_identities: &'a terminal_psi::TerminalIdentityTable,
    pub(crate) added_identities: &'a [std::sync::Arc<str>],
}

#[derive(Default, Clone, Copy)]
pub(crate) struct FinishSideTableStorageOptions<'a> {
    pub(crate) sources: Option<&'a crate::handoff::SourceOriginMap>,
    pub(crate) prelude_ledger: Option<&'a super::prelude_storage::FinishedPreludeStorageLedger>,
    pub(crate) frozen_tail: Option<&'a crate::handoff::FrozenTailElaboration>,
    pub(crate) capture_tail: Option<TailStorageCapture<'a>>,
}

pub(crate) fn finish_side_table_storage(
    diagnostic: MachineId,
    program: &mut Elaboration,
    options: FinishSideTableStorageOptions<'_>,
) -> Checked<Option<crate::handoff::FrozenTailElaboration>> {
    // Infer storage facts against the same nominal types as the checker and
    // wire reader. A carrier made of plain fields does not prove that a
    // shared borrow of the opaque type excludes interior mutation. Hide the
    // fields before building or reusing descriptor rows, including callees.
    let physical = program
        .module
        .take_opaque_storage_shapes()
        .map_err(|detail| foreign(diagnostic, detail))?;
    let result = finish_guest_storage(diagnostic, program, options);
    physical
        .restore(&mut program.module)
        .map_err(|detail| foreign(diagnostic, detail))?;
    result
}

fn finish_guest_storage(
    diagnostic: MachineId,
    program: &mut Elaboration,
    options: FinishSideTableStorageOptions<'_>,
) -> Checked<Option<crate::handoff::FrozenTailElaboration>> {
    let FinishSideTableStorageOptions {
        sources,
        prelude_ledger,
        frozen_tail,
        capture_tail,
    } = options;
    let (tail_finished_slots, tail_spliced_origins, tail_seeded_semantics) =
        if let Some(tail) = frozen_tail {
            let machine_count = program.module.machines.len();
            let mut finished = vec![false; machine_count];
            let mut origins = Vec::new();
            let mut seeded = Vec::new();
            let first_slot = (tail.first_machine_id.get() - 1) as usize;
            for (offset, entry) in tail.entries.iter().enumerate() {
                let slot = first_slot + offset;
                if slot < machine_count {
                    finished[slot] = true;
                    origins.extend_from_slice(&entry.data_requires_origins);
                    if let Some(semantics) = &entry.semantics {
                        seeded.push((slot, semantics.clone()));
                    }
                }
            }
            (Some(finished), Some(origins), Some(seeded))
        } else {
            (None, None, None)
        };
    let prelude_session = if frozen_tail.is_some() {
        None
    } else {
        prelude_ledger.and_then(|ledger| {
            super::prelude_storage::FinishedPreludeSession::prepare(program, sources, ledger)
        })
    };
    let empty_finished: &[bool] = &[];
    let empty_origins: &[(MachineId, semantic_vocabulary::OperationId, u32, u32)] = &[];
    let empty_updates: &[((terminal_psi::TerminalIdentityIndex, [u8; 32]), [u8; 32])] = &[];
    let empty_semantics: &[(usize, terminal_semantics::BorrowedStorageMachineSemantics)] = &[];
    let (finished_slots, spliced_origins, spliced_updates, seeded_semantics, keep_retained) =
        if let (Some(finished), Some(origins), Some(seeded)) = (
            tail_finished_slots.as_deref(),
            tail_spliced_origins.as_deref(),
            tail_seeded_semantics.as_deref(),
        ) {
            (finished, origins, empty_updates, seeded, false)
        } else {
            match prelude_session.as_ref() {
                Some(session) => (
                    session.finished_slots.as_slice(),
                    session.spliced_data_requires_origins.as_slice(),
                    session.spliced_contract_updates.as_slice(),
                    session.seeded_semantics.as_slice(),
                    session.has_pending_records() || capture_tail.is_some(),
                ),
                None => (
                    empty_finished,
                    empty_origins,
                    empty_updates,
                    empty_semantics,
                    capture_tail.is_some(),
                ),
            }
        };
    let parallel = program.module.machines.len() > 1 && worker_budget::current_workers() > 1;
    let analyses =
        terminal_semantics::ModuleAnalyses::new_for_storage(&program.module, parallel)
            .map_err(|error| references::results::graph_unavailable(&program.module, error))?;
    let carried = references::results::publish(
        program,
        &[],
        finished_slots,
        Some(analyses.into_reusable()),
        seeded_semantics,
        parallel,
    )?;
    let mut retained_analyses = finish_storage(
        diagnostic,
        program,
        &mut Vec::new(),
        carried,
        super::storage::StorageFinishOptions {
            finished_slots,
            spliced_origins,
            spliced_contract_updates: spliced_updates,
            keep_retained_analyses: keep_retained,
            parallel,
        },
    )?;
    // Use the same local alternatives as the checker. Receivers recompute
    // these demands against the final published provider candidates.
    program.with_provisional_provider_candidates(|program| {
        publish_frame_demands(diagnostic, program)
    })?;
    let captured_tail = if let Some(capture) = capture_tail {
        super::prelude_storage::FinishedPreludeSession::try_capture_frozen_tail(
            program,
            sources,
            retained_analyses.as_mut(),
            capture.first_machine_id,
            capture.last_machine_id,
            capture.pre_identities.clone(),
            capture.added_identities.to_vec(),
        )
    } else {
        None
    };
    if let (Some(session), Some(ledger)) = (prelude_session, prelude_ledger) {
        session.finish_and_record(program, retained_analyses.as_mut(), ledger);
    }
    drop(retained_analyses);
    // Pack finalized machine columns once across disjoint wave chunks in
    // parallel and trim the machine table. Only re-home module declarations
    // (in parallel) and purge worker pages when the module exceeds the
    // warm-storage budget.
    let rehome_module_declarations =
        program.module.machines.len() > crate::KEEP_WARM_STORAGE_MACHINES;
    program.module.pack_machine_columns_in_waves_with_rehome(
        crate::MACHINE_WAVE,
        rehome_module_declarations,
        |machines, chunk, pack_slice| {
            if parallel && machines.len() > chunk {
                use worker_budget::prelude::*;
                machines.par_chunks_mut(chunk).for_each(pack_slice);
            } else {
                for wave in machines.chunks_mut(chunk) {
                    pack_slice(wave);
                }
            }
        },
        |tasks| {
            if parallel {
                use worker_budget::prelude::*;
                Vec::from(tasks).into_par_iter().for_each(|task| task.run());
            } else {
                for task in tasks {
                    task.run();
                }
            }
        },
    );
    if program.module.machines.len() >= 256 {
        program.tables.pack_for_checking();
        if rehome_module_declarations {
            worker_budget::purge_phase_memory();
        }
    }
    Ok(captured_tail)
}

fn publish_frame_demands(diagnostic: MachineId, program: &mut Elaboration) -> Checked<()> {
    // Frame demand depends on the completed suspension frontiers.
    use terminal_semantics::calls::owned_activation::{caller_demand, prepare_shape};
    let module = &mut program.module;
    for boundary in &module.interfaces.boundary_machines {
        if matches!(
            boundary
                .declaration
                .as_ref()
                .map(|checked| checked.execution),
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
            ))
        ) {
            let demand = prepare_shape(module, boundary)
                .and_then(|shape| caller_demand(module, shape.selected))
                .map_err(|reason| foreign(diagnostic, reason))?;
            module.execution.task_activation_demands.push(demand);
        }
    }
    module
        .execution
        .task_activation_demands
        .sort_by_key(|demand| {
            (
                demand.report_fingerprint,
                demand.machine_callable_identity,
                demand.entry,
            )
        });
    Ok(())
}
