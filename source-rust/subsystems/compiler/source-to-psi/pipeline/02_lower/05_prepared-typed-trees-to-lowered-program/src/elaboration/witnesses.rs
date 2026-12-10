//! Conformance, callable-contract, and polymorphic-callback refinement checks.

#[cfg(any(test, feature = "test-support"))]
use super::finish::capture_source_questions;
use super::finish::{BodyScope, finish_reading, finish_reading_into};
#[cfg(any(test, feature = "test-support"))]
use super::forms::declaration_context;
use super::forms::{CalleeSummaries, is_generic_template, read_bodies};
#[cfg(any(test, feature = "test-support"))]
use super::program::lower_program;
#[cfg(any(test, feature = "test-support"))]
use crate::Elaboration;
use crate::body::{self, ArmGuard, Body, Expression, ExpressionKind, Statement, Target};
use crate::publication::PreparedProgram;
#[cfg(any(test, feature = "test-support"))]
use crate::publication::identity as foreign;
use crate::shared::SharedReading;
#[cfg(any(test, feature = "test-support"))]
use crate::shared::shared_reading;
use crate::source_state::TypedTrees;
use crate::{CallbackWitness, SourceOrigin, Unpositioned, read, reject};
use arena::IdTable;
use semantic_vocabulary::{MachineId, PackageKeyIdentity};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};

pub(crate) struct WitnessInputs<'scope> {
    pub(crate) captures: SharedReading,
    pub(crate) purpose: source_provenance::DependencyScope,
    pub(crate) outcome_subjects: Option<&'scope [Option<PackageKeyIdentity>]>,
    pub(crate) callee_summaries: Option<&'scope CalleeSummaries>,
    pub(crate) selected_boundary_providers:
        Option<&'scope arena::HandleKeyMap<(u32, u32), Option<SymbolHandle>>>,
    pub(crate) parallel_machines: bool,
}

/// Builds the conformance check for `implementation` against `requirement`:
/// a synthetic entry with the requirement's formals, result, and contract
/// whose body calls `implementation` once and returns its result. Checking it
/// proves that `implementation` refines `requirement` (machines.md, "Machines
/// and contract refinement"): the requirement's `requires` implies the
/// implementation's `requires`, and the implementation's `ensures` implies
/// the requirement's `ensures`. Nothing ever runs this synthetic entry.
///
/// `arguments` supplies literal values for the requirement's value parameters
/// in declaration order (`Selected::value_arguments`); `implementation` is the
/// matching stage-04 specialization (or empty when there are no value parameters).
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_witness(
    typed: &TypedTrees,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    arguments: &[semantic_vocabulary::ScalarTerm],
    implementation: SymbolHandle,
) -> Checked<Elaboration> {
    prepare_witness(
        typed,
        declaring_trait,
        requirement,
        arguments,
        implementation,
        None,
        WitnessInputs {
            captures: shared_reading(typed),
            purpose: declaration_context(typed, implementation),
            outcome_subjects: None,
            callee_summaries: None,
            selected_boundary_providers: None,
            parallel_machines: worker_budget::current_workers() > 1,
        },
    )
    .and_then(PreparedProgram::into_check_form)
}

/// Creates the empty `read::Program` for checking `implementation`.
fn witness_program<'source>(
    typed: &'source TypedTrees,
    implementation: SymbolHandle,
    inputs: &WitnessInputs<'_>,
) -> read::Program<'source> {
    let generic = typed
        .machine_by_symbol(implementation)
        .is_some_and(|machine| is_generic_template(typed, machine));
    let mut program =
        read::Program::with_captures(typed, generic, inputs.purpose, inputs.captures.clone());
    if let Some(providers) = inputs.selected_boundary_providers {
        program.selected_boundary_providers = providers.clone();
    }
    program.local_summary_scope = inputs
        .outcome_subjects
        .map(|subjects| read::LocalSummaryScope::Witness(subjects.to_vec()));
    program
}

/// Returns true if selecting `implementation` under `selected` proves the same
/// refinement as its conformance row alone, so that row's proof covers it.
///
/// `selected` can fail if it names another declaration or conflicts with the
/// row's header, or it can supply a contract when `implementation` owns no
/// parameterized trait row (`read::Program::witnessed`). This checks only the
/// header and never treats a header-supplied contract as the row's own.
pub(crate) fn selected_witness_is_declared<'source>(
    typed: &'source TypedTrees,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    arguments: &[semantic_vocabulary::ScalarTerm],
    implementation: SymbolHandle,
    selected: &'source crate::source_state::signature::StateSignature,
    inputs: WitnessInputs<'_>,
) -> bool {
    witness_program(typed, implementation, &inputs)
        .witnessed(
            declaring_trait,
            requirement,
            arguments,
            implementation,
            Some(selected),
        )
        .is_ok_and(|(_, source)| source == read::WitnessRequirement::Declared)
}

pub(crate) fn prepare_witness<'source>(
    typed: &'source TypedTrees,
    declaring_trait: SymbolHandle,
    requirement: SymbolHandle,
    arguments: &[semantic_vocabulary::ScalarTerm],
    implementation: SymbolHandle,
    expected: Option<&'source crate::source_state::signature::StateSignature>,
    inputs: WitnessInputs<'_>,
) -> Checked<PreparedProgram<'source>> {
    let parallel_machines = inputs.parallel_machines;
    let summaries = inputs.callee_summaries;
    let mut program = witness_program(typed, implementation, &inputs);
    let (entry, _) = program.witnessed(
        declaring_trait,
        requirement,
        arguments,
        implementation,
        expected,
    )?;
    let req_template = typed
        .closed_requirement_application(requirement)
        .map_or(requirement, |closed| closed.template);
    let implementing = typed
        .refined_witness_header(requirement)
        .map_or(requirement, |(template, _)| template);
    let callee = program.implementation(implementation, declaring_trait, implementing)?;
    if typed
        .trait_machine_signature(req_template)
        .is_some_and(|(owner, _)| owner.is_boundary)
    {
        program.witness_boundary_requirement = Some((callee, req_template));
    }
    let bodies = witness_call(&mut program, entry, callee)?;
    let can_stub_callee = summaries.is_some_and(|summaries| {
        program.witness_boundary_requirement.is_none()
            && summaries
                .get(implementation)
                .is_some_and(|summary| summary.fixed_root_body.is_some())
            && program.signatures.get(entry).is_some_and(|sig| {
                sig.ensures.is_empty()
                    && sig.membership_ensures.is_empty()
                    && sig.content_ensures.is_empty()
            })
    });
    let scope = match summaries {
        Some(summaries) => BodyScope::UpTo {
            last_body: if can_stub_callee { entry } else { callee },
            summaries,
        },
        None => BodyScope::All,
    };
    let mut retry_without_stubs = false;
    let result = finish_reading_into(
        program,
        Some(entry),
        bodies,
        None,
        None,
        None,
        &mut Vec::new(),
        parallel_machines,
        scope,
        summaries.is_some().then_some(&mut retry_without_stubs),
    );
    if retry_without_stubs {
        return prepare_witness(
            typed,
            declaring_trait,
            requirement,
            arguments,
            implementation,
            expected,
            WitnessInputs {
                callee_summaries: None,
                ..inputs
            },
        );
    }
    let mut prepared = result?;
    // A callee summary describes its operational envelope and write ceiling.
    // Checking which caller may access a governed path also needs the actual
    // reads and writes in its callees. Only rebuild witnesses that used a
    // summary and discovered such a policy in their own lowered declarations.
    if let Some(summaries) = summaries {
        let form = &prepared.program;
        let types = &form.module.types;
        let has_access_rules = types
            .structural_domains
            .iter()
            .filter_map(|domain| domain.access_policy.as_ref())
            .chain(
                types
                    .scalar_qualifications
                    .domains
                    .iter()
                    .filter_map(|domain| domain.access_policy.as_ref()),
            )
            .any(|policy| policy.has_operation_rules());
        if has_access_rules
            && form.requirements.iter().any(|id| {
                form.machines
                    .get(*id)
                    .is_some_and(|symbol| summaries.get(*symbol).is_some())
            })
        {
            return prepare_witness(
                typed,
                declaring_trait,
                requirement,
                arguments,
                implementation,
                expected,
                WitnessInputs {
                    callee_summaries: None,
                    ..inputs
                },
            );
        }
    }
    if typed
        .trait_machine_signature(requirement)
        .is_some_and(|(owner, signature)| {
            owner.is_boundary && signature.service_reach_is_installation_bound
        })
    {
        prepared.program.installation_bound_refinement = Some(entry);
    }
    Ok(prepared)
}

/// The declaration supplying a callable's published contract. An applied
/// signature is already instantiated by the typed-tree application owner.
#[derive(Clone, Copy)]
#[cfg(any(test, feature = "test-support"))]
pub enum CallableDeclaration<'a> {
    Signature(&'a crate::source_state::signature::StateSignature),
    Machine(SymbolHandle),
}

/// Prepares a logical refinement check without reading the supplied body.
#[cfg(any(test, feature = "test-support"))]
pub fn elaborate_callable_witness<'a>(
    typed: &'a TypedTrees,
    required: &'a crate::source_state::signature::StateSignature,
    supplied: CallableDeclaration<'a>,
) -> Checked<Elaboration> {
    let mut program = read::Program::with_captures(
        typed,
        false,
        declaration_context(typed, required.symbol),
        shared_reading(typed),
    );
    let entry = program.witnessed_signature(required, &[], None)?;
    let callee = program.callable_contract(supplied)?;
    let bodies = witness_call(&mut program, entry, callee)?;
    finish_logical_witness(program, entry, bodies).and_then(PreparedProgram::into_check_form)
}

/// Builds the positional forwarding call for a conformance or callable-contract
/// check. Callers keep their own body ownership and publication rules.
fn witness_call(
    program: &mut read::Program<'_>,
    entry: MachineId,
    callee: MachineId,
) -> Checked<IdTable<MachineId, Body>> {
    let required =
        terminal_check_tables::row(&program.signatures, entry, entry, Construct::Machine)?.clone();
    let mut supplied =
        terminal_check_tables::row(&program.signatures, callee, entry, Construct::Machine)?.clone();
    program.record_witness_nominal_call(entry, callee, &required, &supplied)?;
    program.apply_forwarded_array_lengths(entry, callee, &required, &mut supplied);
    let supplied_machine = program
        .symbols
        .get(callee)
        .copied()
        .unwrap_or_else(SymbolHandle::invalid);
    // The implementation's lifetimes are its own; it refines the
    // requirement when its signature is the requirement's once they are
    // instantiated, as the witness's call instantiates them.
    if !program.same_signature(entry, &required, &supplied, supplied_machine)? {
        return Err(reject(
            entry,
            SourceOrigin::Unpositioned(Unpositioned::ConformanceWitness),
            "implementation signature differs from the requirement's",
        ));
    }
    let source = SourceOrigin::Unpositioned(Unpositioned::ConformanceWitness);
    let call = Expression {
        call_context: Some(terminal_psi::CallAcknowledgement::generated()),
        kind: ExpressionKind::Call {
            callee: callee.into(),
            arguments: required
                .parameters
                .iter()
                .enumerate()
                .map(|(slot, value_type)| {
                    let place = Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(slot),
                        result: Some(*value_type),
                        source,
                    };
                    // Preserve each formal's passing mode: reborrow borrowed
                    // formals instead of reading a scalar or moving their value.
                    match required.borrowed(slot) {
                        Some(borrowed) => Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: borrowed.access,
                                place: Box::new(place),
                                home: borrowed.home.clone(),
                                window: None,
                            },
                            result: Some(*value_type),
                            source,
                        },
                        None => place,
                    }
                })
                .collect(),
            designated: None,
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: Vec::new(),
            forwarded_binders: Vec::new(),
            proof_arguments: Vec::new(),
        },
        result: required.result,
        source,
    };
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    // Reading a generic provider's public signature can admit its callback
    // headers before the witness itself. Keep each body at its own machine ID.
    while let Some(id) = program.signatures.identity_at(bodies.len()) {
        if id == entry {
            break;
        }
        bodies.push(program.body(id)?);
    }
    let witness = bodies.push(callable_refinement_body(&required, call));
    debug_assert_eq!(witness, entry);
    Ok(bodies)
}

/// Checks a polymorphic callback passed to a closed specialization in its own
/// rigid check form so stage 06 verifies parametric contract refinement without
/// leaking type-parameter storage into the closed module.
pub(crate) fn prepare_callback_witness<'source>(
    typed: &'source TypedTrees,
    witness: CallbackWitness,
    purpose: source_provenance::DependencyScope,
    captures: SharedReading,
    publication: terminal_codec::TerminalPublication,
) -> Checked<PreparedProgram<'source>> {
    let first = MachineId::new(1).expect("1 is nonzero");
    let mut program = read::Program::with_captures(typed, true, purpose, captures);
    program.publication = publication;
    program.polymorphic_callback_witness(witness)?;
    let bodies = read_bodies(&mut program, first)?;
    finish_reading(program, None, bodies, None, None, None, false)
}

/// Builds the body that proves a callable refines its requirement by making
/// `call` under the requirement's inputs and returning normally afterward.
/// Callee guarantees become available only after the call completes.
pub(crate) fn callable_refinement_body(required: &body::Signature, call: Expression) -> Body {
    let source = call.source;
    Body {
        assembly_target_requirement: Default::default(),
        slots: required.parameters.clone(),
        statements: vec![match required.result {
            Some(_) => Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Value(call),
                source,
            },
            None => Statement::Evaluate {
                expression: call,
                discards_result: false,
            },
        }],
    }
}

/// Finishes a logical refinement check without reading dependency bodies or
/// publishing inferred operational guarantees.
#[cfg(any(test, feature = "test-support"))]
fn finish_logical_witness<'source>(
    mut program: read::Program<'source>,
    entry: MachineId,
    mut bodies: IdTable<MachineId, Body>,
) -> Checked<PreparedProgram<'source>> {
    while bodies.len() < program.signatures.len() {
        let id = MachineId::new(bodies.len() as u64 + 1)
            .ok_or_else(|| foreign(entry, "identity overflow"))?;
        let signature =
            terminal_check_tables::row(&program.signatures, id, entry, Construct::Machine)?;
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: signature.parameters.clone(),
            statements: Vec::new(),
        });
        if !program.requirements.contains(&id) {
            program.requirements.push(id);
        }
    }
    program.prepare_domain_predicates(entry)?;
    let source_selection_questions = capture_source_questions(&mut program, entry)?;
    let services = program.service_map(entry)?;
    let mut components = program.prepare_call_components(&bodies, None)?;
    components.frame_types = program.prepare_folded_frame_types(&components)?;
    let mut witness = lower_program(
        Some(entry),
        &bodies,
        &components,
        body::Signatures {
            theorems: &program.theorem_parameters,
            machines: &program.signatures,
            boundaries: &program.boundaries,
            declarations: &program.declarations,
            declaration_aliases: None,
            binder_crash_relaxations: None,
        },
        &program.records,
        &program.requirements,
        &program.callables,
        &program.boundaries,
        &services,
        &program.external_providers,
        &program.static_contracts,
        program.publication,
        Some(program.typed),
        Some(&program),
    )?;
    // Abstract ceilings still name real applied services. Retain their exact
    // declarations without deriving executable reach from the synthetic body.
    witness.program.reach.names = services.publish(entry, &mut witness.program.module)?;
    witness.source.records = program.source_record_correspondence(entry)?;
    program.publish_machine_rows(&mut witness.program);
    witness.program.machines = program.symbols;
    witness.program.applications = program.applications;
    witness.program.selections = program.selections;
    witness.source.selection_questions = Some(
        crate::publication::selection_questions::bind_invocation_declarations(
            source_selection_questions,
            program.typed,
            &mut witness.program,
            &witness.source.records,
        )
        .map_err(|reason| foreign(entry, reason))?,
    );
    Ok(witness)
}

/// Records a closed conformance entry for an isolated boundary-requirement
/// check or generic check-form machine so domain-issuance checks recognize
/// `BoundaryRequirement` routes without adding fake rows to
/// `module.interfaces.provider_candidates`.
pub(super) fn record_witness_boundary_conformance(
    typed: &TypedTrees,
    program: &mut crate::Elaboration,
    machine_id: MachineId,
    requirement: SymbolHandle,
    callable_text: &str,
) {
    let Some(machine_callable) = program
        .module
        .machine(machine_id)
        .and_then(|m| m.declaration.as_ref())
        .map(|d| d.callable)
    else {
        return;
    };
    let Ok(sources) = typed.symbols.toolchain_source_identities() else {
        return;
    };
    let mut identities = std::mem::take(&mut program.module.identities).into_builder();
    let req_id = identities.intern(callable_text);
    let requirement_declaration =
        crate::declare::nominal(typed, sources, requirement, &mut identities);
    program.module.identities = identities.build();
    let Ok(requirement_declaration) = requirement_declaration else {
        return;
    };
    program
        .witness_boundary_conformances
        .push(terminal_psi::ClosedConformanceApplication {
            owner: machine_id,
            declaration_identity: req_id,
            telescope: Vec::new(),
            trait_identity: req_id,
            trait_lifetime_arguments: Vec::new(),
            trait_arguments: Vec::new(),
            realization_callables: vec![terminal_psi::ClosedConformanceRealizationCallable {
                source_callable_identity: machine_callable,
                callable: terminal_psi::TargetMachineCallable::Machine(machine_id),
                result: terminal_psi::ClosedConformanceCallableResult::Unit,
            }],
            schemas: Vec::new(),
            static_applications: Vec::new(),
            rows: vec![terminal_psi::ClosedConformanceRow {
                requirement_declaration: terminal_psi::NominalDeclarationIdentity::new(
                    requirement_declaration,
                ),
                declaring_trait_identity: req_id,
                public_requirement_identity: req_id,
                family_tuple: Vec::new(),
                requirement_identity: req_id,
                realization_identity: machine_callable,
                realization_callable_identity: Some(machine_callable),
            }],
            report_fingerprint: 0,
            commitment: terminal_psi::ClosedConformanceApplicationCommitment::default(),
        });
}
