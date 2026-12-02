//! Conformance, callable-contract, and polymorphic-callback witness forms.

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
use crate::shared::SharedReading;
#[cfg(any(test, feature = "test-support"))]
use crate::shared::shared_reading;
use crate::source_state::TypedTrees;
use crate::{CallbackWitness, SourceOrigin, Unpositioned, Unserved, read, refuse};
use arena::IdTable;
use semantic_vocabulary::{MachineId, PackageKeyIdentity};
use symbols::SymbolHandle;
use terminal_check_tables::{Checked, Construct};

pub(crate) struct WitnessInputs<'scope> {
    pub(crate) captures: SharedReading,
    pub(crate) purpose: source_provenance::DependencyScope,
    pub(crate) outcome_subjects: Option<&'scope [Option<PackageKeyIdentity>]>,
    pub(crate) callee_summaries: Option<&'scope CalleeSummaries>,
    pub(crate) parallel_machines: bool,
}

/// Elaborates the conformance witness of `implementation` for `requirement`:
/// the witness entry has the requirement's formals, result and contract, and its
/// body is one call of the implementation with those formals, returning its
/// result. Checking it is checking that the implementation refines the
/// requirement (machines.md, "Machines and contract refinement"): its call
/// requirements are the implementation's `requires` under the requirement's,
/// and its guarantees the requirement's `ensures` under the implementation's.
/// It is a statement to prove, not a program: nothing calls or runs it.
///
/// `arguments` are the literals of the requirement's value parameters, in
/// declaration order (`Selected::value_arguments`): the requirement's
/// contract is read at them, and `implementation` is then the machine stage
/// 04 generated for the member at the same arguments. Empty for a
/// requirement with no value parameter.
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
            parallel_machines: worker_budget::current_workers() > 1,
        },
    )
    .and_then(PreparedProgram::into_check_form)
}

/// The empty reading a conformance witness of `implementation` starts from.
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
    program.local_summary_scope = inputs
        .outcome_subjects
        .map(|subjects| read::LocalSummaryScope::Witness(subjects.to_vec()));
    program
}

/// Whether a call selecting `implementation` under the header `selected`
/// proves the same statement as its conformance row read without a header,
/// so the row's witness also decides the selection.
///
/// `selected` changes a witness in two ways (`read::Program::witnessed`):
/// it can refuse, when it names another declaration or disagrees with the
/// row's own header, and it supplies the contract when the implementation
/// owns no row of a trait with parameters. This reads only that header.
/// Both refusals are judged here, and a contract the header supplied is
/// never treated as the row's.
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
    let callee = program.implementation(implementation, declaring_trait, requirement)?;
    let req_template = typed
        .closed_requirement_application(requirement)
        .map_or(requirement, |closed| closed.template);
    let boundary_requirement_callable = typed
        .trait_machine_signature(req_template)
        .filter(|(owner, _)| owner.is_boundary)
        .map(|(owner, declared)| {
            program.witness_boundary_requirement = Some((callee, req_template));
            typed.trait_requirement_callable_identity_text(owner, declared)
        });
    let bodies = witness_call(&mut program, entry, callee)?;
    let scope = match summaries {
        Some(summaries) => BodyScope::UpTo {
            last_body: callee,
            summaries,
        },
        None => BodyScope::All,
    };
    let mut prepared = finish_reading_into(
        program,
        Some(entry),
        bodies,
        None,
        None,
        None,
        &mut Vec::new(),
        parallel_machines,
        scope,
    )?;
    if let Some(callable_text) = boundary_requirement_callable.filter(|text| !text.is_empty()) {
        let mut identities = std::mem::take(&mut prepared.program.module.identities).into_builder();
        let req_id = identities.intern(&callable_text);
        prepared.program.module.identities = identities.build();
        let machine_callable = prepared
            .program
            .module
            .machine(callee)
            .and_then(|m| m.declaration.as_ref())
            .map_or(terminal_psi::TerminalIdentityIndex::ABSENT, |d| d.callable);
        prepared.program.witness_boundary_candidates.push(
            terminal_psi::ProviderCandidateConformance {
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).expect("nonzero"),
                requirement_identity: req_id,
                source_requirement_identity: req_id,
                declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: req_id,
                provider_declaration: terminal_psi::NominalDeclarationIdentity::new(req_id),
                candidate_identity: machine_callable,
                source_candidate_identity: machine_callable,
                source_candidate_package_identity: None,
                candidate: callee,
                signature: terminal_psi::ProviderSignature::empty(),
                refinement: terminal_psi::ProviderRefinement::empty(),
            },
        );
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

/// Prepare the logical refinement witness without reading the supplied body.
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

/// Form the same positional call obligation for a body conformance or a
/// purely logical callable contract. Each entrance retains its actual body
/// ownership and publication rules when it finishes this checking form.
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
        return Err(refuse(
            entry,
            Construct::Machine,
            Unserved::Typing("implementation signature differs from the requirement's"),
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
                    // The witness forwards each formal's original passing
                    // mode. A borrowed formal denotes incoming storage;
                    // forwarding its value alone would read a scalar or move
                    // its carrier instead of reborrowing that storage.
                    match required.borrowed(slot) {
                        Some(borrowed) => Expression {
                            call_context: None,
                            kind: ExpressionKind::Borrow {
                                access: borrowed.access,
                                place: Box::new(place),
                                home: borrowed.home.clone(),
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

/// Check a polymorphic callback supplied to a closed specialization in its own
/// rigid witness form so full parametric contract refinement is verified by
/// Stage 06 without introducing type-parameter storage into the closed closure.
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

/// A callable refines its requirement by making this call under the
/// requirement's inputs and proving its normal completion afterward. Both
/// ordinary and projected witnesses use the canonical call/return operations;
/// the callee's guarantees become available only after that call completes.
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

/// A logical witness has abstract dependencies and no executable closure. Read
/// no dependency body and publish no inferred operational promise for it.
#[cfg(any(test, feature = "test-support"))]
fn finish_logical_witness<'source>(
    mut program: read::Program<'source>,
    entry: MachineId,
    mut bodies: IdTable<MachineId, Body>,
) -> Checked<PreparedProgram<'source>> {
    while bodies.len() < program.signatures.len() {
        let id = MachineId::new(bodies.len() as u64 + 1).ok_or_else(|| {
            refuse(
                entry,
                Construct::Machine,
                Unserved::Machine("identity overflow"),
            )
        })?;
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
        .map_err(|reason| refuse(entry, Construct::Machine, Unserved::Declaration(reason)))?,
    );
    Ok(witness)
}
