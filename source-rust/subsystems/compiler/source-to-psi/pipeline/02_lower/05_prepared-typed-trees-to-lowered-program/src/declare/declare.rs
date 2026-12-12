/*
Each machine of a compilation's module is given the declaration identity
Terminal Psi requires of a source-produced body, so the module can be the
program a product is built from: the program-entry receipt finds the entry by
it, and native admission compares it with the entry the Build bound.

`wiki/spec/terminal-psi/product.md`: "Source-produced machine bodies retain a
portable checked declaration identity: exact-owner callable and initial
state, contract commitment, and optional specialization template/commitment."
`source-rust/subsystems/compiler/psi/artifact/wire/encoding.md` gives the row: the exact-owner machine,
initial state and semantic declaration, the parameter types, the callable and
the result type as identity-table entries, the 32-byte contract commitment,
and the published suspension and blocking Booleans.

Every identity is the one the typed trees fix for the declaration's symbol,
copied into the module's identity table in the text form that table holds,
exactly as a record type's is (`RecordType::identity`). These identities are
never formed from a name.

The contract commitment is a digest of the contract the lowered form
publishes for the machine: its callable identity, each formal's complete declared
type and binding mode, its complete result type (including lifetime relations),
the `requires` and `ensures` propositions and crash routes of its
`MachineContract`, and what its header says about
termination. Consumers compare this commitment only under its domain and
encoding; a digest from another contract representation is not interchangeable.

A machine this cannot state is left without a declaration and listed in
`Elaboration::undeclared` with the reason. That changes no verdict: the
module is judged as before, and `AcceptedClosure::publish` refuses a module
that lists one, because use it would publish a source-produced body with no
declaration identity.
*/

pub(crate) mod boundaries;
pub(crate) mod external_providers;
mod installed_interrupts;
pub mod provider_selections;
pub(crate) mod references;
mod requirement_applications;
mod selected;
use requirement_applications::RequirementApplicationSource;

use diagnostics::Diagnostic;
use std::hash::{Hash, Hasher};

use crate::source_state::{MachineInstantiation, TypedTrees};
use ::wire::digest_encoder::DomainDigestEncoder;
use arena::IdTable;
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_psi::{
    CheckedMachineCapture, CheckedMachineDeclaration, ClosedReachApplication, ClosedReachCapture,
    ClosedReachParameter, NominalDeclarationIdentity, TerminalIdentityTableBuilder,
    TerminalMachine,
};

use crate::{Elaboration, Signature};

mod content_contracts;

/// Callable headers retain exact source identities after source is released.
/// Prepare the source and service identities once, then stamp real bodies and
/// requirement descriptions without giving a requirement an executable body.
pub(crate) fn declare(
    typed: &TypedTrees,
    program: &crate::read::Program<'_>,
    binder_reach: &arena::IdTable<MachineId, BinderReach>,
    checking_envelopes: &IdTable<
        MachineId,
        Option<terminal_check_tables::contracts::StaticCallableEnvelope>,
    >,
    forwarded_calls: &IdTable<MachineId, Vec<terminal_psi::ClosedForwardedCall>>,
    installed_interrupt_sites: &[(MachineId, semantic_vocabulary::OperationId, usize)],
    elaboration: &mut Elaboration,
    parallel: bool,
    caller_entries: &mut Vec<terminal_psi::TerminalPreparedActivationEntry>,
) -> Result<Vec<(MachineId, PreparedApplication)>, DeclarationError> {
    let machines = &program.symbols;
    let signatures = &program.signatures;
    let sources = program.exact_toolchain_sources();
    // A service is committed to by its portable identity, never by its
    // module-local number.
    let mut services: Vec<(semantic_vocabulary::ServiceId, String)> = elaboration
        .module
        .interfaces
        .services
        .iter()
        .map(|service| {
            (
                service.id,
                elaboration
                    .module
                    .identities
                    .text(service.identity)
                    .unwrap_or_default()
                    .to_owned(),
            )
        })
        .collect();
    if services.len() > 1 {
        services.sort_unstable_by_key(|(id, _)| *id);
    }
    let service_identity = |service: semantic_vocabulary::ServiceId| {
        services
            .binary_search_by_key(&service, |(id, _)| *id)
            .ok()
            .map(|pos| services[pos].1.as_str())
    };
    let identities_of = |row: &[semantic_vocabulary::ServiceId]| {
        if row.is_empty() {
            return Ok(Vec::new());
        }
        let mut out = Vec::with_capacity(row.len());
        for &service in row {
            let identity = service_identity(service)
                .filter(|identity| !identity.is_empty())
                .ok_or("a published service has no identity")?;
            out.push(identity);
        }
        Ok(out)
    };
    let sorted_requirements: Vec<MachineId> = if elaboration.requirements.is_empty() {
        Vec::new()
    } else {
        let mut reqs = elaboration.requirements.clone();
        if reqs.len() > 1 {
            reqs.sort_unstable();
        }
        reqs
    };
    let is_requirement = |id: MachineId| {
        !sorted_requirements.is_empty() && sorted_requirements.binary_search(&id).is_ok()
    };
    if program.is_generic_check_form()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.static_reach_applications.is_empty()
    {
        if sorted_requirements
            .iter()
            .any(|id| elaboration.requirement_ceilings.get(*id).is_none())
        {
            return Err("static reach lost an abstract requirement's exact bounds".into());
        }
        elaboration.static_reach_summaries = terminal_semantics::static_reach::derive(
            &elaboration.module,
            &elaboration.static_reach_parameters,
            &elaboration.static_reach_applications,
            |id| {
                is_requirement(id)
                    .then(|| {
                        elaboration
                            .requirement_ceilings
                            .get(id)
                            .map(|row| match &row.reaches {
                                crate::Ceiling::Inferred => None,
                                crate::Ceiling::Authored(reach) => Some(reach.as_slice()),
                            })
                    })
                    .flatten()
            },
            |header| {
                let (_, selection) = selected::source_selection(program, header.id).ok()?;
                Some(selection.body)
            },
        )?;
    }
    let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
    // Anonymous invocation source has exact local declaration identities, not
    // portable toolchain ownership. Keep those declarations available to the
    // lowered authority judgment without exporting a fabricated source hash.
    let sources = match sources {
        Err(_) if identities.is_invocation_scoped() => Ok(&[][..]),
        sources => sources,
    };
    let mut prepared = Vec::new();
    let static_reach_summaries = &elaboration.static_reach_summaries;
    let static_reach_parameters = &elaboration.static_reach_parameters;
    let declare_machine = |machine: &TerminalMachine,
                           source_signature: Option<&Signature>,
                           structural_identities: Option<&TerminalIdentityTableBuilder>,
                           identities: &mut TerminalIdentityTableBuilder|
     -> Result<PreparedDeclaration, &'static str> {
        match (
            &sources,
            machines.get(machine.id),
            signatures.get(machine.id),
        ) {
            (Ok(sources), Some(symbol), Some(signature)) => {
                let envelope = elaboration
                    .module
                    .execution
                    .callables
                    .machine_envelope(machine.id);
                let generic = if envelope.is_none()
                    && program.is_generic_check_form()
                    && typed
                        .machine_by_symbol(*symbol)
                        .is_some_and(|source| crate::is_generic_template(typed, source))
                {
                    Some(
                        static_reach_summaries
                            .binary_search_by_key(&machine.id, |row| row.machine)
                            .ok()
                            .map(|position| &static_reach_summaries[position])
                            .ok_or("generic template has no retained reach dependency")?,
                    )
                } else {
                    None
                };
                let reach = identities_of(
                    generic.map_or(machine.published_service_ceiling.as_slice(), |summary| {
                        summary.term.concrete.as_slice()
                    }),
                )?;
                let entries = identities_of(&machine.published_synchronous_entries)?;
                let operational = match (envelope, generic) {
                    (Some(envelope), _) => [envelope.suspends, envelope.blocks],
                    (None, Some(_)) => [
                        signature
                            .operational
                            .suspension
                            .ok_or("generic template has no suspension bound")?,
                        signature
                            .operational
                            .blocking
                            .ok_or("generic template has no blocking bound")?,
                    ],
                    (None, None) if source_signature.is_some() => [
                        signature
                            .operational
                            .suspension
                            .ok_or("missing root suspension bound")?,
                        signature
                            .operational
                            .blocking
                            .ok_or("missing root blocking bound")?,
                    ],
                    (None, None) => {
                        return Err("the machine has no completed operational envelope");
                    }
                };
                let (mut declaration, mut application) = declaration(
                    typed,
                    sources,
                    *symbol,
                    source_signature.unwrap_or(signature),
                    machine,
                    Published {
                        reach: &reach,
                        entries: &entries,
                        operational,
                    },
                    binder_reach
                        .get(machine.id)
                        .ok_or("a machine has no prepared binder reach row")?,
                    &elaboration.module.types.structural_types,
                    structural_identities,
                    identities,
                )?;
                let Some(summary) = generic else {
                    if let Some(application) = &mut application {
                        application.authored_terminates =
                            crate::read::services::enclosing_authored_terminates(typed, *symbol);
                        if let Some(calls) = forwarded_calls.get(machine.id)
                            && !calls.is_empty()
                        {
                            application.forwarded_calls = calls.clone();
                            if application.forwarded_calls.len() > 1 {
                                application
                                    .forwarded_calls
                                    .sort_unstable_by_key(|call| call.site);
                            }
                        }
                    }
                    return Ok(PreparedDeclaration::Runtime(declaration, application));
                };
                let term = &summary.term;
                if application.is_some() {
                    return Err("an open generic application needs its retained template capture");
                }
                let binder_position = |requirement: MachineId| -> Result<u32, &'static str> {
                    let mut origins = static_reach_parameters
                        .iter()
                        .filter(|row| row.owner == machine.id && row.requirement == requirement);
                    let origin = origins
                        .next()
                        .ok_or("generic reach escapes its originating static binder")?;
                    if origins.next().is_some() {
                        return Err("generic reach has multiple originating static binders");
                    }
                    Ok(origin.parameter)
                };
                let mut projections = Vec::with_capacity(term.parameters.len());
                for requirement in &term.parameters {
                    let parameter = binder_position(*requirement)?;
                    if program.machine_context(*requirement).is_none() {
                        return Err(
                            "generic reach member needs its retained static value substitutions",
                        );
                    }
                    let member = *machines
                        .get(*requirement)
                        .ok_or("generic reach member lost its source declaration")?;
                    projections.push(
                        terminal_check_tables::contracts::GenericCallbackDependency {
                            parameter,
                            requirement: *requirement,
                            member: semantic_identity(typed, member, identities)?,
                        },
                    );
                }
                let suspension = summary.suspension.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let blocking = summary.blocking.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let crashes = [
                    summary.crashes[0].substitute(|requirement| {
                        Ok(terminal_psi::ContractDependency::parameter(
                            binder_position(requirement)?,
                            true,
                        ))
                    })?,
                    summary.crashes[1].substitute(|requirement| {
                        Ok(terminal_psi::ContractDependency::parameter(
                            binder_position(requirement)?,
                            true,
                        ))
                    })?,
                ];
                let termination = summary.termination.substitute(|requirement| {
                    Ok(terminal_psi::ContractDependency::parameter(
                        binder_position(requirement)?,
                        true,
                    ))
                })?;
                let checking = checking_envelopes
                    .get(machine.id)
                    .and_then(Option::as_ref)
                    .ok_or("generic template lost its known invocation and operational limits")?;
                let base_contract = declaration.contract;
                declaration.contract = terminal_semantics::static_reach::template_commitment(
                    base_contract,
                    &term.concrete,
                    projections
                        .iter()
                        .map(|projection| {
                            Ok((
                                projection.parameter,
                                identities
                                    .text(projection.member)
                                    .ok_or("generic reach member has no portable identity")?,
                            ))
                        })
                        .collect::<Result<Vec<_>, &'static str>>()?,
                    &checking.invocations,
                    &suspension,
                    &blocking,
                    &crashes,
                    &termination,
                    &None,
                    |id| {
                        services
                            .binary_search_by_key(&id, |(service, _)| *service)
                            .ok()
                            .map(|pos| services[pos].1.as_str())
                    },
                )?;
                Ok(PreparedDeclaration::Generic(
                    terminal_check_tables::contracts::GenericCallableDeclaration {
                        machine: machine.id,
                        envelope: checking.clone(),
                        declaration,
                        base_contract,
                        reach: term.clone(),
                        suspension,
                        blocking,
                        crashes,
                        termination,
                        write_frame: None,
                        projections,
                    },
                ))
            }
            (Err(_), _, _) => Err("a toolchain source has no exact identity"),
            _ => Err("the machine has no typed-tree declaration"),
        }
    };
    // The requirement stays bodyless. Keep its declaration commitment in
    // the verification unit until the checker has a verdict on the root.
    elaboration.root_witness_callees = program
        .root_witness_callees
        .iter()
        .map(|(requirement, body, signature, write_frame)| {
            let (requirement, body) = (*requirement, *body);
            let declaration = elaboration
                .module
                .machine(requirement)
                .and_then(|machine| {
                    declare_machine(machine, Some(signature), None, &mut identities).ok()
                })
                .and_then(|prepared| match prepared {
                    PreparedDeclaration::Runtime(mut declaration, None) => {
                        declaration.contract = terminal_psi::commit_published_write_frame(
                            declaration.contract,
                            write_frame.as_deref(),
                        );
                        Some(declaration)
                    }
                    _ => None,
                });
            terminal_check_tables::program::RootWitnessCallee {
                requirement,
                body,
                declaration,
            }
        })
        .collect();
    let mut outcomes_list: Vec<(MachineId, Result<PreparedDeclaration, &'static str>)> =
        Vec::with_capacity(elaboration.module.machines.len());
    if parallel && !identities.is_invocation_scoped() && elaboration.module.machines.len() >= 2 {
        use worker_budget::prelude::*;
        let per_machine: Vec<_> = elaboration
            .module
            .machines
            .par_iter()
            .with_max_len(1)
            .map(|machine| {
                if is_requirement(machine.id) {
                    return None;
                }
                let mut local_identities = TerminalIdentityTableBuilder::default();
                let stated =
                    declare_machine(machine, None, Some(&identities), &mut local_identities);
                Some((machine.id, stated, local_identities))
            })
            .collect();
        let mut remap = Vec::new();
        for entry in per_machine.into_iter().flatten() {
            let (id, mut stated, local_identities) = entry;
            build_identity_remap_into(&local_identities, &mut identities, &mut remap);
            match &mut stated {
                Ok(PreparedDeclaration::Runtime(declaration, application)) => {
                    remap_machine_declaration(&remap, declaration);
                    if let Some(application) = application {
                        for parameter in &mut application.telescope {
                            if let PreparedParameter::Machine { selected, .. } = parameter {
                                *selected = remap_index(&remap, *selected);
                            }
                        }
                    }
                }
                Ok(PreparedDeclaration::Generic(generic)) => {
                    remap_machine_declaration(&remap, &mut generic.declaration);
                    for projection in &mut generic.projections {
                        projection.member = remap_index(&remap, projection.member);
                    }
                }
                Err(_) => {}
            }
            outcomes_list.push((id, stated));
        }
    } else {
        for machine in &elaboration.module.machines {
            if is_requirement(machine.id) {
                continue;
            }
            let stated = declare_machine(machine, None, None, &mut identities);
            outcomes_list.push((machine.id, stated));
        }
    }
    let mut outcome_cursor = 0;
    for machine in &mut elaboration.module.machines {
        // A requirement stands for a contract, not a source-produced body.
        if is_requirement(machine.id) {
            continue;
        }
        let (owner, stated) = &mut outcomes_list[outcome_cursor];
        debug_assert_eq!(*owner, machine.id);
        outcome_cursor += 1;
        let stated = std::mem::replace(stated, Err("declaration already consumed"));
        match stated {
            Ok(PreparedDeclaration::Runtime(declaration, application)) => {
                machine.declaration = Some(declaration);
                if let Some(application) = application {
                    prepared.push((machine.id, application));
                }
            }
            Ok(PreparedDeclaration::Generic(declaration)) => {
                elaboration.generic_callable_declarations.push(declaration);
            }
            Err(reason) => elaboration.undeclared.push((machine.id, reason)),
        }
    }
    let result = (|| -> Result<_, DeclarationError> {
        requirement_applications::complete_callbacks(
            program,
            &mut elaboration.module,
            &mut identities,
            caller_entries,
        )
        .map_err(DeclarationError::Header)?;
        installed_interrupts::publish(
            program,
            installed_interrupt_sites,
            &mut elaboration.module,
            &mut identities,
        )?;
        for definition in program.predicate_definitions.iter().flatten() {
            let declaration = semantic_identity(typed, definition.symbol, &mut identities)?;
            elaboration
                .module
                .scalars
                .scalar_predicate_definitions
                .push(terminal_psi::ScalarPredicateDefinition {
                    declaration,
                    parameters: definition.parameters.clone(),
                    type_parameters: definition.type_parameters.clone(),
                    body: definition.body.clone(),
                });
            elaboration.predicate_sources.push(crate::PredicateSource {
                declaration,
                name: typed.symbols.display_path(definition.symbol, "::"),
                machine: definition.diagnostic,
                source_span: typed
                    .symbols
                    .symbol_provenance_source_span(definition.symbol)
                    .filter(|span| *span != source_text::SourceSpan::default()),
            });
        }
        if elaboration
            .module
            .scalars
            .scalar_predicate_definitions
            .len()
            > 1
        {
            elaboration
                .module
                .scalars
                .scalar_predicate_definitions
                .sort_unstable_by_key(|definition| definition.declaration);
            if elaboration
                .module
                .scalars
                .scalar_predicate_definitions
                .windows(2)
                .any(|pair| pair[0].declaration == pair[1].declaration)
            {
                return Err("mathematical definitions share one declaration identity".into());
            }
        }
        if elaboration.predicate_sources.len() > 1 {
            elaboration
                .predicate_sources
                .sort_unstable_by_key(|source| source.declaration);
        }
        if elaboration
            .module
            .execution
            .declaration_contracts
            .is_empty()
            && program
                .applied_operations
                .iter()
                .all(|operation| operation.realization == operation.requirement)
            && !selected::has_direct_machine_conformers(typed, program, &elaboration.module)
        {
            return Ok(());
        }
        let sources =
            sources.map_err(|_| "a public requirement toolchain source has no exact identity")?;
        for contract in &mut elaboration.module.execution.declaration_contracts {
            let original = *program
                .declaration_representatives
                .get(contract.id)
                .ok_or("public contract lost its source representative")?;
            let row = program
                .declarations
                .get(original)
                .ok_or("public contract lost its source declaration coordinate")?;
            let requirement = row.source;
            let signature = &row.signature;
            let reach = identities_of(&contract.published_service_ceiling)?;
            let entries = identities_of(&contract.published_synchronous_entries)?;
            let (_, declaration, _) = trait_requirement(
                typed,
                sources,
                requirement,
                signature,
                Published {
                    reach: &reach,
                    entries: &entries,
                    operational: signature.operational.published([false; 2]),
                },
                &elaboration.module.types.structural_types,
                &mut identities,
            )?;
            contract.declaration = Some(declaration);
        }
        let links = selected::publish(
            typed,
            program,
            sources,
            &elaboration.undeclared,
            &mut elaboration.module,
            &mut identities,
        )?;
        for (required, application, mut dispatch, result_lifetimes) in links {
            let application = elaboration
                .module
                .proofs
                .closed_conformance_applications
                .get(application)
                .ok_or("selected public contract lost its emitted application")?;
            dispatch.conformance_application_report_fingerprint = application.report_fingerprint;
            dispatch.conformance_application_commitment = application.commitment;
            let contract = elaboration
                .module
                .execution
                .declaration_contracts
                .iter_mut()
                .find(|contract| contract.id == required)
                .ok_or("selected application lost its exact public contract")?;
            if contract
                .selected_application
                .as_ref()
                .is_some_and(|known| known != &dispatch)
            {
                return Err(
                    "one public contract is associated with different closed selections".into(),
                );
            }
            if contract.selected_application.is_some()
                && contract.result_lifetimes != result_lifetimes
            {
                return Err(
                    "one public contract is published with different lifetime accounts".into(),
                );
            }
            contract.selected_application = Some(dispatch);
            contract.result_lifetimes = result_lifetimes;
        }
        if elaboration
            .module
            .proofs
            .closed_conformance_applications
            .len()
            > 1
        {
            elaboration
                .module
                .proofs
                .closed_conformance_applications
                .sort_unstable_by(|left, right| {
                    (
                        left.owner,
                        identities.text(left.declaration_identity),
                        left.report_fingerprint,
                    )
                        .cmp(&(
                            right.owner,
                            identities.text(right.declaration_identity),
                            right.report_fingerprint,
                        ))
                });
            elaboration
                .module
                .proofs
                .closed_conformance_applications
                .dedup();
        }
        Ok(())
    })();
    elaboration.module.identities = identities.build();
    result.map(|()| prepared)
}

const COMMITMENT_DOMAIN: &[u8] = b"omega.lowered-machine-public-contract.v2\0";

/// Feeds the contract's structured fields into its domain-separated digest.
struct Commitment(DomainDigestEncoder);

impl Hasher for Commitment {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.raw(bytes);
    }
}

pub(crate) type BinderReach = Vec<(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)>;

/// Bindings for the generated body or its enclosing map. Retain them until
/// the exact source template forms supply the application contract.
pub(crate) struct PreparedApplication {
    template: SymbolHandle,
    enclosing_capture: bool,
    authored_terminates: bool,
    forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
    parameter_kinds: Vec<u8>,
    telescope: Vec<PreparedParameter>,
}

/// A callback whose published contract exceeds its binder breaks a source
/// rule. Preserve that judgment through specialization and boundary publication.
#[derive(Debug)]
pub(crate) enum HeaderError {
    Unavailable(&'static str),
    CallbackReach {
        service: semantic_vocabulary::ServiceId,
        limit: Vec<semantic_vocabulary::ServiceId>,
    },
    CallbackBound(&'static str),
}

impl From<&'static str> for HeaderError {
    fn from(reason: &'static str) -> Self {
        Self::Unavailable(reason)
    }
}

impl HeaderError {
    fn into_refusal(
        self,
        machine: MachineId,
        form: &Elaboration,
    ) -> terminal_check_tables::Refusal {
        use terminal_check_tables::{Construct, Refusal, RefusalReason, RefusalSite};
        let detail = match self {
            Self::Unavailable(reason) => {
                return Refusal::at(
                    RefusalReason::ForeignIdentity,
                    RefusalSite::Machine(machine, Construct::Machine),
                    reason,
                );
            }
            Self::CallbackReach { service, limit } => {
                let name = |id| {
                    form.service_display_name(id)
                        .unwrap_or("an unnamed service")
                };
                let limit = if limit.is_empty() {
                    "none".to_owned()
                } else {
                    limit.into_iter().map(name).collect::<Vec<_>>().join(" + ")
                };
                format!(
                    "a selected static callback exceeds its authored reach bound: it reaches `{}` but the requirement permits `{limit}`",
                    name(service)
                )
            }
            Self::CallbackBound(detail) => detail.to_owned(),
        };
        Refusal::at(
            RefusalReason::Violation,
            RefusalSite::Machine(machine, Construct::Machine),
            detail,
        )
    }
}

pub(crate) enum DeclarationError {
    Header(HeaderError),
    StaticReach(terminal_semantics::static_reach::DerivationError),
}

impl From<&'static str> for DeclarationError {
    fn from(reason: &'static str) -> Self {
        Self::Header(reason.into())
    }
}

impl From<terminal_semantics::static_reach::DerivationError> for DeclarationError {
    fn from(error: terminal_semantics::static_reach::DerivationError) -> Self {
        Self::StaticReach(error)
    }
}

impl DeclarationError {
    pub(crate) fn into_refusal(
        self,
        diagnostic: MachineId,
        program: &crate::read::Program<'_>,
        form: &Elaboration,
    ) -> terminal_check_tables::Refusal {
        let error = match self {
            Self::Header(error) => return error.into_refusal(diagnostic, form),
            Self::StaticReach(error) => error,
        };
        let machine = error.call.as_ref().map_or(diagnostic, |call| call.caller);
        let mut refusal = terminal_check_tables::Refusal::at(
            terminal_check_tables::RefusalReason::ForeignIdentity,
            terminal_check_tables::RefusalSite::Machine(
                machine,
                terminal_check_tables::Construct::Machine,
            ),
            error.reason,
        );
        if let Some(call) = &error.call {
            if let Some(&caller) = program.symbols.get(call.caller) {
                refusal.detail.push_str(&format!(
                    " while deriving callback reach of `{}`",
                    program.typed.symbols.display_path(caller, "::"),
                ));
                refusal.source_span = program
                    .typed
                    .symbols
                    .symbol_provenance_source_span(caller)
                    .filter(|span| *span != source_text::SourceSpan::default());
            }
            if let Some(&callee) = program.symbols.get(call.callee) {
                refusal.detail.push_str(&format!(
                    "; called requirement `{}`",
                    program.typed.symbols.display_path(callee, "::"),
                ));
            }
            refusal.detail.push_str(&format!("; {call}"));
        }
        refusal
    }
}

enum PreparedDeclaration {
    Runtime(CheckedMachineDeclaration, Option<PreparedApplication>),
    Generic(terminal_check_tables::contracts::GenericCallableDeclaration),
}

enum PreparedParameter {
    Ready(ClosedReachParameter),
    Machine {
        selected: terminal_psi::TerminalIdentityIndex,
        template: Option<SymbolHandle>,
        bounds: CallbackBounds,
    },
}

#[derive(Debug, Clone)]
struct CallbackBounds {
    reach: Option<Vec<semantic_vocabulary::ServiceId>>,
    may_suspend: bool,
    may_block: bool,
    crashes: [bool; 2],
    terminates: bool,
}

impl CallbackBounds {
    fn admits(
        &self,
        reach: &[semantic_vocabulary::ServiceId],
        may_suspend: bool,
        may_block: bool,
        crashes: [bool; 2],
        terminates: bool,
    ) -> Result<(), HeaderError> {
        if let Some(upper) = &self.reach
            && let Some(&service) = reach
                .iter()
                .find(|service| upper.binary_search(service).is_err())
        {
            return Err(HeaderError::CallbackReach {
                service,
                limit: upper.clone(),
            });
        }
        if (may_suspend && !self.may_suspend) || (may_block && !self.may_block) {
            return Err(HeaderError::CallbackBound(
                "a selected static callback exceeds its operational bound",
            ));
        }
        if (crashes[0] && !self.crashes[0]) || (crashes[1] && !self.crashes[1]) {
            return Err(HeaderError::CallbackBound(
                "a selected static callback exceeds its crash bound",
            ));
        }
        if !terminates && self.terminates {
            return Err(HeaderError::CallbackBound(
                "a selected static callback omits `terminates`, and its binder promises termination",
            ));
        }
        Ok(())
    }
}

fn build_identity_remap_into(
    local: &TerminalIdentityTableBuilder,
    global: &mut TerminalIdentityTableBuilder,
    remap: &mut Vec<terminal_psi::TerminalIdentityIndex>,
) {
    remap.clear();
    remap.push(terminal_psi::TerminalIdentityIndex::ABSENT);
    let mut index = 1u32;
    while let Some(text) = local.text(terminal_psi::TerminalIdentityIndex(index)) {
        remap.push(global.intern(text));
        index += 1;
    }
}

fn remap_index(
    remap: &[terminal_psi::TerminalIdentityIndex],
    index: terminal_psi::TerminalIdentityIndex,
) -> terminal_psi::TerminalIdentityIndex {
    remap.get(index.0 as usize).copied().unwrap_or(index)
}

fn remap_machine_declaration(
    remap: &[terminal_psi::TerminalIdentityIndex],
    declaration: &mut CheckedMachineDeclaration,
) {
    declaration.machine =
        NominalDeclarationIdentity::new(remap_index(remap, declaration.machine.identity()));
    declaration.state =
        NominalDeclarationIdentity::new(remap_index(remap, declaration.state.identity()));
    declaration.semantic_declaration = remap_index(remap, declaration.semantic_declaration);
    for ty in &mut declaration.parameter_types {
        *ty = remap_index(remap, *ty);
    }
    declaration.callable = remap_index(remap, declaration.callable);
    declaration.result_type = remap_index(remap, declaration.result_type);
    if let Some(specialization) = &mut declaration.specialization {
        specialization.template_entry = NominalDeclarationIdentity::new(remap_index(
            remap,
            specialization.template_entry.identity(),
        ));
        specialization.template =
            NominalDeclarationIdentity::new(remap_index(remap, specialization.template.identity()));
        specialization.template_callable = remap_index(remap, specialization.template_callable);
        specialization.template_semantic_declaration =
            remap_index(remap, specialization.template_semantic_declaration);
    }
}

mod boundary_contracts;
mod boundary_sources;
mod providers;
mod specializations;

pub(crate) use boundary_contracts::{
    Published, boundary, invocation_local, nominal, semantic_identity, trait_requirement,
};
use boundary_contracts::{
    commit_structural_guarantees, declaration_contract_commitment, requirement_application,
};
pub(crate) use boundary_sources::{
    BoundaryDeclarationSource, boundary_operator_source, boundary_source,
    intrinsic_boundary_source, provider_declaration,
};
pub(crate) use providers::{access_caller_route, provider_candidates};
use providers::{application, declaration};
pub(crate) use specializations::{
    TemplateCommitments, close_specializations, template_commitment_for,
};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::{InvocationSite, OperationId, ServiceId};
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::{Construct, RefusalReason, RefusalSite};
    use terminal_semantics::static_reach::{CallContext, DerivationError};

    fn minimal_elaboration(machine: MachineId) -> Elaboration {
        let mut bodies = IdTable::default();
        bodies.push(crate::Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![crate::Statement::Arm {
                guard: crate::ArmGuard::Always,
                target: crate::Target::Unit,
                source: crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            }],
        });
        let mut signatures = IdTable::default();
        signatures.push(crate::Signature::unread());
        crate::lower_bodies(machine, &bodies, &signatures, &IdTable::default())
            .expect("trivial body lowers")
    }

    #[test]
    fn declaration_and_header_errors_classify_foreign_identity_and_violations() {
        let caller = MachineId::new(1).expect("nonzero machine id");
        let callee = MachineId::new(2).expect("nonzero machine id");
        let elaboration = minimal_elaboration(caller);

        // ForeignIdentity: internal declaration table / handoff failure via HeaderError::Unavailable.
        let unavailable = HeaderError::Unavailable("a published service has no identity")
            .into_refusal(caller, &elaboration);
        assert_eq!(unavailable.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            unavailable.site,
            RefusalSite::Machine(caller, Construct::Machine)
        );
        assert_eq!(unavailable.detail, "a published service has no identity");

        // Violation: selected callback exceeding authored reach or operational bounds.
        let service = ServiceId::new(1).expect("nonzero service id");
        let reach_violation = HeaderError::CallbackReach {
            service,
            limit: Vec::new(),
        }
        .into_refusal(caller, &elaboration);
        assert_eq!(reach_violation.reason, RefusalReason::Violation);
        assert!(
            reach_violation
                .detail
                .contains("a selected static callback exceeds its authored reach bound")
        );

        let bound_violation =
            HeaderError::CallbackBound("a selected static callback exceeds its crash bound")
                .into_refusal(caller, &elaboration);
        assert_eq!(bound_violation.reason, RefusalReason::Violation);
        assert_eq!(
            bound_violation.detail,
            "a selected static callback exceeds its crash bound"
        );

        // ForeignIdentity: bare and call-contextualized static reach derivation defects.
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("caller_fn")),
                (SymbolKind::Machine, SymbolNameRef::Static("required_cb")),
            ],
        );
        let handles: Vec<_> = children.handles().collect();
        let caller_sym = handles[0];
        let callee_sym = handles[1];
        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut program = crate::read::Program::new(&typed, false);
        program.symbols.push(caller_sym);
        program.symbols.push(callee_sym);

        let bare_reach = DeclarationError::StaticReach(DerivationError::from(
            "static reach names an absent machine",
        ))
        .into_refusal(caller, &program, &elaboration);
        assert_eq!(bare_reach.reason, RefusalReason::ForeignIdentity);
        assert_eq!(bare_reach.detail, "static reach names an absent machine");
        assert_eq!(bare_reach.source_span, None);

        let contextual_reach = DeclarationError::StaticReach(DerivationError {
            reason: "abstract callback call lost its exact originating parameter",
            call: Some(CallContext {
                caller,
                site: InvocationSite::Operation(OperationId::new(1).expect("nonzero operation id")),
                callee,
                binding: None,
                parameters: Vec::new(),
            }),
        })
        .into_refusal(callee, &program, &elaboration);
        assert_eq!(contextual_reach.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            contextual_reach.site,
            RefusalSite::Machine(caller, Construct::Machine)
        );
        assert!(contextual_reach.detail.contains("caller_fn"));
        assert!(contextual_reach.detail.contains("required_cb"));
    }
}
