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

pub(crate) enum DeclarationError {
    Reason(&'static str),
    StaticReach(terminal_semantics::static_reach::DerivationError),
}

impl From<&'static str> for DeclarationError {
    fn from(reason: &'static str) -> Self {
        Self::Reason(reason)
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
    ) -> terminal_check_tables::Refusal {
        let error = match self {
            Self::Reason(reason) => {
                return crate::refuse(
                    diagnostic,
                    terminal_check_tables::Construct::Machine,
                    crate::Unserved::Declaration(reason),
                );
            }
            Self::StaticReach(error) => error,
        };
        let machine = error.call.as_ref().map_or(diagnostic, |call| call.caller);
        let mut refusal = crate::refuse(
            machine,
            terminal_check_tables::Construct::Machine,
            crate::Unserved::Declaration(error.reason),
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
    ) -> Result<(), &'static str> {
        if self.reach.as_ref().is_some_and(|upper| {
            reach
                .iter()
                .any(|service| upper.binary_search(service).is_err())
        }) {
            return Err("a selected static callback exceeds its authored reach bound");
        }
        if (may_suspend && !self.may_suspend) || (may_block && !self.may_block) {
            return Err("a selected static callback exceeds its operational bound");
        }
        if (crashes[0] && !self.crashes[0]) || (crashes[1] && !self.crashes[1]) {
            return Err("a selected static callback exceeds its crash bound");
        }
        if !terminates && self.terminates {
            return Err(
                "a selected static callback omits `terminates`, and its binder promises termination",
            );
        }
        Ok(())
    }
}

fn build_identity_remap(
    local: &TerminalIdentityTableBuilder,
    global: &mut TerminalIdentityTableBuilder,
) -> Vec<terminal_psi::TerminalIdentityIndex> {
    let mut remap = vec![terminal_psi::TerminalIdentityIndex::ABSENT];
    let mut index = 1u32;
    while let Some(text) = local.text(terminal_psi::TerminalIdentityIndex(index)) {
        remap.push(global.intern(text));
        index += 1;
    }
    remap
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
    let services: Vec<(semantic_vocabulary::ServiceId, String)> = elaboration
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
    let identities_of = |row: &[semantic_vocabulary::ServiceId]| {
        row.iter()
            .map(|service| {
                services
                    .iter()
                    .find(|(id, _)| id == service)
                    .map(|(_, identity)| identity.as_str())
                    .filter(|identity| !identity.is_empty())
                    .ok_or("a published service has no identity")
            })
            .collect::<Result<Vec<_>, _>>()
    };
    if program.is_generic_check_form()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.static_reach_applications.is_empty()
    {
        let mut requirements = elaboration.requirements.clone();
        requirements.sort_unstable();
        if requirements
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
                requirements.binary_search(&id).ok().and_then(|_| {
                    elaboration
                        .requirement_ceilings
                        .get(id)
                        .map(|row| match &row.reaches {
                            crate::Ceiling::Inferred => None,
                            crate::Ceiling::Authored(reach) => Some(reach.as_slice()),
                        })
                })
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
    let requirements_list = &elaboration.requirements;
    let static_reach_summaries = &elaboration.static_reach_summaries;
    let static_reach_parameters = &elaboration.static_reach_parameters;
    let declare_machine = |machine: &TerminalMachine,
                           source_signature: Option<&Signature>,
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
                    identities,
                )?;
                let Some(summary) = generic else {
                    if let Some(application) = &mut application {
                        application.authored_terminates =
                            crate::read::services::enclosing_authored_terminates(typed, *symbol);
                        if let Some(calls) = forwarded_calls.get(machine.id) {
                            application.forwarded_calls = calls.clone();
                            application
                                .forwarded_calls
                                .sort_unstable_by_key(|call| call.site);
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
                    if program
                        .machine_context(*requirement)
                        .map(|row| &row.value_arguments)
                        .is_none_or(|arguments| !arguments.is_empty())
                    {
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
                            .iter()
                            .find(|(service, _)| *service == id)
                            .map(|(_, identity)| identity.as_str())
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
                .and_then(|machine| declare_machine(machine, Some(signature), &mut identities).ok())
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
        use rayon::prelude::*;
        let per_machine: Vec<_> = elaboration
            .module
            .machines
            .par_iter()
            .with_max_len(1)
            .map(|machine| {
                if requirements_list.contains(&machine.id) {
                    return None;
                }
                let mut local_identities = TerminalIdentityTableBuilder::default();
                let stated = declare_machine(machine, None, &mut local_identities);
                Some((machine.id, stated, local_identities))
            })
            .collect();
        for entry in per_machine.into_iter().flatten() {
            let (id, mut stated, local_identities) = entry;
            let remap = build_identity_remap(&local_identities, &mut identities);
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
            if requirements_list.contains(&machine.id) {
                continue;
            }
            let stated = declare_machine(machine, None, &mut identities);
            outcomes_list.push((machine.id, stated));
        }
    }
    let mut outcome_cursor = 0;
    for machine in &mut elaboration.module.machines {
        // A requirement stands for a contract, not a source-produced body.
        if elaboration.requirements.contains(&machine.id) {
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
    let result = (|| {
        requirement_applications::complete_callbacks(
            program,
            &mut elaboration.module,
            &mut identities,
            caller_entries,
        )?;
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
            return Err("mathematical definitions share one declaration identity");
        }
        elaboration
            .predicate_sources
            .sort_unstable_by_key(|source| source.declaration);
        if elaboration
            .module
            .execution
            .declaration_contracts
            .is_empty()
            && program.applied_operations.is_empty()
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
                &mut identities,
            )?;
            contract.declaration = Some(declaration);
        }
        let links = selected::publish(
            typed,
            program,
            sources,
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
                return Err("one public contract is associated with different closed selections");
            }
            if contract.selected_application.is_some()
                && contract.result_lifetimes != result_lifetimes
            {
                return Err("one public contract is published with different lifetime accounts");
            }
            contract.selected_application = Some(dispatch);
            contract.result_lifetimes = result_lifetimes;
        }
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
        Ok(())
    })();
    elaboration.module.identities = identities.build();
    result.map(|()| prepared).map_err(DeclarationError::from)
}

/// Prepares each exact supplied requirement's candidate intent. The complete
/// compilation still owes its body/refinement witnesses; receiving catalog
/// formation publishes these rows after those judgments. An identical retained
/// static-provider question owns its row and its independent proof instead.
///
/// A provider plan selects its checked adapters among these rows by the
/// provider's declaration identity and each requirement's identity
/// (`target_provider_admission::TerminalTargetProviderSelection::from_plans`), so a row
/// carries the identities this module already states: the boundary's
/// callable identity, the machine's callable identity and package, the
/// provider's exact-owner identity, and its path for reports. The machine is
/// the one `supplied_slots` reads as a root and retains a refinement witness
/// for. Final publication still requires that complete judgment. The rows state
/// no receiving application: the route declares only boundaries of traits
/// with no parameters (`read/calls.rs`, `boundary`).
pub(crate) fn provider_candidates(
    typed: &TypedTrees,
    machines: &IdTable<MachineId, SymbolHandle>,
    boundaries: &IdTable<semantic_vocabulary::BoundaryMachineId, SymbolHandle>,
    supplied: &[crate::SuppliedRequirement],
    static_conformances: &[terminal_check_tables::contracts::StaticConformanceQuestion],
    module: &mut terminal_psi::TerminalModule,
) -> Result<Vec<terminal_psi::ProviderCandidateConformance>, &'static str> {
    if supplied.is_empty() {
        return Ok(Vec::new());
    }
    let sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|_| "a provider toolchain source has no exact identity")?;
    let source_key = |provider: SymbolHandle, requirement: SymbolHandle| {
        (
            provider.arena_index(),
            provider.generation(),
            requirement.arena_index(),
            requirement.generation(),
        )
    };
    let mut static_providers = Vec::new();
    for (position, question) in static_conformances.iter().enumerate() {
        if question.provider.is_none() {
            continue;
        }
        if !typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(question.declaration)
            || !typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(question.requirement)
        {
            return Err("a static provider question has a stale source declaration");
        }
        static_providers.push((
            source_key(
                typed.implementation_value_head(question.declaration),
                question.requirement,
            ),
            position,
        ));
    }
    static_providers.sort_unstable_by_key(|(key, _)| *key);
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    let rows = (|| {
        let mut rows = Vec::with_capacity(supplied.len());
        for row in supplied {
            let boundary = boundaries
                .iter()
                .find_map(|(boundary, symbol)| (*symbol == row.requirement).then_some(boundary))
                .ok_or("a supplied requirement has no boundary declaration")?;
            let requirement = module
                .boundary_machine(boundary)
                .ok_or("a supplied requirement's boundary was not published")?
                .identity;
            let machine = module
                .machine(row.machine)
                .ok_or("a provider's machine is not in the module")?;
            let callable = machine
                .declaration
                .as_ref()
                .ok_or("a provider's machine has no declaration identity")?
                .callable;
            let symbol = *machines
                .get(row.machine)
                .ok_or("a provider's machine has no typed-tree declaration")?;
            let path = typed.symbols.display_path(row.provider, "::");
            if path.is_empty() {
                return Err("a provider has no declaration path");
            }
            let provider_declaration = NominalDeclarationIdentity::new(nominal(
                typed,
                &sources,
                row.provider,
                &mut identities,
            )?);
            let key = source_key(
                typed.implementation_value_head(row.provider),
                row.requirement,
            );
            let begin = static_providers.partition_point(|(candidate, _)| *candidate < key);
            let end = begin
                + static_providers[begin..].partition_point(|(candidate, _)| *candidate == key);
            if begin != end {
                let mut seen_boundaries = Vec::with_capacity(end - begin);
                for &(_, position) in &static_providers[begin..end] {
                    let question = &static_conformances[position];
                    let stated = question
                        .provider
                        .as_ref()
                        .ok_or("a static provider question lost its prepared candidate")?;
                    if seen_boundaries.contains(&stated.boundary) {
                        return Err("a supplied candidate has competing static provider questions");
                    }
                    seen_boundaries.push(stated.boundary);
                    if boundaries.get(stated.boundary) != Some(&row.requirement)
                        || stated.declaration != provider_declaration
                        || !matches!(
                            question.implementation,
                            terminal_check_tables::contracts::StaticImplementation::Machine(id)
                                if id == row.machine
                        )
                    {
                        return Err("a static provider question changes its supplied candidate");
                    }
                }
                // The complete question retains this exact row and proves its
                // required header before the one final catalog publication.
                continue;
            }
            rows.push(terminal_psi::ProviderCandidateConformance {
                boundary,
                requirement_identity: requirement,
                source_requirement_identity: requirement,
                declaration_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_application: terminal_psi::TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: identities.intern(&path),
                provider_declaration,
                candidate_identity: callable,
                source_candidate_identity: callable,
                source_candidate_package_identity: typed.symbols.symbol_package_identity(symbol),
                candidate: row.machine,
                signature: terminal_psi::ProviderSignature {
                    parameters: machine
                        .structural_parameters
                        .iter()
                        .map(|parameter| terminal_psi::ProviderSignatureParameter {
                            position: parameter.position,
                            structural_type: parameter.structural_type,
                            multiplicity: parameter.multiplicity,
                            access: parameter.access,
                            qualifications: parameter.qualifications.clone(),
                            projected_qualifications: parameter.projected_qualifications.clone(),
                        })
                        .collect(),
                },
                refinement: terminal_psi::ProviderRefinement {
                    realized_service_ceiling: machine.published_service_ceiling.clone(),
                    ..terminal_psi::ProviderRefinement::empty()
                },
            });
        }
        Ok(rows)
    })();
    module.identities = identities.build();
    let mut rows = rows?;
    let text = |identity: terminal_psi::TerminalIdentityIndex| {
        module
            .identities
            .text(identity)
            .unwrap_or_default()
            .to_owned()
    };
    rows.sort_by_cached_key(|row| {
        (
            row.boundary,
            text(row.provider_identity),
            text(row.provider_declaration.identity()),
            text(row.candidate_identity),
            row.candidate,
        )
    });
    Ok(rows)
}

fn declaration(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    symbol: SymbolHandle,
    signature: &Signature,
    machine: &TerminalMachine,
    published: Published<'_>,
    binder_reach: &BinderReach,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<(CheckedMachineDeclaration, Option<PreparedApplication>), &'static str> {
    let declared = typed
        .machine_by_symbol(symbol)
        .ok_or("the machine has no typed-tree declaration")?;
    let Some([state]) = typed
        .machine_states
        .span(declared.states)
        .ok_or("the machine's state span does not resolve")?
        .as_array()
    else {
        return Err("the machine does not have exactly one state");
    };
    let formals = typed
        .state_parameters
        .span(state.parameters)
        .ok_or("the machine's parameter span does not resolve")?;
    let callable = typed
        .machine_callable_identity_text(declared)
        .filter(|callable| !callable.is_empty())
        .ok_or("the machine has no callable identity")?;
    let semantic = semantic_identity(typed, symbol, identities)?;
    // A descriptive type identity erases reference lifetimes. Reuse the
    // complete signature normalization used by public requirement schemas so
    // these existing declaration fields retain the authored promise as well.
    let (parameter_types, result_type) = typed
        .machine_definition_types(declared)
        .ok_or("the machine has no complete declared signature identity")?;
    // A machine stage 04 generated for a static application also names the
    // generic machine it was generated from and commits to the application.
    let (specialization, prepared) = match typed.executable_application_template(symbol)? {
        Some(template) => {
            let (specialization, prepared) =
                application(typed, sources, symbol, template, binder_reach, identities)?;
            (Some(specialization), prepared)
        }
        None => (None, None),
    };
    let machine_identity = nominal(typed, sources, symbol, identities)?;
    let state_identity = nominal(typed, sources, state.symbol, identities)?;

    let contract = declaration_contract_commitment(
        typed,
        sources,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &machine.contract.requires,
        machine
            .contract
            .ensures
            .iter()
            .map(|clause| &clause.proposition),
        &machine.contract.crash_routes,
        signature,
        published,
    )?;
    Ok((
        CheckedMachineDeclaration {
            machine: NominalDeclarationIdentity::new(machine_identity),
            state: NominalDeclarationIdentity::new(state_identity),
            semantic_declaration: semantic,
            parameter_types: parameter_types
                .iter()
                .map(|text| identities.intern(text))
                .collect(),
            callable: identities.intern(&callable),
            result_type: identities.intern(&result_type),
            contract,
            published_may_suspend: machine.published_may_suspend,
            published_may_block: machine.published_may_block,
            specialization,
        },
        prepared,
    ))
}

/// What the declaration of `instance`, a machine stage 04 generated from the
/// generic machine `template`, states beside its own identity: the generic
/// machine's identities and a commitment to the application.
///
/// The commitment is this route's own, like the contract commitment: a
/// digest of the generic machine's callable identity and the identity of
/// each type and implementation the application binds, in parameter order.
/// Two machines generated from one generic machine at the same arguments
/// commit alike, and no other pair does. Type, implementation, callable
/// and scalar value arguments each retain their own identity.
fn application(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    instance: SymbolHandle,
    template: SymbolHandle,
    binder_reach: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        terminal_psi::CheckedMachineSpecialization,
        Option<PreparedApplication>,
    ),
    &'static str,
> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let declared = typed
        .machine_by_symbol(template)
        .ok_or("a generated machine's generic machine has no typed-tree declaration")?;
    let callable = typed
        .machine_callable_identity_text(declared)
        .filter(|callable| !callable.is_empty())
        .ok_or("a generated machine's generic machine has no callable identity")?;
    // A closed application retains the same identity scope as its actual
    // template and arguments. Anonymous invocation source does not acquire
    // a package owner merely because stage 04 generated a specialization.
    let semantic = semantic_identity(typed, template, identities)?;
    let row = typed
        .machine_instantiation(instance)?
        .filter(|row| row.template() == template)
        .ok_or("a generated machine does not have exactly one application")?;
    let binding_application = row.binding_application();
    if !typed
        .expression_table
        .static_machine_application_is_valid(binding_application)
    {
        return Err("a generated machine has a foreign binding application");
    }
    let bindings = typed
        .expression_table
        .static_machine_application_bindings(binding_application);
    if bindings.is_empty() {
        return Err("a generated machine's application binds nothing");
    }
    let arguments = typed
        .expression_table
        .static_machine_application_arguments(binding_application);
    if arguments.len() != bindings.len() {
        return Err(
            "a generated machine's application binds other than one argument per parameter",
        );
    }
    let (parameters, enclosing_capture) =
        match row {
            MachineInstantiation::Specialization(specialization) => {
                // An enclosing application binds the inherited prefix of a nested
                // helper. The helper's own binders survive under fresh symbols;
                // authenticate both parts rather than inventing bindings for them.
                let parameters = typed
                    .data_type_parameters
                    .span(specialization.template_parameters)
                    .ok_or("a specialization lost its retained binder roster")?;
                let source = typed.machine_type_parameters(declared);
                let remaining = typed
                    .machine_by_symbol(instance)
                    .map(|machine| typed.machine_type_parameters(machine))
                    .ok_or("a specialization lost its instance declaration")?;
                if source.len() != parameters.len() + remaining.len()
                    || !source.iter().take(parameters.len()).eq(parameters.iter())
                    || !source.iter().skip(parameters.len()).zip(remaining).all(
                        |(original, copied)| {
                            typed.symbols.get(copied.symbol).generated_from == original.symbol
                                && original.kind == copied.kind
                                && original.bounds == copied.bounds
                        },
                    )
                {
                    return Err("a specialization changed its bound or remaining binder roster");
                }
                let mut bound = parameters.to_vec();
                bound.extend(
                    typed
                        .machine_callable_parameters(declared)
                        .into_iter()
                        .skip(source.len()),
                );
                (bound, false)
            }
            MachineInstantiation::Capture(selection, capture) => {
                let owner = typed
                    .captured_conformance_owner(selection, capture)
                    .ok_or("a captured application lost its exact enclosing map")?;
                if capture.normalized_template_identity != callable {
                    return Err("a captured application lost its exact source template");
                }
                (typed.conformance_type_parameters(owner).to_vec(), true)
            }
        };
    let mut prepared = parameters
        .iter()
        .all(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Implementation
                    | TypeParameterKind::Machine { .. }
            ) || parameter.kind.is_const_or_value()
        })
        .then(|| PreparedApplication {
            template,
            enclosing_capture,
            authored_terminates: false,
            forwarded_calls: Vec::new(),
            parameter_kinds: Vec::with_capacity(bindings.len()),
            telescope: Vec::with_capacity(bindings.len()),
        });
    if prepared.is_some()
        && (parameters.len() != bindings.len()
            || !parameters.iter().zip(bindings).all(|(parameter, binding)| {
                parameter.symbol == binding.parameter
                    && match binding.value {
                        StaticMachineBindingValue::Type(_) => {
                            matches!(parameter.kind, TypeParameterKind::Type)
                        }
                        StaticMachineBindingValue::Const(_) => parameter.kind.is_const_or_value(),
                        StaticMachineBindingValue::Conformance(_) => {
                            parameter.kind == TypeParameterKind::Implementation
                        }
                        StaticMachineBindingValue::Machine(_) => {
                            matches!(parameter.kind, TypeParameterKind::Machine { .. })
                        }
                        _ => false,
                    }
            }))
    {
        return Err("a checked specialization lost its complete template binder roster");
    }
    let commitment = application_bindings_commitment(
        typed,
        sources,
        &callable,
        bindings,
        binder_reach,
        identities,
        &mut prepared,
    )?;
    Ok((
        terminal_psi::CheckedMachineSpecialization {
            capture: None,
            template_entry: NominalDeclarationIdentity::new(nominal(
                typed,
                sources,
                typed
                    .machine_states(declared)
                    .first()
                    .ok_or("a generated machine's template has no exact entry")?
                    .symbol,
                identities,
            )?),
            template: NominalDeclarationIdentity::new(nominal(
                typed, sources, template, identities,
            )?),
            template_callable: identities.intern(&callable),
            template_semantic_declaration: semantic,
            commitment,
        },
        prepared,
    ))
}

// Checked bodies and descriptions use the same complete argument calculation.
fn application_bindings_commitment(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    callable: &str,
    bindings: &[crate::source_state::static_applications::StaticMachineBinding],
    binder_reach: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
    identities: &mut TerminalIdentityTableBuilder,
    prepared: &mut Option<PreparedApplication>,
) -> Result<[u8; 32], &'static str> {
    use crate::source_state::static_applications::StaticMachineBindingValue;
    let mut commitment =
        application_identity::conformance_identity::MachineApplicationCommitment::new(callable)?;
    let mut binder_reach = binder_reach.iter();
    for binding in bindings {
        match &binding.value {
            StaticMachineBindingValue::Type(type_reference) => {
                let argument = type_argument(typed, *type_reference)?;
                commitment.type_argument(&argument)?;
                if let Some(prepared) = prepared.as_mut() {
                    prepared.parameter_kinds.push(0);
                    prepared
                        .telescope
                        .push(PreparedParameter::Ready(ClosedReachParameter::Type {
                            argument,
                        }));
                }
            }
            // The record supplied to an implementation binder is an ordinary
            // static value. Both spellings publish its complete canonical value.
            StaticMachineBindingValue::Conformance(_) | StaticMachineBindingValue::Const(_) => {
                let argument = const_argument(typed, sources, binding, bindings)?;
                commitment.const_argument(&argument)?;
                if let Some(prepared) = prepared.as_mut() {
                    prepared.parameter_kinds.push(1);
                    prepared.telescope.push(PreparedParameter::Ready(
                        ClosedReachParameter::Const { argument },
                    ));
                }
            }
            StaticMachineBindingValue::Machine(argument) => {
                if argument.application.is_some() {
                    return Err(
                        "an application's callable argument must select its declared machine",
                    );
                }
                let machine = typed
                    .machine_by_symbol(argument.symbol)
                    .or_else(|| {
                        typed
                            .unique_machine_by_entry_state_symbol(argument.symbol)
                            .map(|(machine, _)| machine)
                    })
                    .ok_or("an application's callable argument has no exact named machine")?;
                let identity = semantic_identity(typed, machine.symbol, identities)?;
                commitment.machine_argument(
                    identities
                        .text(identity)
                        .ok_or("an application's callable identity is absent from its table")?,
                )?;
                if let Some(prepared) = prepared.as_mut() {
                    let contract = typed
                        .retained_static_machine_contract(binding.parameter)
                        .ok_or("an application's callable binder lost its requirement")?;
                    let (_, upper_bound) = binder_reach
                        .next()
                        .filter(|(parameter, _)| *parameter == binding.parameter)
                        .ok_or("an application's callable binder lost its reach ceiling")?;
                    let (crashes, terminates) =
                        crate::read::services::static_callback_boolean_bounds(
                            typed,
                            contract.signature(),
                        );
                    prepared.parameter_kinds.push(3);
                    prepared.telescope.push(PreparedParameter::Machine {
                        selected: identity,
                        template: crate::is_generic_template(typed, machine)
                            .then_some(machine.symbol),
                        bounds: CallbackBounds {
                            reach: upper_bound.clone(),
                            may_suspend: contract.signature().suspends,
                            may_block: contract.signature().blocks,
                            crashes,
                            terminates,
                        },
                    });
                }
            }
            StaticMachineBindingValue::RuntimeValue { .. } => {
                return Err("a generated machine's application binds a runtime value");
            }
            StaticMachineBindingValue::Proof(_) => {
                return Err("logical evidence is not an executable application commitment");
            }
        }
    }
    Ok(commitment.finish())
}

pub(crate) fn access_caller_route(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    selected: &crate::source_state::expression::StaticMachineArgument,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::StructuralEstablishmentRoute, &'static str> {
    use terminal_psi::{CheckedMachineDeclaration, StructuralEstablishmentRoute};
    if let Some((owner, requirement)) = typed.trait_machine_signature(selected.symbol) {
        let callable = typed.trait_requirement_callable_identity_text(owner, requirement);
        if callable.is_empty() {
            return Err("access caller requirement lost its callable identity");
        }
        let specialization = typed
            .closed_requirement_application(requirement.symbol)
            .map(|closed| requirement_application(typed, sources, &closed, identities))
            .transpose()?
            .map(|(application, _)| application);
        let identity = CheckedMachineDeclaration::callable_evidence_identity(
            &callable,
            specialization
                .as_ref()
                .map(|application| &application.commitment),
        );
        let declaration = NominalDeclarationIdentity::new(nominal(
            typed,
            sources,
            requirement.symbol,
            identities,
        )?);
        let requirement_identity = identities.intern(&identity);
        return Ok(if owner.is_boundary {
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            }
        } else {
            StructuralEstablishmentRoute::CheckedRequirement {
                declaration,
                requirement_identity,
            }
        });
    }
    let machine = typed
        .machine_by_symbol(selected.symbol)
        .or_else(|| typed.machine_holding_state(selected.symbol))
        .ok_or("access caller has no retained machine declaration")?;
    let callable = typed
        .machine_callable_identity_text(machine)
        .filter(|value| !value.is_empty())
        .ok_or("access caller has no callable identity")?;
    let (declaration, callable) = if let Some(template) =
        typed.executable_application_template(machine.symbol)?
    {
        let (application, _) =
            application(typed, sources, machine.symbol, template, &[], identities)?;
        let template_callable = identities
            .text(application.template_callable)
            .ok_or("access caller lost its template callable identity")?;
        let identity = CheckedMachineDeclaration::callable_evidence_identity(
            template_callable,
            Some(&application.commitment),
        );
        (application.template, identity)
    } else if selected.is_bare_declaration() && !typed.machine_type_parameters(machine).is_empty() {
        // The exact template's issuer is already checked against each
        // specialization. This is not a closed callable commitment.
        (
            NominalDeclarationIdentity::new(nominal(typed, sources, machine.symbol, identities)?),
            callable,
        )
    } else {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::{
            StaticMachineBinding, StaticMachineBindingValue,
        };
        use crate::source_state::types::TypeReferenceNode;
        let parameters = typed.machine_type_parameters(machine);
        if !typed
            .type_reference_table
            .contains_type_reference(selected.type_reference)
        {
            return Err("access caller lost its prepared declaration application");
        }
        let arguments = match typed
            .type_reference_table
            .type_reference(selected.type_reference)
        {
            TypeReferenceNode::Named { symbol, .. } if *symbol == machine.symbol => &[][..],
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } if *base_symbol == machine.symbol => typed
                .type_reference_table
                .type_reference_handles(*arguments),
            _ => return Err("access caller lost its prepared declaration application"),
        };
        if arguments.len() != parameters.len() + machine.conformance_bounds.len() {
            return Err(
                "access caller needs its complete type, value and implementation arguments",
            );
        }
        let mut bindings = Vec::with_capacity(arguments.len());
        for (parameter, reference) in parameters.iter().zip(arguments) {
            let value = match parameter.kind {
                TypeParameterKind::Type => StaticMachineBindingValue::Type(*reference),
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                    StaticMachineBindingValue::Const(*reference)
                }
                _ => return Err("access caller has an unsupported static binder"),
            };
            bindings.push(StaticMachineBinding {
                parameter: parameter.symbol,
                value,
            });
        }
        for (bound, reference) in machine
            .conformance_bounds
            .iter()
            .zip(&arguments[parameters.len()..])
        {
            let argument = typed.static_operand_from_type_reference(*reference)?;
            bindings.push(StaticMachineBinding {
                parameter: bound.binder,
                value: StaticMachineBindingValue::Conformance(argument),
            });
        }
        let identity = if bindings.is_empty() {
            callable
        } else {
            let commitment = application_bindings_commitment(
                typed,
                sources,
                &callable,
                &bindings,
                &[],
                identities,
                &mut None,
            )?;
            CheckedMachineDeclaration::callable_evidence_identity(&callable, Some(&commitment))
        };
        (
            NominalDeclarationIdentity::new(nominal(typed, sources, machine.symbol, identities)?),
            identity,
        )
    };
    Ok(StructuralEstablishmentRoute::ExactMachine {
        declaration,
        machine_identity: identities.intern(&callable),
    })
}

fn type_argument(
    typed: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> Result<String, &'static str> {
    typed
        .type_identity_text(typed.package_qualified_type_identity(reference))
        .filter(|text| !text.is_empty())
        .ok_or("an application's type argument has no identity")
}

fn const_argument(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    binding: &crate::source_state::static_applications::StaticMachineBinding,
    bindings: &[crate::source_state::static_applications::StaticMachineBinding],
) -> Result<application_identity::const_value::CanonicalConstValue, &'static str> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::static_applications::StaticMachineBindingValue;
    use application_identity::const_value::CanonicalConstValue;

    let reference = match &binding.value {
        StaticMachineBindingValue::Conformance(argument) => {
            let selected = typed
                .conformance_by_symbol(argument.symbol)
                .ok_or("an application's implementation argument names no implementation")?;
            return typed.canonical_operation_record_value(selected.symbol, sources);
        }
        StaticMachineBindingValue::Const(reference) => *reference,
        _ => return Err("an application's value belongs to another binding kind"),
    };
    let binder = binding.parameter;
    let parameter = typed
        .data_type_parameter_by_symbol(binder)
        .ok_or("an application's value binder has no declaration")?;
    let (TypeParameterKind::Const { type_reference } | TypeParameterKind::Value { type_reference }) =
        parameter.kind
    else {
        return Err("an application's value binding belongs to another binder kind");
    };
    let owner = typed.symbols.get(binder).parent;
    if let Some(required) = typed.static_record_schema(type_reference, owner) {
        let type_bindings = bindings
            .iter()
            .filter_map(|binding| match binding.value {
                crate::source_state::static_applications::StaticMachineBindingValue::Type(
                    reference,
                )
                | crate::source_state::static_applications::StaticMachineBindingValue::Const(
                    reference,
                ) => reference
                    .is_valid()
                    .then_some((binding.parameter, reference)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let required = required
            .under_invocation(typed, owner, owner, &type_bindings, &[])
            .ok_or("an application's record argument lost its instantiated schema")?;
        let operand = typed.static_operand_from_type_reference(reference)?;
        if operand.application.is_some()
            || operand.evidence_projection.is_some()
            || operand.const_literal.is_some()
        {
            return Err("an application's record argument changed its exact named operand");
        }
        let (target, actual, _) = typed
            .resolve_static_record_target(operand.symbol, &required, true)
            .map_err(|_| "an application's record argument has no exact named value")?;
        if !required.same_application(typed, &actual) {
            return Err("an application's record argument has another declared schema");
        }
        return typed.canonical_static_record_target_value(target, sources);
    }
    if typed.primitive_type_reference(type_reference).is_none() {
        let operand = typed.static_operand_from_type_reference(reference)?;
        return typed.canonical_aggregate_argument(type_reference, &operand);
    }
    let carrier = typed
        .type_identity_text(typed.package_qualified_type_identity(type_reference))
        .filter(|text| !text.is_empty())
        .ok_or("an application's value parameter type has no identity")?;
    let primitive = typed
        .primitive_type_reference(type_reference)
        .ok_or("an application's value binder needs its admitted scalar carrier")?;
    let value = typed.static_operand_from_type_reference(reference)?;
    let decoded = typed.callable_scalar_value(primitive, &value)?;
    let mut value = CanonicalConstValue::from_decoded(&decoded, "")
        .ok_or("an application's value binding has no canonical encoding")?;
    // The outer type names the exact source binder. The encoding retains the
    // landed scalar type and value checked against that binder above.
    value.type_name = carrier;
    Ok(value)
}

/// Close a generated body against the template contract this compilation
/// judges. Type and const applications preserve the generated body's fixed
/// service and operational rows.
pub(crate) fn close_specializations(
    generic: &[terminal_check_tables::compilation::GenericForms],
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), (MachineId, &'static str)> {
    if applications.is_empty() {
        return Ok(());
    }
    let bases: arena::HandleKeyMap<SymbolHandle, _> = generic
        .iter()
        .map(|generic| (generic.template, template_commitment(generic)))
        .collect();
    close_specializations_with_bases(&bases, applications, closure)
}

pub(crate) type TemplateCommitments =
    arena::HandleKeyMap<SymbolHandle, Result<Option<[u8; 32]>, &'static str>>;

pub(crate) fn close_specializations_with_bases(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), (MachineId, &'static str)> {
    let (polymorphic, direct): (Vec<_>, Vec<_>) =
        applications.into_iter().partition(|(_, application)| {
            application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(_),
                        ..
                    }
                )
            })
        });
    if !direct.is_empty() {
        close_specialization_wave(bases, direct, closure)?;
    }
    if !polymorphic.is_empty() {
        close_specialization_wave(bases, polymorphic, closure)?;
    }
    Ok(())
}

fn close_specialization_wave(
    bases: &TemplateCommitments,
    applications: Vec<(MachineId, PreparedApplication)>,
    closure: &mut Elaboration,
) -> Result<(), (MachineId, &'static str)> {
    let mut chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: None,
                        ..
                    } => Some(*selected),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    chosen.sort_unstable();
    chosen.dedup();
    let mut selections = if chosen.is_empty() {
        Vec::new()
    } else {
        closure
            .module
            .machines
            .iter()
            .filter_map(|machine| {
                let declaration = machine.declaration.as_ref()?;
                chosen
                    .binary_search(&declaration.semantic_declaration)
                    .ok()?;
                Some((
                    declaration.semantic_declaration,
                    ReachSelection {
                        callee: Some(machine.id),
                        contract: declaration.contract,
                        reach: machine.published_service_ceiling.clone(),
                        writes: machine.contract.published_writes.clone(),
                        may_suspend: declaration.published_may_suspend,
                        may_block: declaration.published_may_block,
                        crashes: terminal_semantics::static_reach::crash_flags(
                            &machine.crash_routes,
                        ),
                        terminates: machine.contract.termination
                            == semantic_vocabulary::Termination::Terminates,
                        schema: None,
                    },
                ))
            })
            .collect::<Vec<_>>()
    };
    let mut schema_chosen = applications
        .iter()
        .flat_map(|(_, application)| {
            application
                .telescope
                .iter()
                .filter_map(|parameter| match parameter {
                    PreparedParameter::Machine {
                        selected,
                        template: Some(template),
                        ..
                    } => Some((*selected, *template)),
                    _ => None,
                })
        })
        .collect::<Vec<_>>();
    schema_chosen.sort_unstable_by_key(|(selected, _)| *selected);
    schema_chosen.dedup_by_key(|(selected, _)| *selected);
    for (selected, template) in schema_chosen {
        let mut instances = closure.module.machines.iter().filter(|machine| {
            machine
                .closed_reach_application
                .as_ref()
                .is_some_and(|app| app.template_identity == selected)
        });
        let selection = if let Some(first) = instances.next() {
            let first_app = first
                .closed_reach_application
                .as_ref()
                .expect("filtered for closed_reach_application");
            let template_commitment = first_app.template_commitment;
            let mut reach = first.published_service_ceiling.clone();
            let first_decl = first.declaration.as_ref();
            let mut may_suspend = first_decl.is_some_and(|decl| decl.published_may_suspend);
            let mut may_block = first_decl.is_some_and(|decl| decl.published_may_block);
            let mut crashes = terminal_semantics::static_reach::crash_flags(&first.crash_routes);
            let mut terminates =
                first.contract.termination == semantic_vocabulary::Termination::Terminates;
            let mut all_writes_empty = first
                .contract
                .published_writes
                .as_ref()
                .is_some_and(Vec::is_empty);
            for instance in instances {
                let app = instance
                    .closed_reach_application
                    .as_ref()
                    .expect("filtered for closed_reach_application");
                if app.template_commitment != template_commitment {
                    return Err((
                        instance.id,
                        "polymorphic callback instances disagree on their template commitment",
                    ));
                }
                reach.extend_from_slice(&instance.published_service_ceiling);
                if let Some(decl) = instance.declaration.as_ref() {
                    may_suspend |= decl.published_may_suspend;
                    may_block |= decl.published_may_block;
                }
                let instance_crashes =
                    terminal_semantics::static_reach::crash_flags(&instance.crash_routes);
                crashes[0] |= instance_crashes[0];
                crashes[1] |= instance_crashes[1];
                terminates &=
                    instance.contract.termination == semantic_vocabulary::Termination::Terminates;
                all_writes_empty &= instance
                    .contract
                    .published_writes
                    .as_ref()
                    .is_some_and(Vec::is_empty);
            }
            reach.sort_unstable();
            reach.dedup();
            ReachSelection {
                callee: None,
                contract: template_commitment,
                reach,
                writes: all_writes_empty.then(Vec::new),
                may_suspend,
                may_block,
                crashes,
                terminates,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment,
                }),
            }
        } else if let Some(Ok(Some(base))) = bases.get(&template).copied() {
            ReachSelection {
                callee: None,
                contract: base,
                reach: Vec::new(),
                writes: Some(Vec::new()),
                may_suspend: false,
                may_block: false,
                crashes: [false, false],
                terminates: true,
                schema: Some(terminal_psi::ClosedReachSchema {
                    template_identity: selected,
                    template_commitment: base,
                }),
            }
        } else {
            continue;
        };
        selections.push((selected, selection));
    }
    selections.sort_unstable_by_key(|(identity, _)| *identity);
    struct StagedApplication {
        owner: MachineId,
        template_base_commitment: [u8; 32],
        enclosing_capture: bool,
        authored_terminates: bool,
        parameter_kinds: Vec<u8>,
        telescope: Vec<ClosedReachParameter>,
        calls: Vec<terminal_psi::ClosedReachCall>,
        forwarded_calls: Vec<terminal_psi::ClosedForwardedCall>,
        reach: terminal_psi::ContractDependency<Vec<semantic_vocabulary::ServiceId>, Vec<u32>>,
        operational: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5],
        write_frame: terminal_psi::ClosedWriteFrameDependency,
    }

    let mut staged = Vec::with_capacity(applications.len());
    let mut identities = std::mem::take(&mut closure.module.identities).into_builder();
    for (owner, application) in applications {
        let result: Result<Option<StagedApplication>, &'static str> = (|| {
            let machine = closure
                .module
                .machine(owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            let Some(template_base_commitment) = bases
                .get(&application.template)
                .copied()
                .ok_or("a checked specialization has no prepared template contract")??
            else {
                // The template's own failed check form reports its reason and
                // prevents the compilation from reaching publication.
                return Ok(None);
            };
            if application.telescope.iter().any(|parameter| {
                matches!(
                    parameter,
                    PreparedParameter::Machine {
                        template: Some(template),
                        ..
                    } if matches!(bases.get(template), Some(Ok(None)))
                )
            }) {
                // The polymorphic callback's own failed check form reports its
                // reason and prevents the compilation from reaching publication.
                return Ok(None);
            }
            let telescope = application
                .telescope
                .into_iter()
                .map(|parameter| parameter.close(&selections))
                .collect::<Result<Vec<_>, _>>()?;
            let mut calls = Vec::new();
            for invocation in machine.module_invocations() {
                let Some(binder) = invocation.static_reach_binding else {
                    continue;
                };
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(binder as usize)
                else {
                    return Err("a static callback invocation lost its exact application binder");
                };
                let call_application = if let Some(schema) = &binding.schema {
                    let callee = closure
                        .module
                        .machine(invocation.inputs.callee)
                        .ok_or("a polymorphic callback invocation names an absent callee")?;
                    let selected = callee
                        .closed_reach_application
                        .as_ref()
                        .ok_or("a polymorphic callback callee has no retained application")?;
                    if selected.template_identity != schema.template_identity
                        || selected.template_commitment != schema.template_commitment
                    {
                        return Err(
                            "a polymorphic callback invocation differs from its template schema",
                        );
                    }
                    let arguments = selected
                        .telescope
                        .iter()
                        .map(|parameter| match parameter {
                            ClosedReachParameter::Type { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Type(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Const { argument } => {
                                let text = argument.index_identity().ok_or(
                                    "a polymorphic callback const argument has no identity",
                                )?;
                                Ok(terminal_psi::ClosedReachArgument::Const(
                                    identities.intern(&text),
                                ))
                            }
                            ClosedReachParameter::Proposition { argument } => {
                                Ok(terminal_psi::ClosedReachArgument::Proposition(
                                    identities.intern(argument),
                                ))
                            }
                            ClosedReachParameter::Machine(nested) => {
                                Ok(terminal_psi::ClosedReachArgument::Machine {
                                    identity: nested.selected_identity,
                                    contract_commitment: nested.selected_contract_commitment,
                                })
                            }
                        })
                        .collect::<Result<Vec<_>, &'static str>>()?;
                    Some(terminal_psi::ClosedReachCallApplication {
                        callee: invocation.inputs.callee,
                        specialization_commitment: selected.specialization_commitment,
                        arguments,
                    })
                } else {
                    if binding.callee != Some(invocation.inputs.callee) {
                        return Err("a static callback invocation changed its selected machine");
                    }
                    None
                };
                calls.push(terminal_psi::ClosedReachCall {
                    site: invocation.site,
                    binder,
                    application: call_application,
                });
            }
            calls.sort_unstable_by_key(|call| call.site);
            let mut forwarded_calls = application.forwarded_calls;
            forwarded_calls.sort_unstable_by_key(|call| call.site);
            let authored_terminates = application.authored_terminates;
            Ok(Some(StagedApplication {
                owner,
                template_base_commitment,
                enclosing_capture: application.enclosing_capture,
                authored_terminates,
                parameter_kinds: application.parameter_kinds,
                telescope,
                calls,
                forwarded_calls,
                reach: Default::default(),
                operational: [
                    false.into(),
                    false.into(),
                    false.into(),
                    false.into(),
                    (!authored_terminates).into(),
                ],
                write_frame: Some(terminal_psi::ContractDependency::default()),
            }))
        })();
        match result {
            Ok(Some(entry)) => staged.push(entry),
            Ok(None) => {}
            Err(reason) => {
                closure.module.identities = identities.build();
                return Err((owner, reason));
            }
        }
    }
    closure.module.identities = identities.build();
    staged.sort_unstable_by_key(|entry| entry.owner);
    // Keep only forwarded calls targeting a closed specialized machine in this
    // module and ensure their binder bindings match exact machine parameters.
    let staged_owners: Vec<MachineId> = staged.iter().map(|entry| entry.owner).collect();
    for entry in &mut staged {
        entry
            .forwarded_calls
            .retain(|call| staged_owners.binary_search(&call.callee).is_ok());
    }
    // Derive reach, suspension, and blocking dependencies in one unified
    // fixed point across direct callback calls and forwarded wrapper calls.
    let mut fixed_reach_base: Vec<Vec<semantic_vocabulary::ServiceId>> =
        Vec::with_capacity(staged.len());
    for entry in &staged {
        let machine = closure.module.machine(entry.owner).ok_or((
            entry.owner,
            "a prepared application has no exact emitted owner",
        ))?;
        let base = if let Some(ceiling) = &machine.declared_service_reach {
            ceiling.clone()
        } else {
            let mut fixed = terminal_semantics::static_reach::fixed_specialization_reach(
                &closure.module,
                machine,
            )
            .map_err(|reason| (entry.owner, reason))?;
            // Exclude services contributed by forwarded calls from the fixed base;
            // the fixed point below re-adds their exact concrete/non-forwarded parts.
            if !entry.forwarded_calls.is_empty() {
                fixed = terminal_semantics::static_reach::direct_machine_service_reach(
                    &closure.module,
                    machine,
                )
                .map_err(|reason| (entry.owner, reason))?;
                for call in machine
                    .module_invocations()
                    .filter(|call| call.static_reach_binding.is_none())
                {
                    let site = match call.site {
                        semantic_vocabulary::InvocationSite::Operation(id) => {
                            terminal_psi::CallSite::Operation(id)
                        }
                        semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                        | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                        | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                            terminal_psi::CallSite::Edge(id)
                        }
                    };
                    if call.inputs.required_contract.is_none()
                        && entry
                            .forwarded_calls
                            .binary_search_by_key(&site, |forwarded| forwarded.site)
                            .is_ok_and(|pos| {
                                entry.forwarded_calls[pos].callee == call.inputs.callee
                            })
                    {
                        continue;
                    }
                    let contract = closure
                        .module
                        .invocation_machine_contract(
                            call.inputs.callee,
                            call.inputs.required_contract,
                        )
                        .ok_or((entry.owner, "fixed reach call has no exact public contract"))?;
                    fixed.extend_from_slice(&contract.published_service_ceiling);
                }
                fixed.sort_unstable();
                fixed.dedup();
            }
            fixed
        };
        fixed_reach_base.push(base);
    }
    let direct_write_frames = {
        let mut callback_lists: Vec<Vec<(semantic_vocabulary::InvocationSite, u32, MachineId)>> =
            Vec::with_capacity(staged.len());
        for entry in &staged {
            let machine = closure.module.machine(entry.owner).ok_or((
                entry.owner,
                "a prepared application has no exact emitted owner",
            ))?;
            let callbacks = machine
                .module_invocations()
                .filter_map(|invocation| {
                    Some((
                        invocation.site,
                        invocation.static_reach_binding?,
                        invocation.inputs.callee,
                    ))
                })
                .collect();
            callback_lists.push(callbacks);
        }
        let requests: Vec<_> = staged
            .iter()
            .zip(&callback_lists)
            .map(|(entry, callbacks)| {
                terminal_semantics::borrowed_storage::DirectWriteFrameRequest {
                    owner: entry.owner,
                    static_callbacks: callbacks,
                    forwarded_calls: &entry.forwarded_calls,
                }
            })
            .collect();
        terminal_semantics::borrowed_storage::direct_write_frame_dependencies(
            &closure.module,
            &requests,
        )
        .map_err(|error| (error.machine.unwrap_or(staged[0].owner), error.detail))?
    };
    for (entry, direct) in staged.iter_mut().zip(&direct_write_frames) {
        entry.write_frame = direct.term.clone();
    }
    let propagate_closed = |staged: &mut [StagedApplication],
                            apply_conservative: bool|
     -> Result<(), (MachineId, &'static str)> {
        loop {
            let mut changed = false;
            for index in 0..staged.len() {
                let owner = staged[index].owner;
                let machine = closure
                    .module
                    .machine(owner)
                    .ok_or((owner, "a prepared application has no exact emitted owner"))?;
                let mut next_reach = terminal_psi::ContractDependency {
                    concrete: fixed_reach_base[index].clone(),
                    parameters: Vec::new(),
                };
                if machine.declared_service_reach.is_none() {
                    for call in &staged[index].calls {
                        next_reach.insert_parameter(call.binder);
                    }
                    for forwarded in &staged[index].forwarded_calls {
                        let Ok(callee_idx) = staged_owners.binary_search(&forwarded.callee) else {
                            continue;
                        };
                        let substituted = staged[callee_idx]
                            .reach
                            .substitute(|callee_binder| {
                                if let Ok(pos) = forwarded
                                    .bindings
                                    .binary_search_by_key(&callee_binder, |(c, _)| *c)
                                {
                                    Ok(terminal_psi::ContractDependency {
                                        concrete: Vec::new(),
                                        parameters: vec![forwarded.bindings[pos].1],
                                    })
                                } else {
                                    let Some(ClosedReachParameter::Machine(binding)) =
                                        staged[callee_idx].telescope.get(callee_binder as usize)
                                    else {
                                        return Err(
                                            "forwarded reach dependency is outside callee telescope",
                                        );
                                    };
                                    Ok(terminal_psi::ContractDependency {
                                        concrete: binding.selected_reach.clone(),
                                        parameters: Vec::new(),
                                    })
                                }
                            })
                            .map_err(|reason| (owner, reason))?;
                        next_reach.join(&substituted);
                    }
                }
                let mut next_ops: [terminal_psi::ContractDependency<bool, Vec<u32>>; 5] =
                    Default::default();
                let own_crashes = terminal_semantics::static_reach::direct_machine_crashes(machine);
                let mut fixed_ops = [false, false, own_crashes[0], own_crashes[1], false];
                let binding_upper = |binding: &terminal_psi::ClosedReachMachineBinding,
                                     axis: usize| match axis {
                    0 => binding.upper_bound_may_suspend,
                    1 => binding.upper_bound_may_block,
                    2 => binding.upper_bound_crashes[0],
                    3 => binding.upper_bound_crashes[1],
                    _ => !binding.upper_bound_terminates,
                };
                let binding_selected =
                    |binding: &terminal_psi::ClosedReachMachineBinding, axis: usize| match axis {
                        0 => binding.selected_may_suspend,
                        1 => binding.selected_may_block,
                        2 => binding.selected_crashes[0],
                        3 => binding.selected_crashes[1],
                        _ => !binding.selected_terminates,
                    };
                let substitute_forwarded_ops =
                    |callee_idx: usize,
                     bindings: &[(u32, u32)],
                     next_ops: &mut [terminal_psi::ContractDependency<bool, Vec<u32>>; 5]|
                     -> Result<(), (MachineId, &'static str)> {
                        for (axis, next_axis) in next_ops.iter_mut().enumerate() {
                            let substituted = staged[callee_idx].operational[axis]
                                .substitute(|callee_binder| {
                                    if let Ok(bpos) =
                                        bindings.binary_search_by_key(&callee_binder, |(c, _)| *c)
                                    {
                                        let caller_binder = bindings[bpos].1;
                                        let Some(ClosedReachParameter::Machine(binding)) =
                                            staged[index].telescope.get(caller_binder as usize)
                                        else {
                                            return Err(
                                                "forwarded binder is outside caller telescope",
                                            );
                                        };
                                        Ok(terminal_psi::ContractDependency::parameter(
                                            caller_binder,
                                            binding_upper(binding, axis),
                                        ))
                                    } else {
                                        let Some(ClosedReachParameter::Machine(binding)) = staged
                                            [callee_idx]
                                            .telescope
                                            .get(callee_binder as usize)
                                        else {
                                            return Err(
                                                "forwarded callee binder is outside telescope",
                                            );
                                        };
                                        Ok(binding_selected(binding, axis).into())
                                    }
                                })
                                .map_err(|reason| (owner, reason))?;
                            next_axis.join(&substituted);
                        }
                        Ok(())
                    };
                let invocation_may_diverge =
                    |callee: MachineId,
                     required_contract: Option<semantic_vocabulary::ContractId>,
                     header: &terminal_psi::MachineContract| {
                        if header.termination == semantic_vocabulary::Termination::Terminates {
                            return false;
                        }
                        if required_contract.is_none()
                            && closure
                                .module
                                .execution
                                .callables
                                .machine_envelope(callee)
                                .is_some_and(|envelope| {
                                    matches!(
                                        &envelope.termination,
                                        terminal_psi::TerminalCallableTermination::Terminates {
                                            premises
                                        } if premises.is_empty()
                                    )
                                })
                        {
                            return false;
                        }
                        true
                    };
                for call in machine.module_invocations() {
                    if let Some(binder) = call.static_reach_binding {
                        let Some(ClosedReachParameter::Machine(binding)) =
                            staged[index].telescope.get(binder as usize)
                        else {
                            return Err((owner, "worker call lost its declared callable binder"));
                        };
                        for (axis, next_axis) in next_ops.iter_mut().enumerate() {
                            if binding_upper(binding, axis) {
                                next_axis.insert_parameter(binder);
                            }
                        }
                    } else {
                        let site = match call.site {
                            semantic_vocabulary::InvocationSite::Operation(id) => {
                                terminal_psi::CallSite::Operation(id)
                            }
                            semantic_vocabulary::InvocationSite::ExternalCompletion(id)
                            | semantic_vocabulary::InvocationSite::InvokeNoNormal(id)
                            | semantic_vocabulary::InvocationSite::Cleanup { edge: id, .. } => {
                                terminal_psi::CallSite::Edge(id)
                            }
                        };
                        if call.inputs.required_contract.is_none()
                            && let Ok(pos) = staged[index]
                                .forwarded_calls
                                .binary_search_by_key(&site, |forwarded| forwarded.site)
                            && staged[index].forwarded_calls[pos].callee == call.inputs.callee
                        {
                            let bindings = &staged[index].forwarded_calls[pos].bindings;
                            let callee_idx = staged_owners
                                .binary_search(&call.inputs.callee)
                                .map_err(|_| (owner, "forwarded callee lost its closed row"))?;
                            substitute_forwarded_ops(callee_idx, bindings, &mut next_ops)?;
                        } else {
                            let header = closure
                                .module
                                .invocation_machine_contract(
                                    call.inputs.callee,
                                    call.inputs.required_contract,
                                )
                                .ok_or((owner, "fixed call has no public operational contract"))?;
                            let crashes =
                                terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                            fixed_ops[0] |= header.published_may_suspend;
                            fixed_ops[1] |= header.published_may_block;
                            fixed_ops[2] |= crashes[0];
                            fixed_ops[3] |= crashes[1];
                            fixed_ops[4] |= invocation_may_diverge(
                                call.inputs.callee,
                                call.inputs.required_contract,
                                header,
                            );
                        }
                    }
                }
                for formation in &machine.call_formations {
                    let Some(callee) = formation.tail_callee else {
                        continue;
                    };
                    if let Ok(pos) = staged[index]
                        .forwarded_calls
                        .binary_search_by_key(&formation.site, |forwarded| forwarded.site)
                        && staged[index].forwarded_calls[pos].callee == callee
                    {
                        let bindings = &staged[index].forwarded_calls[pos].bindings;
                        let callee_idx = staged_owners
                            .binary_search(&callee)
                            .map_err(|_| (owner, "forwarded tail callee lost its closed row"))?;
                        substitute_forwarded_ops(callee_idx, bindings, &mut next_ops)?;
                    } else {
                        let header = closure
                            .module
                            .machine(callee)
                            .ok_or((owner, "tail call has no public operational contract"))?;
                        let crashes =
                            terminal_semantics::static_reach::crash_flags(&header.crash_routes);
                        fixed_ops[0] |= header.published_may_suspend;
                        fixed_ops[1] |= header.published_may_block;
                        fixed_ops[2] |= crashes[0];
                        fixed_ops[3] |= crashes[1];
                        if callee != owner {
                            fixed_ops[4] |= invocation_may_diverge(callee, None, &header.contract);
                        }
                    }
                }
                for call in machine.boundary_invocations() {
                    let header = closure
                        .module
                        .execution
                        .callables
                        .boundary_envelope(call.boundary)
                        .ok_or((owner, "boundary call has no public operational contract"))?;
                    let boundary = closure
                        .module
                        .boundary_machine(call.boundary)
                        .ok_or((owner, "boundary call has no public contract"))?;
                    let crashes =
                        terminal_semantics::static_reach::crash_flags(&boundary.crash_routes);
                    fixed_ops[0] |= header.suspends;
                    fixed_ops[1] |= header.blocks;
                    fixed_ops[2] |= crashes[0];
                    fixed_ops[3] |= crashes[1];
                    fixed_ops[4] |= !matches!(
                        header.termination,
                        terminal_psi::TerminalCallableTermination::Terminates { .. }
                    );
                }
                for call in machine.callable_invocations() {
                    let contract = closure
                        .module
                        .execution
                        .callables
                        .contract(call.inputs.contract)
                        .ok_or((owner, "runtime call has no public operational contract"))?;
                    let crashes =
                        terminal_semantics::static_reach::crash_flags(&contract.proof.crash_routes);
                    fixed_ops[0] |= contract.envelope.suspends;
                    fixed_ops[1] |= contract.envelope.blocks;
                    fixed_ops[2] |= crashes[0];
                    fixed_ops[3] |= crashes[1];
                    fixed_ops[4] |= !matches!(
                        contract.envelope.termination,
                        terminal_psi::TerminalCallableTermination::Terminates { .. }
                    );
                }
                let declared_crashes = machine
                    .contract
                    .declared_crash_routes
                    .as_deref()
                    .map(terminal_semantics::static_reach::crash_flags);
                let published_crashes =
                    terminal_semantics::static_reach::crash_flags(&machine.crash_routes);
                let published = [
                    machine.published_may_suspend,
                    machine.published_may_block,
                    published_crashes[0],
                    published_crashes[1],
                    !staged[index].authored_terminates,
                ];
                for axis in 0..5 {
                    if (axis == 2 || axis == 3)
                        && declared_crashes.is_some_and(|declared| !declared[axis - 2])
                    {
                        next_ops[axis] = false.into();
                    } else if axis == 4 && !staged[index].authored_terminates {
                        next_ops[4] = true.into();
                    } else if fixed_ops[axis]
                        || (axis < 4
                            && apply_conservative
                            && !next_ops[axis].possible()
                            && published[axis])
                    {
                        next_ops[axis] = true.into();
                    } else {
                        next_ops[axis].normalize();
                    }
                }
                if staged[index].reach != next_reach {
                    staged[index].reach = next_reach;
                    changed = true;
                }
                if staged[index].operational != next_ops {
                    staged[index].operational = next_ops;
                    changed = true;
                }
                let mut next_write_frame = direct_write_frames[index].term.clone();
                if next_write_frame.is_some() {
                    for site in &direct_write_frames[index].forwarded {
                        let Ok(callee_idx) = staged_owners.binary_search(&site.callee) else {
                            next_write_frame = None;
                            break;
                        };
                        let substituted = terminal_psi::substitute_write_frame_dependency(
                            &staged[callee_idx].write_frame,
                            |callee_formal| {
                                site.arg_targets
                                    .get(callee_formal as usize)
                                    .map_or(&[][..], Vec::as_slice)
                            },
                            |callee_binder| {
                                if let Ok(pos) = site
                                    .bindings
                                    .binary_search_by_key(&callee_binder, |(c, _)| *c)
                                {
                                    Ok(Ok(site.bindings[pos].1))
                                } else {
                                    let Some(ClosedReachParameter::Machine(binding)) =
                                        staged[callee_idx].telescope.get(callee_binder as usize)
                                    else {
                                        return Err(
                                            "forwarded write-frame dependency is outside callee telescope",
                                        );
                                    };
                                    Ok(Err(binding.selected_writes.as_deref()))
                                }
                            },
                            64,
                        )
                        .map_err(|reason| (owner, reason))?;
                        terminal_psi::join_write_frame_dependency(
                            &mut next_write_frame,
                            &substituted,
                        );
                    }
                }
                if staged[index].write_frame != next_write_frame {
                    staged[index].write_frame = next_write_frame;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Ok(())
    };
    propagate_closed(&mut staged, false)?;
    propagate_closed(&mut staged, true)?;

    for entry in staged {
        let owner = entry.owner;
        let result = (|| {
            let [
                suspension_dependency,
                blocking_dependency,
                trap_dependency,
                abort_dependency,
                termination_dependency,
            ] = entry.operational;
            let crash_dependencies = [trap_dependency, abort_dependency];
            let reach_dependency = entry.reach;
            let mut write_frame_dependency = entry.write_frame;
            let mut parameter_kinds = entry.parameter_kinds;
            let mut telescope = entry.telescope;
            let derived = reach_dependency.evaluate(|position| {
                let Some(ClosedReachParameter::Machine(binding)) = telescope.get(position as usize)
                else {
                    return Err("a static reach dependency is not a machine binder");
                };
                Ok(binding.selected_reach.as_slice())
            })?;
            let derived_writes = terminal_psi::evaluate_write_frame_dependency(
                &write_frame_dependency,
                |position| {
                    let Some(ClosedReachParameter::Machine(binding)) =
                        telescope.get(position as usize)
                    else {
                        return Err("a static write-frame dependency is not a machine binder");
                    };
                    Ok(binding.selected_writes.as_deref())
                },
            )?;
            let template_commitment = {
                let machine = closure
                    .module
                    .machine(owner)
                    .ok_or("a prepared application has no exact emitted owner")?;
                if derived_writes != machine.contract.published_writes {
                    // Polymorphic schema callbacks with differing type instantiations
                    // or opaque selected frames widen the generic dependency to ceiling.
                    if derived_writes.is_none() {
                        write_frame_dependency = None;
                    } else {
                        return Err(
                            "static callback write-frame dependency differs from the checked machine's published write frame",
                        );
                    }
                }
                let service_identity = |id| {
                    let services = &closure.module.interfaces.services;
                    let position = services
                        .binary_search_by_key(&id, |service| service.id)
                        .ok()?;
                    closure.module.identities.text(services[position].identity)
                };
                terminal_psi::closed_reach_template_commitment(
                    entry.template_base_commitment,
                    &telescope,
                    &suspension_dependency,
                    &blocking_dependency,
                    &crash_dependencies,
                    &termination_dependency,
                    &write_frame_dependency,
                    service_identity,
                    |formal, fields| {
                        terminal_semantics::borrowed_storage::portable_write_path(
                            &closure.module,
                            &machine.contract,
                            formal,
                            fields,
                        )
                    },
                )?
            };
            let machine = closure
                .module
                .machines
                .iter_mut()
                .find(|machine| machine.id == owner)
                .ok_or("a prepared application has no exact emitted owner")?;
            if derived != machine.published_service_ceiling {
                return Err(
                    "static callback reach differs from the checked machine's published reach",
                );
            }
            let specialization = machine
                .declaration
                .as_mut()
                .and_then(|declaration| declaration.specialization.as_mut())
                .ok_or("a prepared application has no checked declaration")?;
            let capture = entry.enclosing_capture.then(|| {
                let template_identity = specialization.template_callable;
                // The map supplied all the bindings. The owned method has
                // no separate static arguments at this call.
                specialization.capture = Some(CheckedMachineCapture {
                    template_identity,
                    template_commitment,
                    specialization_commitment: specialization.commitment,
                });
                ClosedReachCapture {
                    template_identity,
                    template_base_commitment: entry.template_base_commitment,
                    template_commitment,
                    suspension_dependency: suspension_dependency.clone(),
                    blocking_dependency: blocking_dependency.clone(),
                    crash_dependencies: crash_dependencies.clone(),
                    termination_dependency: termination_dependency.clone(),
                    write_frame_dependency: write_frame_dependency.clone(),
                    specialization_commitment: specialization.commitment,
                    parameter_kinds: std::mem::take(&mut parameter_kinds),
                    telescope: std::mem::take(&mut telescope),
                }
            });
            let template_identity = specialization.template_semantic_declaration;
            let specialization_commitment = specialization.commitment;
            machine.closed_reach_application = Some(ClosedReachApplication {
                template_identity,
                template_base_commitment: entry.template_base_commitment,
                template_commitment,
                suspension_dependency,
                blocking_dependency,
                crash_dependencies,
                termination_dependency,
                write_frame_dependency,
                specialization_commitment,
                parameter_kinds,
                telescope,
                capture,
                reach_dependency,
                calls: entry.calls,
                forwarded_calls: entry.forwarded_calls,
            });
            Ok(())
        })();
        result.map_err(|reason| (owner, reason))?;
    }
    Ok(())
}

struct ReachSelection {
    callee: Option<MachineId>,
    contract: [u8; 32],
    reach: Vec<semantic_vocabulary::ServiceId>,
    writes: terminal_psi::PublishedWriteFrame,
    may_suspend: bool,
    may_block: bool,
    crashes: [bool; 2],
    terminates: bool,
    schema: Option<terminal_psi::ClosedReachSchema>,
}

impl PreparedParameter {
    fn close(
        self,
        selections: &[(terminal_psi::TerminalIdentityIndex, ReachSelection)],
    ) -> Result<ClosedReachParameter, &'static str> {
        let (selected, bounds) = match self {
            Self::Ready(parameter) => return Ok(parameter),
            Self::Machine {
                selected, bounds, ..
            } => (selected, bounds),
        };
        let first = selections.partition_point(|(identity, _)| *identity < selected);
        let Some((_, callee)) = selections
            .get(first)
            .filter(|(identity, _)| *identity == selected)
        else {
            return Err("a selected static callback has no admitted executable declaration");
        };
        if selections
            .get(first + 1)
            .is_some_and(|(identity, _)| *identity == selected)
        {
            return Err("a selected static callback has multiple admitted executable declarations");
        }
        bounds.admits(
            &callee.reach,
            callee.may_suspend,
            callee.may_block,
            callee.crashes,
            callee.terminates,
        )?;
        Ok(ClosedReachParameter::Machine(
            terminal_psi::ClosedReachMachineBinding {
                nominal_requirement: None,
                requirement_parameter_kinds: Vec::new(),
                requirement_arguments: Vec::new(),
                upper_bound: bounds.reach,
                upper_bound_may_suspend: bounds.may_suspend,
                upper_bound_may_block: bounds.may_block,
                upper_bound_crashes: bounds.crashes,
                upper_bound_terminates: bounds.terminates,
                selected_may_suspend: callee.may_suspend,
                selected_may_block: callee.may_block,
                selected_crashes: callee.crashes,
                selected_terminates: callee.terminates,
                selected_identity: selected,
                selected_contract_commitment: callee.contract,
                selected_reach: callee.reach.clone(),
                selected_writes: callee.writes.clone(),
                callee: callee.callee,
                schema: callee.schema.clone(),
            },
        ))
    }
}

/// Rigid and finite check forms share the same template owner. Commit the
/// complete ordered contract roster so no representative can hide a form.
fn template_commitment(
    generic: &terminal_check_tables::compilation::GenericForms,
) -> Result<Option<[u8; 32]>, &'static str> {
    let Ok(forms) = &generic.forms else {
        return Ok(None);
    };
    template_commitment_for(generic.template, forms.iter())
}

pub(crate) fn template_commitment_for<'form>(
    template: SymbolHandle,
    forms: impl ExactSizeIterator<Item = &'form Elaboration>,
) -> Result<Option<[u8; 32]>, &'static str> {
    use terminal_psi::TargetMachineCallable;
    if forms.len() == 0 {
        return Err("a specialization's template has no check form");
    }
    let mut digest =
        DomainDigestEncoder::new(b"omega.lowered-machine-template-contract-forms.v1\0");
    digest.len(forms.len());
    for form in forms {
        let Some(TargetMachineCallable::Machine(entry)) = form.module.entry else {
            return Err("a specialization's template check form has no machine entry");
        };
        if form.machines.get(entry) != Some(&template) {
            return Err("a specialization's template check form belongs to another declaration");
        }
        // Report why the form declared no contract, when it recorded one.
        let declaration = form
            .module
            .machine(entry)
            .and_then(|machine| machine.declaration.as_ref())
            .or_else(|| {
                form.generic_callable_declarations
                    .binary_search_by_key(&entry, |row| row.machine)
                    .ok()
                    .map(|position| &form.generic_callable_declarations[position].declaration)
            })
            .ok_or_else(|| {
                form.undeclared
                    .iter()
                    .find(|(machine, _)| *machine == entry)
                    .map_or(
                        "a specialization's template check form has no exact contract",
                        |(_, reason)| *reason,
                    )
            })?;
        digest.raw(&declaration.contract);
    }
    Ok(Some(digest.finish()))
}

use crate::source_state::service_declarations::service_declaration_commitment;

/// A bodyless trait method retains its actual nominal owner and signature.
/// There is no executable state to invent: the owning trait and requirement
/// occupy the existing owner/entry coordinates of the declaration record.
/// Provider checking and host installation still establish execution supply.
pub(crate) fn boundary(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    use language_core::sealed_intrinsics::SealedIntrinsic;
    use terminal_psi::CheckedBoundaryExecution;

    let intrinsic = match execution {
        CheckedBoundaryExecution::EmptyRunRelease => Some(SealedIntrinsic::EmptyRunRelease),
        CheckedBoundaryExecution::RunPartition(operation) => {
            Some(SealedIntrinsic::CompilerPrimitive(
                language_core::sealed_intrinsics::CompilerPrimitive::RunPartition(operation),
            ))
        }
        CheckedBoundaryExecution::LayoutTargetFacts => Some(SealedIntrinsic::LayoutTargetFacts),
        CheckedBoundaryExecution::OwnedActivation(operation) => {
            Some(SealedIntrinsic::OwnedActivation(operation))
        }
        CheckedBoundaryExecution::StaticInterruptInstall => Some(SealedIntrinsic::StaticInterrupt(
            language_core::static_interrupts::StaticInterruptOperation::Install,
        )),
        CheckedBoundaryExecution::StaticInterruptContext => Some(SealedIntrinsic::StaticInterrupt(
            language_core::static_interrupts::StaticInterruptOperation::Context,
        )),
        CheckedBoundaryExecution::StaticInterruptBeginCompletion => {
            Some(SealedIntrinsic::StaticInterrupt(
                language_core::static_interrupts::StaticInterruptOperation::BeginCompletion,
            ))
        }
        CheckedBoundaryExecution::StaticInterruptFinishCompletion => {
            Some(SealedIntrinsic::StaticInterrupt(
                language_core::static_interrupts::StaticInterruptOperation::FinishCompletion,
            ))
        }
        CheckedBoundaryExecution::NumericPrimitive => {
            Some(SealedIntrinsic::FloatOperationRequirement)
        }
        _ => None,
    };
    if let Some(intrinsic) = intrinsic {
        if typed.sealed_callable(symbol) != Some(intrinsic) {
            return Err(Diagnostic::error(
                "primitive publisher lost its exact catalog declaration",
            ));
        }
        return top_level_boundary(
            typed, symbol, header, execution, signature, published, None, identities,
        );
    }
    if matches!(
        execution,
        terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
    ) {
        return primitive_boundary(
            typed, symbol, header, execution, signature, published, identities,
        );
    }
    let (owner, requirement) = typed
        .trait_machine_signature(symbol)
        .filter(|(owner, requirement)| owner.is_boundary && requirement.symbol == symbol)
        .ok_or_else(|| {
            Diagnostic::error("boundary declaration has no exact owning trait and requirement")
        })?;
    if !owner.type_parameters.is_empty()
        || !owner.lifetime_parameters.is_empty()
        || !requirement.type_parameters.is_empty()
    {
        return Err(Diagnostic::error(
            "boundary declaration needs its complete applied telescope",
        ));
    }
    if signature.declared_crash_routes().is_none() {
        return Err(Diagnostic::error(
            "boundary declaration has no published crash ceiling",
        ));
    }
    let sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|_| Diagnostic::error("a boundary toolchain source has no exact identity"))?;
    let service_declaration = service_declaration_commitment(typed, owner)?;
    let (owner, source, method_arguments) = trait_requirement(
        typed,
        &sources,
        requirement,
        signature,
        published,
        identities,
    )
    .map_err(Diagnostic::error)?;
    Ok((
        owner,
        terminal_psi::CheckedBoundaryCallable {
            service_declaration,
            source,
            execution: terminal_psi::CheckedBoundaryExecution::Provider,
            method_arguments,
        },
    ))
}

// A primitive has a source declaration and a contract, but no source body.
// State its actual machine identities without constructing a fictitious machine.
fn primitive_boundary(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    let machine = typed
        .machine_by_symbol(symbol)
        .ok_or_else(|| Diagnostic::error("primitive has no machine declaration"))?;
    let terminal_psi::CheckedBoundaryExecution::HostedPrimitive { operation, .. } = execution
    else {
        return Err(Diagnostic::error(
            "primitive publisher has no exact hosted operation",
        ));
    };
    if typed.symbols.sealed_intrinsic(symbol)
        != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedPrimitive(operation))
    {
        return Err(Diagnostic::error(
            "primitive publisher lost its exact catalog custody",
        ));
    }
    let mut requirements = typed
        .machine_trait_conformances(machine)
        .iter()
        .map(|edge| {
            crate::source_state::machine::resolve_satisfied_declaration(typed, machine, edge)
        });
    let requirement = requirements
        .next()
        .flatten()
        .ok_or_else(|| Diagnostic::error("primitive has no exact satisfied requirement"))?;
    if requirements.next().is_some() {
        return Err(Diagnostic::error(
            "primitive has multiple satisfied requirements",
        ));
    }
    let (service, declared) = typed
        .trait_machine_signature(requirement.symbol())
        .filter(|(owner, required)| owner.is_boundary && required.symbol == requirement.symbol())
        .ok_or_else(|| Diagnostic::error("primitive requirement has no exact declaring service"))?;
    if typed
        .symbols
        .sealed_member_intrinsic(service.symbol, declared.name.as_str())
        != Some(language_core::sealed_intrinsics::SealedIntrinsic::HostedRequirement(operation))
    {
        return Err(Diagnostic::error(
            "primitive operation differs from its declared service requirement",
        ));
    }
    let service_declaration = service_declaration_commitment(typed, service)?;
    top_level_boundary(
        typed,
        symbol,
        header,
        execution,
        signature,
        published,
        Some(service_declaration),
        identities,
    )
}

/// Publish source callable metadata for hosted and numeric primitives here.
fn top_level_boundary(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    header: &BoundaryDeclarationSource,
    execution: terminal_psi::CheckedBoundaryExecution,
    signature: &Signature,
    published: Published<'_>,
    service_declaration: Option<[u8; 32]>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        terminal_psi::CheckedBoundaryCallable,
    ),
    Diagnostic,
> {
    // Named operators have their own declaration, not an executable entry.
    // Read that actual source form before sharing the metadata publication.
    let (entry, formals, return_type, callable, operational) = if let Some(machine) =
        typed.machine_by_symbol(symbol)
    {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err(Diagnostic::error("primitive has no exact entry state"));
        };
        let callable = typed
            .machine_callable_identity_text(machine)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| Diagnostic::error("primitive has no callable identity"))?;
        (
            state.symbol,
            typed.state_parameters(state),
            state.return_type,
            callable,
            [machine.suspends, machine.blocks],
        )
    } else {
        if execution != terminal_psi::CheckedBoundaryExecution::NumericPrimitive {
            return Err(Diagnostic::error("primitive has no machine declaration"));
        }
        let requirement = crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(typed, symbol)
                .filter(|requirement| requirement.kind == crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirementKind::Operator)
                .ok_or_else(|| Diagnostic::error("primitive has no exact operator declaration"))?;
        (
            requirement.symbol,
            requirement.parameters,
            requirement.return_type,
            requirement.requirement_identity,
            [false; 2],
        )
    };
    let sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|_| Diagnostic::error("primitive source has no exact identity"))?;
    let owner = NominalDeclarationIdentity::new(
        nominal(typed, &sources, symbol, identities).map_err(Diagnostic::error)?,
    );
    // An activation or interrupt context view transports loans between its inputs
    // and result. Publish their region ordinals and the exact callable selected.
    let (parameter_types, result_type) = if matches!(
        execution,
        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
            | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
    ) {
        (header.parameter_types.clone(), header.result_type.clone())
    } else {
        let type_text = |reference| {
            typed
                .type_identity_text(typed.package_qualified_type_identity(reference))
                .filter(|text| !text.is_empty())
                .ok_or_else(|| Diagnostic::error("primitive signature type has no identity"))
        };
        let parameters = formals
            .iter()
            .map(|formal| type_text(formal.type_reference))
            .collect::<Result<Vec<_>, _>>()?;
        (parameters, type_text(return_type)?)
    };
    let contract = declaration_contract_commitment(
        typed,
        &sources,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &signature.requires,
        signature.ensures.iter(),
        signature
            .declared_crash_routes()
            .ok_or_else(|| Diagnostic::error("primitive has no crash ceiling"))?,
        signature,
        published,
    )
    .map_err(Diagnostic::error)?;
    let specialization = header
        .application
        .as_ref()
        .map(|source| source.specialization(identities));
    let method_arguments = header.method_arguments(identities);
    let source = CheckedMachineDeclaration {
        machine: owner.clone(),
        state: NominalDeclarationIdentity::new(
            nominal(typed, &sources, entry, identities).map_err(Diagnostic::error)?,
        ),
        semantic_declaration: semantic_identity(typed, symbol, identities)
            .map_err(Diagnostic::error)?,
        parameter_types: parameter_types
            .iter()
            .map(|text| identities.intern(text))
            .collect(),
        callable: identities.intern(&callable),
        result_type: identities.intern(&result_type),
        contract,
        published_may_suspend: operational[0],
        published_may_block: operational[1],
        specialization,
    };
    Ok((
        owner,
        terminal_psi::CheckedBoundaryCallable {
            service_declaration: service_declaration.unwrap_or(contract),
            source,
            execution,
            method_arguments,
        },
    ))
}

// A public requirement names its trait and declared member. Its source
// identity must not be borrowed from the body that happens to implement it.
pub(crate) fn trait_requirement(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    requirement: &crate::source_state::signature::StateSignature,
    signature: &Signature,
    published: Published<'_>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        NominalDeclarationIdentity,
        CheckedMachineDeclaration,
        Vec<terminal_psi::ClosedReachArgument>,
    ),
    &'static str,
> {
    let (owner, declared) = typed
        .trait_machine_signature(requirement.symbol)
        .filter(|(_, declared)| declared.symbol == requirement.symbol)
        .ok_or("requirement declaration has no exact owning trait and requirement")?;
    // Invocation lifetimes remain binders of this public callable, not
    // static arguments an application must close. Its callable and type
    // identities retain their relations; type/value arguments still need
    // the existing complete application before declaration publication.
    if !requirement.type_parameters.is_empty() {
        return Err("requirement declaration needs its complete applied arguments");
    }
    let owner_identity = nominal(typed, sources, owner.symbol, identities)?;
    let requirement_identity = nominal(typed, sources, declared.symbol, identities)?;
    let semantic = semantic_identity(typed, requirement.symbol, identities)?;
    let formals = typed
        .state_parameters
        .span(requirement.parameters)
        .ok_or("boundary requirement lost its complete parameter span")?;
    let scope = crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(owner);
    let (parameter_types, result_type, _) = typed
        .requirement_definition_types(&scope, requirement)
        .ok_or("boundary requirement has no complete declared signature identity")?;
    let callable = typed.trait_requirement_callable_identity_text(owner, requirement);
    if callable.is_empty() {
        return Err("boundary requirement has no canonical callable identity");
    }
    let contract = declaration_contract_commitment(
        typed,
        sources,
        identities,
        &callable,
        formals,
        &parameter_types,
        &result_type,
        &signature.requires,
        signature.ensures.iter(),
        signature.declared_crash_routes().unwrap_or_default(),
        signature,
        published,
    )?;
    let (specialization, method_arguments) =
        match typed.closed_requirement_application(requirement.symbol) {
            Some(closed) => {
                let (specialization, arguments) =
                    requirement_application(typed, sources, &closed, identities)?;
                (Some(specialization), arguments)
            }
            None => (None, Vec::new()),
        };
    let source = CheckedMachineDeclaration {
        machine: NominalDeclarationIdentity::new(owner_identity),
        state: NominalDeclarationIdentity::new(requirement_identity),
        semantic_declaration: semantic,
        parameter_types: parameter_types
            .iter()
            .map(|identity| identities.intern(identity))
            .collect(),
        callable: identities.intern(&callable),
        result_type: identities.intern(&result_type),
        contract,
        published_may_suspend: requirement.suspends,
        published_may_block: requirement.blocks,
        specialization,
    };
    Ok((
        NominalDeclarationIdentity::new(owner_identity),
        source,
        method_arguments,
    ))
}

/// What the declaration of a closed requirement states beside its own
/// identity: the requirement it was closed from, the arguments its
/// parameters were given, in parameter order, and a commitment to that
/// application. The commitment is formed as a generated machine's is
/// (`application`): the generic declaration's callable identity, then each
/// argument's kind and identity. A selected machine argument carries its
/// declaration identity and checked body contract once body headers are available.
fn requirement_application(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    closed: &crate::source_state::ClosedRequirementApplication<'_>,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<
    (
        terminal_psi::CheckedMachineSpecialization,
        Vec<terminal_psi::ClosedReachArgument>,
    ),
    &'static str,
> {
    let application = RequirementApplicationSource::read(typed, closed)?;
    // Keep the existing invocation-local owner when this is a private call.
    let semantic = match invocation_local(typed, closed.template, identities)? {
        Some(identity) => identity,
        None => identities.intern(
            &typed
                .normalized_hermetic_symbol_identity(closed.template)
                .map_err(|_| "a closed requirement's requirement has no hermetic identity")?,
        ),
    };
    let arguments = application.header_arguments(identities);
    let template = nominal(typed, sources, closed.template, identities)?;
    Ok((
        application.publish_specialization(template, semantic, identities),
        arguments,
    ))
}

fn commit_structural_guarantees(
    typed: Option<&TypedTrees>,
    sources: &[(source_text::SourceId, [u8; 32])],
    signature: &Signature,
    identities: &mut TerminalIdentityTableBuilder,
    commitment: &mut Commitment,
) -> Result<(), &'static str> {
    if !signature.content_ensures.is_empty() {
        content_contracts::commit(
            typed.ok_or("content guarantee lost its authored domain declarations")?,
            sources,
            signature,
            identities,
            commitment,
        )?;
    }
    for (tag, memberships) in [
        (&b"entry-memberships.v1"[..], &signature.membership_requires),
        (
            &b"normal-result-memberships.v1"[..],
            &signature.membership_ensures,
        ),
    ] {
        if memberships.is_empty() {
            continue;
        }
        let typed = typed.ok_or("membership contract lost its exact source declaration context")?;
        tag.hash(commitment);
        memberships.len().hash(commitment);
        for membership in memberships {
            use crate::body::RuntimeMembershipSubject;
            let identity = crate::qualifications::domain_identity(
                typed,
                sources,
                membership.domain,
                identities,
            )?;
            identities
                .text(identity)
                .ok_or("routed membership lost its canonical domain application")?
                .hash(commitment);
            match &membership.subject {
                RuntimeMembershipSubject::Scalar(subject) => {
                    0u8.hash(commitment);
                    subject.hash(commitment);
                }
                RuntimeMembershipSubject::Structural {
                    root,
                    path,
                    version,
                    ..
                } => {
                    1u8.hash(commitment);
                    root.hash(commitment);
                    path.hash(commitment);
                    version.hash(commitment);
                }
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn declaration_contract_commitment<'a>(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    identities: &mut TerminalIdentityTableBuilder,
    callable: &str,
    formals: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    parameter_types: &[String],
    result_type: &str,
    requires: &[semantic_vocabulary::Proposition],
    ensures: impl IntoIterator<Item = &'a semantic_vocabulary::Proposition>,
    crash_routes: &[terminal_psi::CrashRouteBucket],
    signature: &Signature,
    published: Published<'_>,
) -> Result<[u8; 32], &'static str> {
    let mut commitment = Commitment(DomainDigestEncoder::new(COMMITMENT_DOMAIN));
    callable.hash(&mut commitment);
    for (formal, type_text) in formals.iter().zip(parameter_types) {
        (
            formal.is_mutable,
            formal.is_const,
            formal.relevance,
            type_text,
        )
            .hash(&mut commitment);
    }
    result_type.hash(&mut commitment);
    requires.hash(&mut commitment);
    for proposition in ensures {
        proposition.hash(&mut commitment);
    }
    commit_structural_guarantees(Some(typed), sources, signature, identities, &mut commitment)?;
    crash_routes.hash(&mut commitment);
    // A caller relies on the promise, never on how it is discharged:
    // termination.md, "Ranking subjects, view, rank range, cyclic-component
    // mapping, and proof certificate remain private. Changing a valid
    // witness revalidates the provider and its proof cache, not
    // caller/requirement identity". So a witness commits as its promise.
    signature.termination.hash(&mut commitment);
    // Open requirements and explicit empty promises must not share identity.
    (
        matches!(signature.reaches, crate::Ceiling::Authored(_)),
        matches!(signature.invokes, crate::Ceiling::Authored(_)),
        signature.declared_crash_routes().is_some(),
    )
        .hash(&mut commitment);
    // The published service reach is part of what a caller relies on. An
    // empty row adds nothing, so a contract with no reach commits as it
    // did before reach was read; a nonempty one is hashed with its length.
    if !published.reach.is_empty() {
        published.reach.hash(&mut commitment);
    }
    // So are the published synchronous entries. The axis is hashed before
    // the row, so `invokes A` never commits as `reaches A`.
    if !published.entries.is_empty() {
        ("synchronous entries", published.entries).hash(&mut commitment);
    }
    published.operational.hash(&mut commitment);
    Ok(commitment.0.finish())
}

/// The identities of the rows a declaration publishes on the two ceiling
/// axes, in row order.
#[derive(Clone, Copy)]
pub(crate) struct Published<'a> {
    pub reach: &'a [&'a str],
    pub entries: &'a [&'a str],
    pub operational: [bool; 2],
}

/// Reuse the declaration owner's existing scoped identity for application
/// constituents too; portable publication still requires a hermetic owner.
pub(crate) fn semantic_identity(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    if let Some(identity) = invocation_local(typed, symbol, identities)? {
        return Ok(identity);
    }
    let identity = typed
        .normalized_hermetic_symbol_identity(symbol)
        .map_err(|_| "the declaration has no hermetic identity")?;
    Ok(identities.intern(&identity))
}

/// The exact-owner identity of `symbol`: its package's, or its toolchain
/// source's. A declaration neither owns has no portable identity.
pub(crate) fn nominal(
    typed: &TypedTrees,
    sources: &[(source_text::SourceId, [u8; 32])],
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<terminal_psi::TerminalIdentityIndex, &'static str> {
    if let Some(identity) = invocation_local(typed, symbol, identities)? {
        return Ok(identity);
    }
    let text = typed
        .exact_owner_nominal_identity(symbol, sources)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|text| !text.is_empty())
        .ok_or("the declaration has no exact package or toolchain owner")?;
    Ok(identities.intern(&text))
}

/// Anonymous source and generated invocation declarations belong to this one
/// activation. A generated call over concrete arguments must not acquire a
/// portable identity from its temporary name. Its exact retained derivation
/// must still end at a captured source token before local identity is minted.
pub(super) fn invocation_local(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<Option<terminal_psi::TerminalIdentityIndex>, &'static str> {
    if !symbol.is_valid() || !identities.is_invocation_scoped() {
        return Ok(None);
    }
    if !typed.symbols.symbols().nodes().is_valid(symbol) {
        return Err("an invocation declaration is foreign to its retained symbols");
    }
    // An implicit source entry has no name token of its own. Its lexical
    // owner's retained source still gives it an ordinary nominal identity;
    // only an actual generated declaration requires a derivation chain.
    if typed.symbols.get(symbol).generated_from.is_valid() {
        let mut origin = symbol;
        loop {
            let declaration = typed.symbols.get(origin);
            // Generated initial states can derive from an authored implicit
            // state, whose retained token belongs to its lexical machine.
            // The first link remains the mandatory generated_from edge;
            // subsequent lexical ancestry uses the same provenance owner as
            // ordinary implicit source entries.
            let previous = if declaration.generated_from.is_valid() {
                declaration.generated_from
            } else {
                declaration.parent
            };
            if !previous.is_valid() {
                return Err("a generated invocation declaration has no derivation origin");
            }
            if !typed.symbols.symbols().nodes().is_valid(previous) {
                return Err("a generated invocation declaration has a foreign derivation origin");
            }
            if previous.arena_index() >= origin.arena_index() {
                return Err(
                    "a generated invocation declaration has a nonpreceding derivation origin",
                );
            }
            origin = previous;
            let Some(span) = typed.symbols.symbol_source_span(origin) else {
                continue;
            };
            let source = typed
                .symbols
                .source_file(span)
                .ok_or("a generated invocation declaration names a foreign source")?;
            if span.span.start >= span.span.end
                || source.source.get(span.span.start..span.span.end).is_none()
            {
                return Err("a generated invocation declaration has an invalid source token");
            }
            break;
        }
    } else {
        let span = typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .ok_or("an invocation declaration has no retained source provenance")?;
        let source = typed
            .symbols
            .source_file(span)
            .ok_or("an invocation declaration names a foreign source")?;
        if span.span.start >= span.span.end
            || source.source.get(span.span.start..span.span.end).is_none()
        {
            return Err("an invocation declaration has an invalid source token");
        }
        if typed.symbols.symbol_package_identity(symbol).is_some()
            || typed.symbols.symbol_source_origin(symbol)
                != Some(source_admission::SourceOrigin::User)
        {
            return Ok(None);
        }
    }
    identities
        .intern_invocation_local(&format!(
            "invocation-declaration({}:{})",
            symbol.arena_index(),
            symbol.generation()
        ))
        .map(Some)
}

/// A bodyless requirement keeps the declaration identities and formal types the
/// reader resolved. Publication only adds the lowered public contract digest.
#[derive(Debug, Clone, Default)]
pub(crate) struct BoundaryDeclarationSource {
    pub callable: String,
    machine: String,
    state: String,
    semantic: String,
    parameter_types: Vec<String>,
    parameter_modes: Vec<(bool, bool, language_core::BindingRelevance)>,
    result_type: String,
    may_suspend: bool,
    may_block: bool,
    application: Option<BoundaryApplicationSource>,
}

impl BoundaryDeclarationSource {
    pub(crate) fn empty() -> Self {
        Self::default()
    }
}

#[derive(Debug, Clone)]
struct BoundaryApplicationSource {
    template: String,
    entry: String,
    semantic: String,
    application: RequirementApplicationSource,
}

impl BoundaryApplicationSource {
    fn specialization(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> terminal_psi::CheckedMachineSpecialization {
        let template = identities.intern(&self.template);
        let semantic = identities.intern(&self.semantic);
        let mut closed = self
            .application
            .publish_specialization(template, semantic, identities);
        closed.template_entry = NominalDeclarationIdentity::new(identities.intern(&self.entry));
        closed
    }
}

impl BoundaryDeclarationSource {
    pub(crate) fn method_arguments(
        &self,
        identities: &mut TerminalIdentityTableBuilder,
    ) -> Vec<terminal_psi::ClosedReachArgument> {
        self.application.as_ref().map_or_else(Vec::new, |source| {
            source.application.header_arguments(identities)
        })
    }
}

pub(crate) fn boundary_source(
    typed: &TypedTrees,
    source: SymbolHandle,
    owner: SymbolHandle,
    entry: SymbolHandle,
    signature: &crate::source_state::signature::StateSignature,
    callable: String,
) -> Result<BoundaryDeclarationSource, &'static str> {
    let sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|_| "a boundary toolchain source has no exact identity")?;
    if callable.is_empty() {
        return Err("the boundary has no callable identity");
    }
    // Normalize the whole declaration in the same scope as the service schema.
    // Computing each type alone loses the relation between borrowed inputs and results.
    let (machine, parameter_types, result_type) = if let Some(machine) =
        typed.machine_by_symbol(source)
    {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err("the machine boundary has no exact entry declaration");
        };
        if entry != state.symbol
            || signature.parameters != state.parameters
            || signature.return_type != state.return_type
        {
            return Err("the machine boundary names another entry declaration");
        }
        let (parameters, result) = typed
            .machine_definition_types(machine)
            .ok_or("the machine boundary has no complete declared signature identity")?;
        (machine.symbol, parameters, result)
    } else {
        let (declaring, requirement) = typed
            .trait_machine_signature(source)
            .ok_or("the boundary requirement has no declaring trait")?;
        if requirement.symbol != source
            || entry != requirement.symbol
            || signature.symbol != requirement.symbol
        {
            return Err("the boundary requirement has another declaring trait or member");
        }
        let scope = if declaring.symbol == owner {
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(declaring)
        } else {
            let slot = typed
                .trait_definition_by_symbol(owner)
                .filter(|trait_| trait_.is_boundary)
                .ok_or("the boundary requirement has another declaring trait or member")?;
            crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(slot)
                .declaring_scope(typed, declaring.symbol)
                .ok_or("the boundary slot does not inherit the requirement's declaring trait")?
        };
        let (parameters, result, _) = typed
            .requirement_definition_types(&scope, requirement)
            .ok_or("the boundary requirement has no complete declared signature identity")?;
        (owner, parameters, result)
    };
    let formals = typed
        .state_parameters
        .span(signature.parameters)
        .ok_or("the boundary parameter span does not resolve")?;
    let nominal_text = |symbol| {
        typed
            .exact_owner_nominal_identity(symbol, &sources)
            .and_then(|identity| typed.type_identity_text(identity))
            .filter(|identity| !identity.is_empty())
            .ok_or("the boundary declaration has no exact package or toolchain authority")
    };
    Ok(BoundaryDeclarationSource {
        callable,
        machine: nominal_text(machine)?,
        state: nominal_text(entry)?,
        semantic: {
            let base = typed
                .normalized_hermetic_symbol_identity(source)
                .map_err(|_| "the boundary has no hermetic declaration identity")?;
            if typed
                .trait_machine_signature(source)
                .is_some_and(|(declaring, _)| declaring.symbol != owner)
            {
                let slot_id = typed
                    .normalized_hermetic_symbol_identity(owner)
                    .map_err(|_| "the boundary slot has no hermetic declaration identity")?;
                format!("{slot_id}::{base}")
            } else {
                base
            }
        },
        parameter_types,
        parameter_modes: formals
            .iter()
            .map(|formal| (formal.is_mutable, formal.is_const, formal.relevance))
            .collect(),
        result_type,
        may_suspend: signature.suspends,
        may_block: signature.blocks,
        application: typed
            .closed_requirement_application(signature.symbol)
            .map(|closed| -> Result<_, &'static str> {
                Ok(BoundaryApplicationSource {
                    template: nominal_text(closed.template)?,
                    entry: nominal_text(closed.template)?,
                    semantic: typed
                        .normalized_hermetic_symbol_identity(closed.template)
                        .map_err(
                            |_| "a closed requirement's requirement has no hermetic identity",
                        )?,
                    application: RequirementApplicationSource::read(typed, &closed)?,
                })
            })
            .transpose()?,
    })
}

pub(crate) fn boundary_declaration(
    typed: Option<&TypedTrees>,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut commitment = Commitment(DomainDigestEncoder::new(COMMITMENT_DOMAIN));
    source.callable.hash(&mut commitment);
    for (mode, type_text) in source.parameter_modes.iter().zip(&source.parameter_types) {
        (mode.0, mode.1, mode.2, type_text).hash(&mut commitment);
    }
    source.result_type.hash(&mut commitment);
    proof.requires.hash(&mut commitment);
    let mut content_rows = 0;
    for clause in &proof.ensures {
        // The portable source commitment below resolves each domain and path by
        // identity; module-local projection ordinals may change on publication.
        if !signature.content_ensures.is_empty()
            && matches!(
                clause.proposition,
                semantic_vocabulary::Proposition::ContentConservation(_)
            )
        {
            content_rows += 1;
        } else {
            clause.proposition.hash(&mut commitment);
        }
    }
    if content_rows != signature.content_ensures.len() {
        return Err("boundary declaration lost an authored content guarantee");
    }
    let sources =
        if !signature.has_structural_guarantees() && signature.membership_requires.is_empty() {
            Vec::new()
        } else {
            source_admission::source_identity::toolchain_source_identities(
                typed
                    .ok_or("routed membership lost its source context")?
                    .symbols
                    .source_files(),
            )
            .map_err(|_| "routed membership lost its toolchain source identity")?
        };
    commit_structural_guarantees(typed, &sources, signature, identities, &mut commitment)?;
    proof.crash_routes.hash(&mut commitment);
    signature.termination.hash(&mut commitment);
    let specialization = source
        .application
        .as_ref()
        .map(|source| source.specialization(identities));
    Ok(CheckedMachineDeclaration {
        machine: NominalDeclarationIdentity::new(identities.intern(&source.machine)),
        state: NominalDeclarationIdentity::new(identities.intern(&source.state)),
        semantic_declaration: identities.intern(&source.semantic),
        parameter_types: source
            .parameter_types
            .iter()
            .map(|identity| identities.intern(identity))
            .collect(),
        callable: identities.intern(&source.callable),
        result_type: identities.intern(&source.result_type),
        contract: commitment.0.finish(),
        published_may_suspend: source.may_suspend,
        published_may_block: source.may_block,
        specialization,
    })
}

/// A bodyless callable commits to its complete retained operational ceiling.
/// Service identities are portable declaration identities, never module slots.
pub(crate) fn provider_declaration(
    typed: Option<&TypedTrees>,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    envelope: &terminal_psi::TerminalCallableEnvelope,
    services: &crate::publication::reach::ServiceMap,
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut declaration = boundary_declaration(typed, source, signature, proof, identities)?;
    declaration.published_may_suspend = envelope.suspends;
    declaration.published_may_block = envelope.blocks;
    let mut commitment = Commitment(DomainDigestEncoder::new(
        b"omega.lowered-boundary-contract.v1\0",
    ));
    declaration.contract.hash(&mut commitment);
    for service in &envelope.service_reach {
        services
            .identity(*service)
            .ok_or("native contract service is outside its canonical map")?
            .hash(&mut commitment);
    }
    0xffu8.hash(&mut commitment);
    for invocation in &envelope.invocations {
        match invocation {
            terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path } => {
                2u8.hash(&mut commitment);
                parameter.hash(&mut commitment);
                path.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Parameter(position) => {
                0u8.hash(&mut commitment);
                position.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Service(service) => {
                1u8.hash(&mut commitment);
                services
                    .identity(*service)
                    .ok_or("native invocation is outside its canonical service map")?
                    .hash(&mut commitment);
            }
        }
    }
    envelope.suspends.hash(&mut commitment);
    envelope.blocks.hash(&mut commitment);
    match &envelope.termination {
        terminal_psi::TerminalCallableTermination::NotGuaranteed => 0u8.hash(&mut commitment),
        terminal_psi::TerminalCallableTermination::Terminates { premises } => {
            1u8.hash(&mut commitment);
            premises.len().hash(&mut commitment);
            for premise in premises {
                premise.parameter.hash(&mut commitment);
                premise.path.hash(&mut commitment);
                premise.domain.hash(&mut commitment);
            }
        }
    }
    declaration.contract = commitment.0.finish();
    Ok(declaration)
}

/// Retain the exact intrinsic source header before the publication phase.
pub(crate) fn intrinsic_boundary_source(
    typed: &TypedTrees,
    symbol: SymbolHandle,
    binders: &[(SymbolHandle, Option<Vec<semantic_vocabulary::ServiceId>>)],
) -> Result<BoundaryDeclarationSource, &'static str> {
    if let Some(machine) = typed.machine_by_symbol(symbol) {
        let Some([state]) = typed.machine_states(machine).as_array() else {
            return Err("intrinsic has no exact entry");
        };
        let (declaration, signature) = typed
            .bodyless_machine_signature(symbol)?
            .ok_or("intrinsic has no exact bodyless machine header")?;
        // The authored machine owns the contracts; its sole generated state
        // supplies the entry identity and runtime telescope independently.
        if declaration != machine.symbol || signature.symbol != declaration {
            return Err("intrinsic bodyless signature has another contract declaration");
        }
        let mut header = boundary_source(
            typed,
            symbol,
            symbol,
            state.symbol,
            &signature,
            typed
                .machine_callable_identity_text(machine)
                .ok_or("intrinsic has no callable identity")?,
        )?;
        if let Some(row) = typed.machine_specialization(symbol) {
            let sources = source_admission::source_identity::toolchain_source_identities(
                typed.symbols.source_files(),
            )
            .map_err(|_| "a specialized primitive lost its source revision")?;
            let mut ids = TerminalIdentityTableBuilder::default();
            let (closed, arguments) =
                application(typed, &sources, symbol, row.template, binders, &mut ids)?;
            let text = |id| {
                ids.text(id)
                    .map(str::to_owned)
                    .ok_or("a specialized primitive lost its template identity")
            };
            header.application = Some(BoundaryApplicationSource {
                template: text(closed.template.identity())?,
                entry: text(closed.template_entry.identity())?,
                semantic: text(closed.template_semantic_declaration)?,
                application: RequirementApplicationSource::primitive(
                    typed,
                    &sources,
                    symbol,
                    arguments.ok_or("a specialized primitive has no closed argument record")?,
                    text(closed.template_callable)?,
                    closed.commitment,
                )?,
            });
        }
        return Ok(header);
    }
    let intrinsic =
        crate::source_state::declarations::intrinsic_requirements::IntrinsicRequirement::by_symbol(
            typed, symbol,
        )
        .ok_or("intrinsic has no exact source declaration")?;
    let sources = source_admission::source_identity::toolchain_source_identities(
        typed.symbols.source_files(),
    )
    .map_err(|_| "intrinsic source has no exact identity")?;
    let nominal = typed
        .exact_owner_nominal_identity(symbol, &sources)
        .and_then(|id| typed.type_identity_text(id))
        .ok_or("intrinsic declaration has no exact owner")?;
    let type_text = |reference| {
        typed
            .type_identity_text(typed.package_qualified_type_identity(reference))
            .filter(|text| !text.is_empty())
            .ok_or("intrinsic type has no exact identity")
    };
    Ok(BoundaryDeclarationSource {
        callable: intrinsic.requirement_identity,
        machine: nominal.clone(),
        state: nominal,
        semantic: typed
            .normalized_hermetic_symbol_identity(symbol)
            .map_err(|_| "intrinsic has no hermetic identity")?,
        parameter_types: intrinsic
            .parameters
            .iter()
            .map(|formal| type_text(formal.type_reference))
            .collect::<Result<Vec<_>, _>>()?,
        parameter_modes: intrinsic
            .parameters
            .iter()
            .map(|formal| (formal.is_mutable, formal.is_const, formal.relevance))
            .collect(),
        result_type: type_text(intrinsic.return_type)?,
        may_suspend: false,
        may_block: false,
        application: None,
    })
}

#[cfg(test)]
mod crash_bound_tests {
    use super::{CallbackBounds, PreparedParameter, ReachSelection};
    use semantic_vocabulary::MachineId;
    use terminal_psi::{ClosedReachParameter, TerminalIdentityIndex};

    /// effects.md: "`crashes none` admits only crash-free selections". The
    /// callee's published routes include inferred ones, so a private body
    /// with no `crashes` clause that can trap is refused too. Without the
    /// bound, the binder defers to whatever the selection publishes.
    fn close(
        bounds: [bool; 2],
        crashes: [bool; 2],
        bound_terminates: bool,
        selected_terminates: bool,
    ) -> Result<ClosedReachParameter, &'static str> {
        let selected = TerminalIdentityIndex(5);
        PreparedParameter::Machine {
            selected,
            template: None,
            bounds: CallbackBounds {
                reach: None,
                may_suspend: false,
                may_block: false,
                crashes: bounds,
                terminates: bound_terminates,
            },
        }
        .close(&[(
            selected,
            ReachSelection {
                callee: Some(MachineId::new(2).unwrap()),
                contract: [1; 32],
                reach: Vec::new(),
                may_suspend: false,
                may_block: false,
                crashes,
                terminates: selected_terminates,
                writes: Some(Vec::new()),
                schema: None,
            },
        )])
    }

    #[test]
    fn a_crashes_none_binder_refuses_a_callee_with_a_crash_route() {
        assert_eq!(
            close([false, false], [true, false], false, false).unwrap_err(),
            "a selected static callback exceeds its crash bound"
        );
        assert_eq!(
            close([true, false], [false, true], false, false).unwrap_err(),
            "a selected static callback exceeds its crash bound"
        );
        assert_eq!(
            close([true, true], [false, false], true, false).unwrap_err(),
            "a selected static callback omits `terminates`, and its binder promises termination"
        );
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([false, false], [false, false], false, false)
        else {
            panic!("a crash-free callee satisfies `crashes none`");
        };
        assert_eq!(binding.upper_bound_crashes, [false, false]);
        assert_eq!(binding.selected_crashes, [false, false]);
        let Ok(ClosedReachParameter::Machine(binding)) =
            close([true, true], [true, false], false, true)
        else {
            panic!("an omitted crash bound defers to the selected callee");
        };
        assert_eq!(binding.upper_bound_crashes, [true, true]);
        assert_eq!(binding.selected_crashes, [true, false]);
        assert!(!binding.upper_bound_terminates && binding.selected_terminates);
    }
}
