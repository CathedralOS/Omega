//! A call such as `relay::<u8>(3u8, 4)` reaches typed preparation naming the
//! generic machine `relay` and carrying `u8` only as written. This pass
//! pairs each static argument with the parameter it is for, and where the
//! arguments are closed it generates the machine the application selects,
//! `relay` with `u8` in place of `T`, and points the call at it.
//!
//! generics.md, "Closed applications and canonical identity": "Substitution
//! is declaration-identity based throughout bodies, contracts, field types,
//! and nested applications." A static argument is therefore bound to its
//! parameter's symbol and replaces that symbol wherever the copied
//! declaration names it; no spelling is compared. One application makes one
//! machine: a second call at the same arguments enters the first call's
//! machine. A generated body is read like any other, so the applications it
//! holds are served in turn (`forward<T>` inside `relay` becomes
//! `forward<u8>` inside `relay` at `u8`).
//!
//! Before copying a body, a selected callable must satisfy its published
//! binder. The lowered-form checker then judges the generic body under that
//! binder and checks the generated calls at the selected declarations.
//!
//! An application this pass does not serve keeps the call as typing left it
//! and records a deferred refusal on the machine holding the call, so only a
//! program that demands that machine is refused. Served today: type
//! parameters given plain named types, implementation parameters given
//! plain named implementations, structural callable parameters given exact
//! named machines, and value parameters given one integer literal or
//! `true`/`false`, on single-state checked bodies with their lexical children
//! ([`copy::template`]). Each child has no independent static telescope. It retains
//! the original enclosing application without capturing runtime values.
//!
//! A value parameter (`value<const Units: u64>`) is bound like the others
//! and is replaced by its literal, landed in the parameter's type, wherever
//! the copied declaration names it. generics.md, "Value binders and const
//! requirements": the value "must be statically known within the compiled
//! specialization". Only a closed scalar is read here: an integer literal,
//! `true` or `false`. Typing has already replaced a calculation over
//! literals, `(8u64 + 9u64)`, by the literal of its value
//! (`crate::source_state::const_integer::closed_literal`); an argument that a machine
//! would have to compute is unserved.
//! Where the parameter is the width of an integer, `u<N>`, the copied type
//! becomes the builtin integer of that width ([`substitution::substitute_widths`]).
//!
//! An implementation parameter (`advance<Selected satisfies Step>`) is bound
//! like a type parameter and differs only in what replaces it. conformances.md,
//! "Implementations are operation records": an implementation is a value
//! holding one selected operation per requirement. generics.md, "Static
//! calls": "Each invocation of a static callable argument becomes a direct
//! selected call after specialization." So in the generated machine a call
//! through the parameter, `Selected::apply(start)`, enters the machine the
//! implementation selected for `apply`, and records which requirement it was
//! written against ([`requirements::Selection`]).
//!
//! Module layout:
//! - [`sites`]: call-site discovery and target inspection.
//! - [`application`]: call-site dispatch, application closing, and nested receipts.
//! - [`requirements`]: requirement-application and callable-parameter binding.
//! - [`copy`]: template validation, fresh symbol allocation, and body copying.
//! - [`substitution`]: width, value, const-expression, record-receiver, and argument substitution.
//! - [`callable_binder`], [`installed_interrupts`], [`named_conformances`], [`propositions`],
//!   [`provider_methods`], [`quotients`], [`reflected_fields`], [`type_expressions`]:
//!   specialized pass helpers for each construct kind.

use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::references::StaticArgumentCall;
use diagnostics::{Diagnostic, PreparationRefusalKind};
use source_text::SourceSpan;
use symbols::SymbolHandle;
use typed_trees::data_applications;
use typed_trees::static_operand_binding::{Identity, Served, Stop, unserved};

#[path = "applications/application.rs"]
mod application;
#[path = "conformances/applied_conformances.rs"]
mod applied_conformances;
#[path = "conformances/callable_binder.rs"]
mod callable_binder;
#[path = "applications/copy.rs"]
mod copy;
mod finite_families;
mod installed_interrupts;
#[path = "conformances/named_conformances.rs"]
mod named_conformances;
mod propositions;
#[path = "conformances/provider_methods.rs"]
mod provider_methods;
mod quotients;
#[path = "reflected_fields/reflected_fields.rs"]
mod reflected_fields;
#[path = "conformances/requirements.rs"]
mod requirements;
#[path = "applications/sites.rs"]
mod sites;
#[path = "applications/substitution.rs"]
mod substitution;
#[path = "applications/type_expressions.rs"]
mod type_expressions;

use application::{serve, specialize_application};
use sites::{Site, call_sites, clause_sites};

#[cfg(test)]
fn prepare(program: &mut TypedTrees) -> Result<(), Vec<Diagnostic>> {
    prepare_selected(program, &[]).map(|_| ())
}

pub(crate) fn prepare_selected(
    program: &mut TypedTrees,
    selected: &[crate::SelectedDeclaration],
) -> Result<Vec<(prepared_source::EntryApplication, SymbolHandle)>, Vec<Diagnostic>> {
    let first_type = program.type_reference_table.type_reference_count();
    let mut generated = GeneratedMachines::default();
    let mut generated_propositions = propositions::GeneratedPropositions::default();
    // Reflection creates one potential callback branch per declared case. Lowering
    // decides which branches exist on the exact applied record. Keep a rejection
    // with its branch, including machines specialized solely for that branch.
    let mut case_branches = std::collections::HashSet::new();
    let mut roots = Vec::new();
    let mut selected_providers = Vec::new();
    for &selection in selected {
        let result = match selection {
            crate::SelectedDeclaration::Provider(provider) => {
                selected_providers.push(provider);
                named_conformances::prepare_selected(program, provider).map_err(|reason| {
                    (
                        "provider",
                        PreparationRefusalKind::SelectedProviderPreparationFailed,
                        reason,
                    )
                })
            }
            crate::SelectedDeclaration::MachineApplication(root) => {
                close_entry(program, root, &mut generated)
                    .map(|machine| roots.push((root, machine)))
                    .map_err(|reason| {
                        (
                            "entry application",
                            PreparationRefusalKind::SelectedEntryPreparationFailed,
                            reason,
                        )
                    })
            }
        };
        result.map_err(|(kind, refusal_kind, reason)| {
            let detail = match reason {
                Stop::Unserved(reason) => reason.into_owned(),
                Stop::Rejected(reason) => reason,
                Stop::Defect(reason) => reason.to_owned(),
            };
            vec![
                Diagnostic::error(format!("cannot prepare the selected {kind}: {detail}"))
                    .with_refusal_kind(refusal_kind),
            ]
        })?;
    }
    // Prepare closed applied generic implementations passed to implementation
    // binders in trait parent edges and conformance headers before visiting
    // machines so their specialized member bodies are lowered in turn.
    // Unserved arguments (such as named constants awaiting Round-1 evaluation)
    // are deferred on their owning declaration via `report_static_request`.
    named_conformances::prepare_applied_implementation_arguments(program)?;
    // Each closed quotient application selects its relation and conformance
    // first, so the rows generated for it are visited in turn below.
    quotients::close(program, &mut generated_propositions);
    applied_conformances::close_declared_applications(program, &mut generated).map_err(
        |reason| {
            let detail = match reason {
                Stop::Unserved(reason) => reason.into_owned(),
                Stop::Rejected(reason) => reason,
                Stop::Defect(reason) => reason.to_owned(),
            };
            vec![
                Diagnostic::error(format!(
                    "cannot prepare applied implementation argument: {detail}"
                ))
                .with_refusal_kind(PreparationRefusalKind::SelectedProviderPreparationFailed),
            ]
        },
    )?;
    let mut captures = crate::source_state::NamedConformanceCaptureIndex::new(program);
    for (holder, site) in type_expressions::call_sites(program) {
        prepare_site(program, holder, site, &mut generated, &mut captures, true)?;
    }
    for (holder, site) in sites::const_finite_family_sites(program) {
        prepare_site(program, holder, site, &mut generated, &mut captures, false)?;
    }
    // A generated machine is appended to the machines and read in its turn.
    let mut selected_methods = provider_methods::SelectedMethods::new(program, &selected_providers);
    let mut position = 0;
    loop {
        if position == program.machines().len() {
            selected_methods.prepare_applications(program, &mut generated)?;
            if position == program.machines().len() {
                break;
            }
        }
        if program.machines()[position].body_status
            == crate::source_state::machine::MachineBodyStatus::Deferred
        {
            position += 1;
            continue;
        }
        let holder = program.machines()[position].symbol;
        let conditional = program.machines()[position].purpose
            == crate::source_state::machine::MachinePurpose::ActiveCaseBranch
            || case_branches.contains(&holder);
        let first_child = program.machines().len();
        if let Err((stop, span)) = reflected_fields::elaborate(program, position) {
            report_static_request(program, holder, stop, span, conditional)?;
        }
        let mut sites = Vec::new();
        match propositions::close(program, position, &mut generated_propositions) {
            Ok(formulas) => {
                for formula in formulas {
                    clause_sites(program, formula, &mut sites);
                }
            }
            Err((stop, span)) => report_static_request(program, holder, stop, span, false)?,
        }
        sites.extend(call_sites(program, position));
        for site in sites {
            prepare_site(
                program,
                holder,
                site,
                &mut generated,
                &mut captures,
                conditional,
            )?;
        }
        if conditional {
            let machines = program.machines();
            case_branches.extend((first_child..machines.len()).map(|index| machines[index].symbol));
        }
        position += 1;
    }
    finite_families::lower_all(program).map_err(|reason| {
        let detail = match reason {
            Stop::Unserved(reason) => reason.into_owned(),
            Stop::Rejected(reason) => reason,
            Stop::Defect(reason) => reason.to_owned(),
        };
        vec![
            Diagnostic::error(format!(
                "cannot prepare finite-family callable contracts: {detail}"
            ))
            .with_refusal_kind(PreparationRefusalKind::SelectedEntryPreparationFailed),
        ]
    })?;
    // Selected callback headers also create substituted types before copying
    // a body. Form their data views along with every other new type from this
    // pass, so later readers see the same exact application and field types.
    data_applications::prepare_from(program, first_type).map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(PreparationRefusalKind::DataApplicationPreparationFailed),
        ]
    })?;
    Ok(roots)
}

fn prepare_site(
    program: &mut TypedTrees,
    holder: SymbolHandle,
    site: Site,
    generated: &mut GeneratedMachines,
    captures: &mut crate::source_state::NamedConformanceCaptureIndex,
    conditional: bool,
) -> Result<(), Vec<Diagnostic>> {
    let served = named_conformances::serve(program, holder, site, captures, generated)
        .and_then(|handled| {
            if handled {
                Ok(())
            } else {
                serve(program, site, generated)
            }
        })
        .and_then(|()| application::prepare_native_code_layout(program, holder, site, generated))
        .and_then(|()| {
            let Some(call) = site.call(program) else {
                return Ok(());
            };
            let dispatch = match call {
                StaticArgumentCall::Expression(_, call) => call.static_requirement_dispatch.clone(),
                StaticArgumentCall::Statement(call) => call.static_requirement_dispatch.clone(),
            };
            let Some(dispatch) = dispatch else {
                return Ok(());
            };
            let application = call.application();
            let original = call.registration_operation(program);
            program
                .prepare_selected_requirement_application(application, &dispatch, original)
                .map_err(unserved)
        });
    if let Err(stop) = served {
        let span = site.source_span(program);
        report_static_request(program, holder, stop, span, conditional)?;
    }
    Ok(())
}

/// A rejected reflection branch is diagnosed when lowering demands that branch.
fn report_static_request(
    program: &mut TypedTrees,
    holder: SymbolHandle,
    stop: Stop,
    span: SourceSpan,
    defer_rejection: bool,
) -> Result<(), Vec<Diagnostic>> {
    let (request, detail) = match stop {
        Stop::Unserved(detail) => (DeferredRequest::StaticApplication, detail),
        Stop::Rejected(message) if defer_rejection => {
            (DeferredRequest::InvalidStaticApplication, message.into())
        }
        Stop::Rejected(message) => {
            return Err(vec![
                Diagnostic::error(message)
                    .with_refusal_kind(PreparationRefusalKind::StaticApplicationRejected)
                    .with_source_span(span),
            ]);
        }
        Stop::Defect(message) => {
            return Err(vec![Diagnostic::error(message).with_refusal_kind(
                PreparationRefusalKind::StaticApplicationDefect,
            )]);
        }
    };
    program.record_deferred_refusal_with_detail(holder, request, span, detail);
    Ok(())
}

/// Enter the same specialization as an ordinary call without inventing a call
/// site in the authored body. The product later checks the closed entry shape.
fn close_entry(
    program: &mut TypedTrees,
    root: prepared_source::EntryApplication,
    generated: &mut GeneratedMachines,
) -> Served<SymbolHandle> {
    let application = root.in_source(program).ok_or(unserved(
        "the selected static application belongs to another typed source or is missing",
    ))?;
    let row = program
        .expression_table
        .static_machine_application(application);
    if !program
        .symbols
        .symbols()
        .nodes()
        .is_valid(row.lexical_owner)
    {
        return Err(unserved(
            "the selected entry application lost its supplying source scope",
        ));
    }
    let callee = row.registration_operation;
    let machine = program
        .machine_by_symbol(callee)
        .filter(|machine| machine.body_is_present)
        .ok_or(unserved(
            "the selected entry application has no ordinary machine body",
        ))?;
    let parameters = program.machine_callable_parameters(machine);
    let mut arguments = program
        .expression_table
        .static_machine_application_arguments(application)
        .to_vec();
    if parameters.is_empty() || parameters.len() != arguments.len() {
        return Err(unserved(
            "the selected entry application must supply every declared static parameter",
        ));
    }
    specialize_application(
        program,
        callee,
        &parameters,
        application,
        &mut arguments,
        generated,
    )?
    .map(|(machine, _)| machine)
    .ok_or(unserved(
        "the selected entry application must have a closed executable specialization",
    ))
}

// Newer slots sort first so ascending applications need fewer comparisons within each tree node.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ApplicationKey {
    template: (u32, u32),
    // Each selected body implements the contract of one closed public method.
    requirement: Option<(u32, u32)>,
    arguments: Vec<Identity>,
}

struct Generated {
    machine: SymbolHandle,
    state: SymbolHandle,
}

/// A closed application generates its machine on first use. The program records
/// machines in that encounter order. This lookup only answers repeated calls.
#[derive(Default)]
struct GeneratedMachines {
    applications: std::collections::BTreeMap<std::cmp::Reverse<ApplicationKey>, Generated>,
    conformances: std::collections::BTreeMap<std::cmp::Reverse<ApplicationKey>, SymbolHandle>,
}

impl GeneratedMachines {
    fn get_or_generate(
        &mut self,
        template: SymbolHandle,
        requirement: Option<SymbolHandle>,
        arguments: Vec<Identity>,
        generate: impl FnOnce() -> Served<Generated>,
    ) -> Served<&Generated> {
        use std::collections::btree_map::Entry;
        let key = std::cmp::Reverse(ApplicationKey {
            template: symbol_order(template),
            requirement: requirement.map(symbol_order),
            arguments,
        });
        match self.applications.entry(key) {
            Entry::Occupied(entry) => Ok(entry.into_mut()),
            Entry::Vacant(entry) => Ok(entry.insert(generate()?)),
        }
    }

    fn get_or_generate_conformance(
        &mut self,
        template: SymbolHandle,
        arguments: Vec<Identity>,
        generate: impl FnOnce() -> Served<SymbolHandle>,
    ) -> Served<SymbolHandle> {
        use std::collections::btree_map::Entry;
        let key = std::cmp::Reverse(ApplicationKey {
            template: symbol_order(template),
            requirement: None,
            arguments,
        });
        match self.conformances.entry(key) {
            Entry::Occupied(entry) => Ok(*entry.get()),
            Entry::Vacant(entry) => Ok(*entry.insert(generate()?)),
        }
    }
}

/// A total order on symbols for sorted lookups: by arena slot, then by
/// generation, exactly the parts symbol equality compares.
fn symbol_order(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[cfg(test)]
#[path = "tests/tests.rs"]
mod tests;

#[cfg(test)]
#[path = "tests/implementation_tests.rs"]
mod implementation_tests;

#[cfg(test)]
#[path = "tests/lifetime_tests.rs"]
mod lifetime_tests;
