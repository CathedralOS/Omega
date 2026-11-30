//! Service reach and synchronous entries, read from source. Every `Build::*`
//! operation of the toolchain's Build vocabulary has this shape: a checked
//! machine with written `reaches` and `invokes` ceilings whose body calls a
//! boundary requirement.

use crate::tests::boundary_calls::{entry, typed};
use crate::tests::*;

/// The checker's verdict on the closure of `entry` in `text`. The source
/// belongs to this activation and is no package's subject, as in
/// `boundary_calls`.
fn judged(text: &str) -> RouteVerdict {
    let typed = typed(text);
    let entry = entry(&typed);
    let frozen = crate::prepare_fixture(typed);
    let mut verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &frozen,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert_eq!(verdicts.len(), 1);
    verdicts.remove(0).unwrap()
}

/// `Output` is a service identity with no operation; `Console::write` is a
/// boundary requirement that may reach it; `relay` is a checked body that
/// calls the requirement under `relay_reach`; the entry calls `relay` under
/// `entry_reach`.
fn program(relay_reach: &str, entry_reach: &str) -> String {
    format!(
        r#"
boundary trait Output {{}}
boundary trait Console {{
    machine write(value: u32) reaches Output crashes none;
}}
machine relay(value: u32) {relay_reach} {{ Console::write(value); }}
machine entry() {entry_reach} {{ relay(1); }}
"#
    )
}

fn verdict_kind(verdict: &RouteVerdict) -> String {
    match verdict {
        RouteVerdict::Accepted(_) => "accepted".into(),
        RouteVerdict::Rejected { .. } => "rejected".into(),
        RouteVerdict::Incomplete(_) => "incomplete".into(),
        RouteVerdict::FallBack(refusal) => format!("{refusal:?}"),
        RouteVerdict::Laws(_) | RouteVerdict::UnprovedLaws(_) => "a mathematical signature".into(),
    }
}

fn accepted(text: &str) -> Box<crate::AcceptedClosure> {
    match judged(text) {
        RouteVerdict::Accepted(accepted) => accepted,
        other => panic!("{}", verdict_kind(&other)),
    }
}

fn exceeded(text: &str) -> Vec<String> {
    match judged(text) {
        RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        } => {
            assert!(formations.is_empty() && unproved.is_empty() && violations.is_empty());
            assert!(unestablished.is_empty() && conflicts.is_empty());
            exceeded.iter().map(|entry| entry.message()).collect()
        }
        other => panic!("{}", verdict_kind(&other)),
    }
}

/// The rows of `name`, as (written ceiling, published reach), by service
/// identity.
fn rows(accepted: &crate::AcceptedClosure, position: u64) -> (Vec<String>, Vec<String>) {
    let module = &accepted.elaboration.module;
    let machine = module.machine(id(position)).unwrap();
    let names = |row: &[semantic_vocabulary::ServiceId]| {
        row.iter()
            .map(|service| {
                let declaration = module
                    .interfaces
                    .services
                    .iter()
                    .find(|declaration| declaration.id == *service)
                    .unwrap();
                module
                    .identities
                    .text(declaration.identity)
                    .unwrap()
                    .to_owned()
            })
            .collect::<Vec<_>>()
    };
    (
        names(
            machine
                .declared_service_reach
                .as_deref()
                .unwrap_or_default(),
        ),
        names(&machine.published_service_ceiling),
    )
}

#[test]
fn a_body_publishes_its_written_ceiling_and_an_omitted_one_is_derived() {
    let accepted = accepted(&program("reaches Output", ""));
    // The entry wrote nothing: it publishes what its call of `relay`
    // contributes, and that is the module's root reach.
    let (written, published) = rows(&accepted, 1);
    assert!(written.is_empty());
    assert_eq!(published.len(), 1);
    assert!(published[0].contains("Output"), "{published:?}");
    assert_eq!(
        accepted
            .elaboration
            .module
            .interfaces
            .root_service_reach
            .concrete,
        accepted
            .elaboration
            .module
            .machine(id(1))
            .unwrap()
            .published_service_ceiling
    );
    // `relay` wrote its ceiling; the row is both.
    let (written, published) = rows(&accepted, 2);
    assert_eq!(written, published);
    assert_eq!(written.len(), 1);
    accepted.publish_invocation().unwrap();
}

#[test]
fn a_call_outside_the_callers_written_ceiling_is_rejected_at_that_call() {
    let messages = exceeded(&program("reaches Output", "reaches none"));
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(
        messages[0].starts_with("machine `entry` reaches `none` but its call of `relay`"),
        "{messages:?}"
    );
    // The twin differs only in the entry's clause.
    accepted(&program("reaches Output", "reaches Output"));
}

#[test]
fn a_local_records_invoked_field_contributes_its_own_permissions() {
    const SOURCE: &str = r#"
        boundary trait Output {}
        data Quiet = machine() -> u32 reaches none crashes none;
        data Loud = machine() -> u32 reaches Output crashes none;
        data Pair { left: Loud; right: Quiet; }
        machine loud() -> u32 reaches Output crashes none { 3u32 }
        machine quiet() -> u32 reaches none crashes none { 7u32 }
        machine forward(pair: @Pair) -> u32 { (pair.right)() }
        machine entry() -> u32 reaches none crashes none {
            let pair: Pair = Pair { left: loud, right: quiet };
            forward(@pair)
        }
    "#;
    accepted(SOURCE);
    let loud = SOURCE.replace("pair.right", "pair.left");
    let violations = exceeded(&loud);
    assert_eq!(violations.len(), 1, "{violations:?}");
    assert!(
        violations[0].starts_with("machine `entry` reaches `none` but its call of `forward`"),
        "{violations:?}"
    );
}

#[test]
fn a_local_borrow_of_an_array_element_retains_the_invoked_field() {
    const SOURCE: &str = r#"
        boundary trait Output {}
        data Quiet = machine() -> u32 reaches none crashes none;
        data Loud = machine() -> u32 reaches Output crashes none;
        data Pair { left: Loud; right: Quiet; }
        machine loud() -> u32 reaches Output crashes none { 3u32 }
        machine quiet() -> u32 reaches none crashes none { 7u32 }
        machine forward(pairs: @[Pair; 2]) -> u32 {
            let selected: @Pair = @pairs[1u64];
            (selected.right)()
        }
        machine entry() -> u32 reaches none crashes none {
            let pairs: [Pair; 2] = [Pair { left: loud, right: quiet }, Pair { left: loud, right: quiet }];
            forward(@pairs)
        }
    "#;
    let accepted = accepted(SOURCE);
    let module = &accepted.elaboration.module;
    let mut forwarded = module
        .execution
        .callables
        .machine_envelopes
        .iter()
        .flatten()
        .filter(|row| !row.envelope.invocations.is_empty());
    let envelope = forwarded
        .next()
        .expect("forward publishes its only invocation");
    assert!(forwarded.next().is_none());
    use semantic_vocabulary::InvocationPathSegment as Step;
    assert_eq!(
        envelope.envelope.invocations,
        vec![
            terminal_psi::TerminalCallableInvocation::ProjectedParameter {
                parameter: 0,
                path: vec![Step::FixedIndex(1), Step::Field("right".into())],
            }
        ]
    );
    let violations = exceeded(&SOURCE.replace("selected.right", "selected.left"));
    assert_eq!(violations.len(), 1, "{violations:?}");
    assert!(
        violations[0].starts_with("machine `entry` reaches `none` but its call of `forward`"),
        "{violations:?}"
    );
}

/// effects.md: "A boundary call contributes what its requirement declares
/// and not the called trait's name, so a ceiling that names the slot does
/// not cover its operations".
#[test]
fn a_ceiling_that_names_the_called_trait_does_not_cover_its_operation() {
    let messages = exceeded(&program("reaches Console", ""));
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(
        messages[0].starts_with("machine `relay` reaches `"),
        "{messages:?}"
    );
    assert!(messages[0].contains("its call of `"), "{messages:?}");
    assert!(messages[0].contains("Output"), "{messages:?}");
    assert!(messages[0].ends_with(" (service reach)"), "{messages:?}");
}

/// The shape of `Build::application`: a ceiling wider than what the body
/// reaches. "A present clause is an upper bound, not an assertion of exact
/// equality", and the caller is charged the written ceiling.
#[test]
fn a_ceiling_wider_than_the_body_is_what_callers_are_charged() {
    let program = |entry_reach: &str| {
        format!(
            r#"
boundary trait Requests {{
    machine application(value: u32) reaches none crashes none;
}}
machine application(value: u32) reaches Requests {{ Requests::application(value); }}
machine entry() {entry_reach} {{ application(1); }}
"#
        )
    };
    let accepted = accepted(&program(""));
    let (_, published) = rows(&accepted, 1);
    assert_eq!(published.len(), 1);
    assert!(published[0].contains("Requests"), "{published:?}");
    let messages = exceeded(&program("reaches none"));
    assert_eq!(messages.len(), 1, "{messages:?}");
}

/// The published synchronous entries of the machine at `position`, by
/// service identity.
fn entries(accepted: &crate::AcceptedClosure, position: u64) -> Vec<String> {
    let module = &accepted.elaboration.module;
    module
        .machine(id(position))
        .unwrap()
        .published_synchronous_entries
        .iter()
        .map(|service| {
            let declaration = module
                .interfaces
                .services
                .iter()
                .find(|declaration| declaration.id == *service)
                .unwrap();
            module
                .identities
                .text(declaration.identity)
                .unwrap()
                .to_owned()
        })
        .collect()
}

/// `Registrar::execute` may run a `Handler` before it returns; `relay` is a
/// checked body that calls it under `relay_invokes`; the entry calls `relay`
/// under `entry_invokes`. `Other` is an entry nothing here arrives at.
fn entering(relay_invokes: &str, entry_invokes: &str) -> String {
    format!(
        r#"
boundary trait Handler {{}}
boundary trait Other {{}}
boundary trait Registrar {{
    machine execute(value: u32) reaches none crashes none invokes Handler;
    machine register(value: u32) reaches none crashes none;
}}
machine relay(value: u32) {relay_invokes} {{ Registrar::execute(value); }}
machine entry() {entry_invokes} {{ relay(1); }}
"#
    )
}

/// effects.md, "Direct synchronous invocation": on a checked body an omitted
/// `invokes` is "Infer and publish its entries, including forwarding through
/// local helpers", and "the callee's published `invokes` joins the caller's,
/// as its reach does".
#[test]
fn a_body_publishes_its_written_entries_and_an_omitted_clause_is_derived() {
    let accepted = accepted(&entering("invokes Handler", ""));
    let relay = entries(&accepted, 2);
    assert_eq!(relay.len(), 1);
    assert!(relay[0].contains("Handler"), "{relay:?}");
    assert_eq!(entries(&accepted, 1), relay);
    // The boundary declaration carries its requirement's row.
    let module = &accepted.elaboration.module;
    let published: Vec<usize> = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|boundary| boundary.published_synchronous_entries.len())
        .collect();
    assert_eq!(published, [1]);
    // Entering a callback reaches no service by itself.
    assert!(module.interfaces.root_service_reach.concrete.is_empty());
    accepted.publish_invocation().unwrap();
    // Derived through both bodies when neither writes a clause.
    let derived = self::accepted(&entering("", ""));
    assert_eq!(entries(&derived, 1), relay);
    assert_eq!(entries(&derived, 2), relay);
}

#[test]
fn a_call_outside_the_callers_written_invokes_is_rejected_at_that_call() {
    let messages = exceeded(&entering("invokes Handler", "invokes Other"));
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(
        messages[0].starts_with("machine `entry` invokes `"),
        "{messages:?}"
    );
    assert!(
        messages[0].contains("but its call of `relay` contributes `"),
        "{messages:?}"
    );
    assert!(
        messages[0].ends_with(" (synchronous invocation)"),
        "{messages:?}"
    );
    // The boundary call itself is judged the same way, in the body that
    // makes it.
    let messages = exceeded(&entering("invokes Other", ""));
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(
        messages[0].starts_with("machine `relay` invokes `"),
        "{messages:?}"
    );
    // The twins differ only in the clause.
    accepted(&entering("invokes Handler", "invokes Handler"));
    accepted(&entering(
        "invokes Handler",
        "invokes Handler invokes Other",
    ));
}

/// A requirement that omits `invokes` has "No synchronous entry", so a call
/// of it contributes nothing. The entry row is not the reach row: naming an
/// identity in `reaches` covers no entry.
#[test]
fn a_requirement_that_omits_invokes_enters_nothing_and_reach_covers_no_entry() {
    let program = |body: &str, clause: &str| {
        format!(
            r#"
boundary trait Handler {{}}
boundary trait Registrar {{
    machine execute(value: u32) reaches none crashes none invokes Handler;
    machine register(value: u32) reaches none crashes none;
}}
machine entry() {clause} {{ Registrar::{body}(1); }}
"#
        )
    };
    let accepted = accepted(&program("register", ""));
    assert!(entries(&accepted, 1).is_empty());
    let messages = exceeded(&program("execute", "reaches Handler invokes Registrar"));
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(
        messages[0].ends_with(" (synchronous invocation)"),
        "{messages:?}"
    );
}

/// The shape of `Build::application`: `reaches Requests invokes Requests`
/// over a requirement that enters nothing. "A row that no selected provider
/// uses is a broader ceiling, not an error", and callers are charged it.
#[test]
fn an_invokes_ceiling_wider_than_the_body_is_what_callers_are_charged() {
    let program = |entry_invokes: &str| {
        format!(
            r#"
boundary trait Other {{}}
boundary trait Requests {{
    machine application(value: u32) reaches none crashes none;
}}
machine application(value: u32) reaches Requests invokes Requests {{
    Requests::application(value);
}}
machine entry() {entry_invokes} {{ application(1); }}
"#
        )
    };
    let accepted = accepted(&program(""));
    let published = entries(&accepted, 1);
    assert_eq!(published.len(), 1);
    assert!(published[0].contains("Requests"), "{published:?}");
    accepted.publish_invocation().unwrap();
    let messages = exceeded(&program("invokes Other"));
    assert_eq!(messages.len(), 1, "{messages:?}");
}

/// Ordinary callback traits must survive declaration projection even while
/// execution through that entry identity remains explicitly unsupported.
#[test]
fn authored_invocation_projection_keeps_ordinary_callback_targets() {
    let text = r#"
trait Handler {
    machine read() -> u32 reaches none crashes none;
}
boundary trait Registrar {
    machine execute<const Callback: Handler::read>() -> u32
        reaches none crashes none invokes Handler;
}
machine entry() invokes Handler {}
"#;
    let program = typed(text);
    let handler = program
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Handler")
        .unwrap();
    let handler_path = program.trait_declaration_path(handler);
    let registrar = program
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Registrar")
        .unwrap();
    let surface = crate::source_state::service_declarations::projection::from_typed(
        crate::source_state::provider_declarations::ProviderPlanningContext::new(
            &program,
            source_provenance::DependencyScope::Product,
        ),
        registrar,
    )
    .unwrap();
    assert_eq!(
        surface.declaration.methods[0].synchronous_invocations,
        [service_surface::ServiceSynchronousInvocation::Service(
            handler_path
        )]
    );
    let frozen: crate::source_state::FrozenTypedTrees = program.into();
    let signature = frozen
        .boundary_signatures()
        .declarations()
        .find(|row| row.method == "execute")
        .unwrap();
    let projection = signature.projection.as_ref().unwrap();
    assert_eq!(projection.telescope.binders.len(), 1);
    assert!(projection.telescope.binders[0].invokes_synchronously);
    let refusal = verdict_kind(&judged(text));
    assert!(
        refusal.contains("the named effect does not select a boundary service"),
        "{refusal}"
    );
}

/// A misspelled entry must not become an empty provider contract, even when
/// the declaration is prepared before its body is selected for checking.
#[test]
fn authored_invocation_projection_refuses_unresolved_targets() {
    let text = r#"
boundary trait Registrar {
    machine execute() reaches none crashes none invokes Missing;
}
machine entry() invokes Missing {}
"#;
    let program = typed(text);
    let registrar = program
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Registrar")
        .unwrap();
    let refused = crate::source_state::service_declarations::projection::from_typed(
        crate::source_state::provider_declarations::ProviderPlanningContext::new(
            &program,
            source_provenance::DependencyScope::Product,
        ),
        registrar,
    )
    .err()
    .expect("an unresolved invocation cannot narrow the published service");
    let Some([requirement]) = program.trait_machine_signatures(registrar).as_array() else {
        panic!("the service must declare one requirement");
    };
    assert!(
        refused.message.contains("Registrar::execute"),
        "{}",
        refused.message
    );
    assert!(
        refused
            .message
            .contains("invokes `Missing` has no exact retained target")
    );
    assert_eq!(
        refused.source_span,
        program
            .symbols
            .symbol_provenance_source_span(requirement.symbol)
    );
    let frozen: crate::source_state::FrozenTypedTrees = program.into();
    let signature = frozen
        .boundary_signatures()
        .declarations()
        .find(|row| row.method == "execute")
        .unwrap();
    assert!(
        signature
            .projection
            .as_ref()
            .err()
            .unwrap()
            .contains("Missing")
    );
    // effects.md: "A row names a parameter path or a requirement identity",
    // and nothing in the program is called `Missing`, so the program is
    // wrong, not unsupported. The twin that names a declared entry,
    // `invokes Handler`, is accepted in
    // `a_body_publishes_its_written_entries_and_an_omitted_clause_is_derived`.
    let RouteVerdict::Rejected { violations, .. } = judged(text) else {
        panic!("an `invokes` row naming nothing is rejected");
    };
    assert!(
        violations.iter().any(|violation| violation
            .statement
            .contains("`invokes Missing` names no parameter and no requirement")),
        "{violations:#?}"
    );
}

fn callable_witness(
    required: &str,
    supplied: &str,
) -> terminal_check_tables::Checked<terminal_check_tables::program::Elaboration> {
    let program = format!(
        r#"
boundary trait Output {{}}
boundary trait Handler {{}}
boundary trait Console {{
    machine write(value: u32) reaches Output crashes none invokes Handler;
}}
trait Sink {{
    machine put(value: u32) {required};
}}
machine supplied(value: u32) {supplied} {{ Console::write(value); }}
"#
    );
    let typed = typed(&program);
    let requirement = typed
        .trait_machine_signatures
        .iter()
        .find(|(_, signature)| signature.name.as_str() == "put")
        .unwrap()
        .1;
    let machine = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "supplied")
        .unwrap()
        .symbol;
    crate::lowering::elaborate_callable_witness(
        &typed,
        requirement,
        crate::lowering::CallableDeclaration::Machine(machine),
    )
}

// The required public ceiling is independent of the supplied body.
#[test]
fn a_supplied_callable_outside_the_required_ceiling_is_refused() {
    let refine = |required: &str, supplied: &str| {
        let witness = callable_witness(required, supplied)?;
        crate::prove_callable_refinement(witness, &mut crate::ProofSearchActivity::default())
    };
    let inside = "reaches Output crashes none invokes Handler";
    refine(inside, inside).unwrap();
    let refused = refine("reaches none crashes none invokes Handler", inside).unwrap_err();
    assert_eq!(
        refused.detail,
        "supplied callable reaches a service outside the required ceiling"
    );
    let refused = refine("reaches Output crashes none", inside).unwrap_err();
    assert_eq!(
        refused.detail,
        "supplied callable enters a callback outside the required invokes ceiling"
    );
}

#[test]
fn a_callable_witness_keeps_exact_service_declarations_for_its_abstract_ceilings() {
    let inside = "reaches Output crashes none invokes Handler";
    let mut witness = callable_witness(inside, inside).unwrap();
    assert_eq!(witness.module.interfaces.services.len(), 2);
    assert!(
        witness
            .module
            .interfaces
            .services
            .iter()
            .all(|service| { witness.module.identities.text(service.identity).is_some() })
    );
    // Removing the declarations must remain a foreign-identity refusal; the
    // logical witness cannot bypass service admission because it has no body.
    witness.module.interfaces.services.clear();
    let refused =
        crate::prove_callable_refinement(witness, &mut crate::ProofSearchActivity::default())
            .unwrap_err();
    assert_eq!(
        refused.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(refused.detail, "published row names an undeclared service");
}

#[test]
fn abstract_record_operations_keep_operational_bounds_through_private_helpers() {
    const SOURCE: &str = r#"
boundary trait Output {}
trait Operations {
    machine wait() -> u32
    reaches Output
    blocks
    crashes none
    terminates;
}
machine entry<const Selected: Operations>() -> u32
reaches Output
blocks
crashes none
terminates
{
    block helper()
    machine helper() -> u32 {
        transition true { true -> block sibling(), false -> 0u32 }
    }
    machine sibling() -> u32 {
        block Selected::wait()
    }
}
"#;
    let source = typed(SOURCE);
    let mut form = crate::lowering::elaborate_generic(&source, entry(&source))
        .expect("form the source-only record requirement and private helper");
    let instance = form
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.bindings)
        .flat_map(|binding| &binding.members)
        .flat_map(|member| &member.instances)
        .next()
        .expect("the actual record member retains its logical instance")
        .machine;
    assert!(form.requirements.contains(&instance));
    let bounds = form.requirement_ceilings.get(instance).unwrap();
    assert!(matches!(&bounds.reaches,
        terminal_check_tables::contracts::Ceiling::Authored(row) if !row.is_empty()));
    assert_eq!(bounds.suspension, Some(false));
    assert_eq!(bounds.blocking, Some(true));
    assert!(matches!(&bounds.termination,
        terminal_psi::TerminalCallableTermination::Terminates { premises } if premises.is_empty()));
    let requirement = form.module.machine(instance).unwrap();
    assert!(requirement.blocks.is_empty() && requirement.declaration.is_none());
    assert!(
        !form.module.execution.declaration_contracts.is_empty(),
        "the requirement follows independently allocated declaration contracts"
    );
    let header = form
        .static_schemas
        .iter()
        .flat_map(|schema| &schema.requirements)
        .filter_map(|requirement| requirement.instance.as_ref())
        .find(|header| header.machine == instance)
        .unwrap();
    assert_ne!(header.header.proof.id.get(), instance.get());
    assert_eq!(header.header.proof.id, requirement.contract.id);
    crate::static_contracts::requirement_declarations(&form).unwrap();

    let mut forged = form.clone();
    let header = forged
        .static_schemas
        .iter_mut()
        .flat_map(|schema| &mut schema.requirements)
        .filter_map(|requirement| requirement.instance.as_mut())
        .find(|header| header.machine == instance)
        .unwrap();
    header.header.proof.id = semantic_vocabulary::ContractId::new(instance.get()).unwrap();
    let refused = crate::static_contracts::requirement_declarations(&forged).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refused.detail,
        "abstract requirement has a different source header coordinate"
    );
    let mut forged = form.clone();
    let declaration = forged
        .static_schemas
        .iter_mut()
        .flat_map(|schema| &mut schema.requirements)
        .find(|declaration| {
            declaration
                .instance
                .as_ref()
                .is_some_and(|header| header.machine == instance)
        })
        .unwrap();
    declaration.signature = None;
    let refused = crate::static_contracts::requirement_declarations(&forged).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refused.detail,
        "abstract requirement instance has no source signature"
    );
    assert!(
        form.module
            .execution
            .callables
            .machine_envelope(instance)
            .is_none(),
        "the abstract contract does not acquire a runtime envelope"
    );
    let helper = source
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "helper")
        .unwrap()
        .symbol;
    let helper = form
        .machines
        .iter()
        .find_map(|(id, symbol)| (*symbol == helper).then_some(id))
        .unwrap();
    assert!(form.module.machine(helper).unwrap().published_may_block);
    assert!(!form.module.machine(helper).unwrap().published_may_suspend);

    let discharged = discharge(&mut form, &mut crate::ProofSearchActivity::default())
        .expect("the real calls retain their blocking acknowledgements");
    for (machine, result) in discharged.machines.iter() {
        if !form.requirements.contains(&machine) {
            assert!(
                result.verdicts.values().all(Result::is_ok),
                "{:?}",
                result.verdicts
            );
            assert!(result.conflicts.is_empty() && result.unestablished().next().is_none());
        }
    }
    assert!(
        crate::ceilings::judge(&form).unwrap().is_empty(),
        "the complete abstract contract fits the real helper and generic entry"
    );

    // Remove only the caller's permission; both actual call acknowledgements
    // and the originating record requirement remain unchanged.
    let denied = SOURCE.replace(
        "reaches Output\nblocks\ncrashes none\nterminates\n{",
        "reaches Output\nblocks false\ncrashes none\nterminates\n{",
    );
    assert_ne!(denied, SOURCE);
    let source = typed(&denied);
    let mut form = crate::lowering::elaborate_generic(&source, entry(&source)).unwrap();
    let refused = discharge(&mut form, &mut crate::ProofSearchActivity::default()).unwrap_err();
    assert_eq!(refused.reason, RefusalReason::Violation);
    assert_eq!(
        refused.detail,
        "call may block but its caller's blocks ceiling is false"
    );
}

#[test]
fn an_open_callback_does_not_hide_independent_helper_bounds() {
    let source = typed(
        r#"
machine entry<machine Callback>() -> u32
requires machine Callback();
{
    relay();
    helper()
    machine relay() { Callback(); }
    machine helper() -> u32 { 7u32 }
}
"#,
    );
    let form = crate::lowering::elaborate_generic(&source, entry(&source))
        .expect("an open callback permits independent helper inference");
    let named = |name: &str| {
        let symbol = source
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap()
            .symbol;
        form.machines
            .iter()
            .find_map(|(id, actual)| (*actual == symbol).then_some(id))
            .unwrap()
    };
    let helper = named("helper");
    let relay = named("relay");
    let helper_envelope = form
        .module
        .execution
        .callables
        .machine_envelope(helper)
        .or_else(|| {
            form.check_form_envelopes
                .iter()
                .find(|row| row.machine == helper)
                .map(|row| &row.envelope)
        });
    let helper_envelope = helper_envelope.expect("the independent body has a complete envelope");
    assert!(!helper_envelope.suspends && !helper_envelope.blocks);
    assert!(helper_envelope.service_reach.is_empty());
    assert!(
        form.module
            .execution
            .callables
            .machine_envelope(relay)
            .is_none()
    );
    let relay_bounds = form.requirement_ceilings.get(relay).unwrap();
    assert_eq!(relay_bounds.suspension, Some(false));
    assert_eq!(relay_bounds.blocking, Some(false));
    let requirement = form.requirements[0];
    assert!(
        form.module
            .execution
            .callables
            .machine_envelope(requirement)
            .is_none()
    );
    assert!(matches!(
        form.requirement_ceilings.get(requirement).unwrap().reaches,
        terminal_check_tables::contracts::Ceiling::Inferred
    ));
    assert!(crate::ceilings::judge(&form).unwrap().is_empty());

    let mut unknown = form.clone();
    unknown
        .requirement_ceilings
        .get_mut(relay)
        .unwrap()
        .suspension = None;
    // The generic declaration still establishes the relay's suspension bound.
    assert!(crate::ceilings::judge(&unknown).unwrap().is_empty());

    // Retain its known empty invocation row in the abstract signature so only
    // the missing suspension bound can refuse.
    let position = unknown
        .generic_callable_declarations
        .iter()
        .position(|row| row.machine == relay)
        .expect("the relay retains its generic callable declaration");
    let declaration = unknown.generic_callable_declarations.remove(position);
    assert!(!declaration.envelope.suspends);
    assert!(declaration.envelope.invocations.is_empty());
    unknown.requirement_ceilings.get_mut(relay).unwrap().invokes =
        terminal_check_tables::contracts::Ceiling::Authored(Vec::new());
    let refused = crate::ceilings::judge(&unknown).unwrap_err();
    assert_eq!(
        refused.detail,
        "abstract callable has no closed suspension, blocking or progress envelope"
    );
}

#[test]
fn an_open_callback_does_not_hide_module_helper_bounds() {
    const SOURCE: &str = r#"
public machine entry<machine Callback>() -> u32
requires machine Callback();
{
    Callback();
    suspend helper()
}
machine helper() -> u32 { 7u32 }
"#;
    let source = typed(SOURCE);
    let form = crate::lowering::elaborate_generic(&source, entry(&source))
        .expect("an unrelated open callback leaves helper inference available");
    let helper_symbol = source
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "helper")
        .unwrap()
        .symbol;
    let helper = form
        .machines
        .iter()
        .find_map(|(id, symbol)| (*symbol == helper_symbol).then_some(id))
        .unwrap();
    let helper_envelope = form
        .module
        .execution
        .callables
        .machine_envelope(helper)
        .or_else(|| {
            form.check_form_envelopes
                .iter()
                .find(|row| row.machine == helper)
                .map(|row| &row.envelope)
        })
        .expect("the independent body has a complete envelope");
    assert!(!helper_envelope.suspends && !helper_envelope.blocks);
    assert!(helper_envelope.service_reach.is_empty());
    let requirement = form.requirements[0];
    assert!(
        form.module
            .execution
            .callables
            .machine_envelope(requirement)
            .is_none()
    );
    assert!(matches!(
        form.requirement_ceilings.get(requirement).unwrap().reaches,
        terminal_check_tables::contracts::Ceiling::Inferred
    ));
    assert!(crate::ceilings::judge(&form).unwrap().is_empty());

    // A complete helper summary still has to fit its caller's authored bound.
    // The call keeps its acknowledgement, so only that bound is violated.
    let denied = SOURCE.replace(
        "machine helper() -> u32 {",
        "machine helper() -> u32 suspends {",
    );
    assert_ne!(denied, SOURCE);
    let source = typed(&denied);
    let form = crate::lowering::elaborate_generic(&source, entry(&source))
        .expect("the checker receives the complete suspending helper contract");
    let excess = crate::ceilings::judge(&form).unwrap();
    assert_eq!(excess.len(), 1, "{excess:?}");
    assert_eq!(excess[0].axis, crate::ceilings::Axis::Suspension);
    assert_eq!(
        excess[0].outside,
        vec![crate::ceilings::Permission::MaySuspend]
    );
}

#[test]
fn copied_loop_bodies_keep_the_original_callback_parameter() {
    const SOURCE: &str = r#"
data Counter { value: u64; }
trait Operations { machine apply(counter: @mutable Counter) reaches none; }
machine entry<const Left: Operations, const Right: Operations>(counter: @mutable Counter) reaches none {
    first(counter, true)
    machine first(counter: @mutable Counter, again: bool) reaches none {
        transition again { true -> second(counter, false), false -> done() }
    }
    machine second(counter: @mutable Counter, again: bool) reaches none {
        Left::apply(counter);
        first(counter, again)
    }
    machine done() reaches none {}
}
"#;
    for inferred in [false, true] {
        let text = if inferred {
            SOURCE.replace(" reaches none", "")
        } else {
            SOURCE.to_owned()
        };
        let source = typed(&text);
        let form = crate::lowering::elaborate_generic(&source, entry(&source))
            .expect("each copied call retains the original parameter declaration");
        let verdict = judge(Ok(form.clone()));
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "{verdict:?}"
        );

        let mut crossed = form;
        let call = crossed
            .module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find(|operation| operation.static_reach_binding == Some(0))
            .expect("the actual callback call carries Left's parameter position");
        call.static_reach_binding = Some(1);
        let verdict = judge(Ok(crossed));
        assert!(
            matches!(&verdict, Err(refusal)
            if refusal.reason == RefusalReason::ForeignIdentity
                && refusal.detail.starts_with("abstract callback call lost its exact originating parameter; caller=")
                && refusal.detail.contains("callee=")
                && refusal.detail.contains("static_reach_binding=Some(1)")),
            "the equally shaped Right parameter cannot replace Left: {verdict:?}"
        );
    }
}

#[test]
fn a_bodyless_requirement_keeps_its_own_envelope_when_a_parameter_is_callable() {
    let source = typed(
        "public data Recognize = machine(value: u64) -> bool reaches none crashes none;
         public trait Hooks {
             machine attach<'region>(storage: @'region u64, callback: Recognize)
             reaches none crashes none;
         }",
    );
    let hooks = source
        .traits()
        .iter()
        .find(|row| row.name.as_str() == "Hooks")
        .unwrap();
    let requirements = source.trait_machine_signatures(hooks);
    let [attach] = requirements.as_array().expect("one authored requirement");
    let mut forms = crate::lowering::elaborate_generic_forms(&source, &[attach.symbol]).unwrap();
    let [form] = forms.as_mut_slice() else {
        panic!("one standalone requirement form");
    };
    let [requirement] = form.requirements.as_slice() else {
        panic!("one bodyless machine");
    };
    let requirement = *requirement;
    assert!(!form.module.execution.callables.contracts.is_empty());
    assert!(
        form.module
            .execution
            .callables
            .machine_envelope(requirement)
            .is_none()
    );
    assert!(crate::ceilings::judge(form).unwrap().is_empty());

    // The structural callback's own contract cannot supply the lost requirement row.
    form.requirement_ceilings
        .get_mut(requirement)
        .unwrap()
        .envelope = None;
    let error = crate::ceilings::judge(form).unwrap_err();
    assert_eq!(error.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        error.detail,
        "abstract requirement lost its declared operational row"
    );
}

#[test]
fn selecting_another_machine_preserves_a_stored_callback() {
    let source = r#"
        data Read = machine() -> u32 reaches none crashes none;
        data Reader { read: Read; }
        machine first() -> u32 reaches none crashes none { 17u32 }
        machine second() -> u32 reaches none crashes none { 42u32 }
        machine run(reader: @Reader) -> u32 { (reader.read)() }
        machine entry() -> bool reaches none crashes none {
            let left: Reader = Reader { read: first };
            let right: Reader = Reader { read: second };
            run(@left) == 17u32 && run(@right) == 42u32
        }
    "#;
    let accepted = judged(source);
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );
}

fn judged_result(text: &str) -> Result<RouteVerdict, crate::CompilationRefusal> {
    let typed = typed(text);
    let entry = entry(&typed);
    let frozen = crate::prepare_fixture(typed);
    let mut verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &frozen,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert_eq!(verdicts.len(), 1);
    verdicts.remove(0)
}

fn callable_ceiling_conflict(text: &str) -> String {
    match judged_result(text) {
        Err(crate::CompilationRefusal::Elaboration(refusal)) => {
            assert_eq!(
                refusal.reason,
                RefusalReason::Conflict,
                "expected callable contract Conflict refusal, got {refusal:?}"
            );
            refusal.detail
        }
        other => panic!("expected callable contract Conflict refusal, got {other:?}"),
    }
}

/// Acceptance case 1 (`invokes_entry_ceiling.md`): a callable making ordinary
/// downstream `ProgramToProvider` service calls and entering no callback fits
/// a callable contract that omits `invokes`. Its negative twin, where the
/// downstream service declares `invokes Handler`, is rejected.
#[test]
fn callable_calling_ordinary_service_without_callbacks_fits_empty_invokes_contract() {
    let source = r#"
boundary trait Output {}
boundary trait Console {
    machine write_line(value: u32) reaches Output crashes none;
}
data Runner = machine(value: u32) reaches Output crashes none;
machine log_value(value: u32) reaches Output crashes none {
    Console::write_line(value);
}
machine entry() reaches Output crashes none {
    let runner: Runner = log_value;
    runner(7u32);
}
"#;
    accepted(source);

    let with_callback_entry = r#"
boundary trait Output {}
boundary trait Handler {}
boundary trait Console {
    machine write_line(value: u32) reaches Output crashes none invokes Handler;
}
data Runner = machine(value: u32) reaches Output crashes none;
machine log_value(value: u32) reaches Output crashes none invokes Handler {
    Console::write_line(value);
}
machine entry() reaches Output crashes none invokes Handler {
    let runner: Runner = log_value;
    runner(7u32);
}
"#;
    let detail = callable_ceiling_conflict(with_callback_entry);
    assert!(
        detail.contains("selected machine exceeds the callable invocation ceiling"),
        "{detail}"
    );
}

/// Acceptance case 2 (`invokes_entry_ceiling.md`): a callable that calls a
/// supplied callback (direct parameter or stored callback field) does not fit
/// an otherwise identical callable contract that omits `invokes`, while
/// storing without calling or declaring `invokes` on the contract is accepted.
#[test]
fn callable_calling_supplied_callback_is_rejected_against_empty_invokes_contract() {
    let direct_rejected = r#"
data Callback = machine() -> u32 reaches none crashes none;
data Runner = machine(cb: Callback) -> u32 reaches none crashes none;
machine invoke_cb(cb: Callback) -> u32 reaches none crashes none {
    cb()
}
machine leaf() -> u32 reaches none crashes none { 1u32 }
machine entry() -> u32 reaches none crashes none {
    let cb: Callback = leaf;
    let runner: Runner = invoke_cb;
    runner(cb)
}
"#;
    let detail = callable_ceiling_conflict(direct_rejected);
    assert!(
        detail.contains("selected machine exceeds the callable invocation ceiling"),
        "{detail}"
    );

    let direct_accepted = direct_rejected.replace(
        "data Runner = machine(cb: Callback) -> u32 reaches none crashes none;",
        "data Runner = machine(cb: Callback) -> u32 reaches none crashes none invokes cb;",
    );
    accepted(&direct_accepted);

    let non_calling_accepted = r#"
data Callback = machine() -> u32 reaches none crashes none;
data Runner = machine(cb: Callback) -> u32 reaches none crashes none;
machine ignore_cb(cb: Callback) -> u32 reaches none crashes none { 42u32 }
machine leaf() -> u32 reaches none crashes none { 1u32 }
machine entry() -> u32 reaches none crashes none {
    let cb: Callback = leaf;
    let runner: Runner = ignore_cb;
    runner(cb)
}
"#;
    accepted(non_calling_accepted);

    let stored_rejected = r#"
data Callback = machine() -> u32 reaches none crashes none;
data Holder { cb: Callback; }
data HolderRunner = machine(holder: @Holder) -> u32 reaches none crashes none;
machine call_stored(holder: @Holder) -> u32 reaches none crashes none {
    (holder.cb)()
}
machine leaf() -> u32 reaches none crashes none { 2u32 }
machine entry() -> u32 reaches none crashes none {
    let holder: Holder = Holder { cb: leaf };
    let runner: HolderRunner = call_stored;
    runner(@holder)
}
"#;
    let stored_detail = callable_ceiling_conflict(stored_rejected);
    assert!(
        stored_detail.contains("selected machine exceeds the callable invocation ceiling"),
        "{stored_detail}"
    );
}

/// Acceptance case 3 (`invokes_entry_ceiling.md`): a downstream service that
/// enters a previously registered handler requires the outer operation to cover
/// that entry, both on explicit outer ceilings and through callable contracts.
#[test]
fn downstream_service_entering_registered_handler_requires_outer_coverage() {
    let closed_contract_rejected = r#"
boundary trait RegisteredHandler {}
boundary trait EventBus {
    machine pump() reaches none crashes none invokes RegisteredHandler;
}
data Pumper = machine() reaches none crashes none;
machine relay() reaches none crashes none {
    EventBus::pump();
}
machine entry() reaches none crashes none {
    let pumper: Pumper = relay;
    pumper();
}
"#;
    let detail = callable_ceiling_conflict(closed_contract_rejected);
    assert!(
        detail.contains("selected machine exceeds the callable invocation ceiling"),
        "{detail}"
    );

    let wrong_outer = r#"
boundary trait RegisteredHandler {}
boundary trait OtherHandler {}
boundary trait EventBus {
    machine pump() reaches none crashes none invokes RegisteredHandler;
}
machine relay() reaches none crashes none invokes OtherHandler {
    EventBus::pump();
}
machine entry() reaches none crashes none {
    relay();
}
"#;
    let wrong_reasons = exceeded(wrong_outer);
    assert!(
        wrong_reasons
            .iter()
            .any(|reason| reason.contains("RegisteredHandler")),
        "{wrong_reasons:?}"
    );

    let covered = r#"
boundary trait RegisteredHandler {}
boundary trait EventBus {
    machine pump() reaches none crashes none invokes RegisteredHandler;
}
data Pumper = machine() reaches none crashes none invokes RegisteredHandler;
machine relay() reaches none crashes none invokes RegisteredHandler {
    EventBus::pump();
}
machine entry() reaches none crashes none invokes RegisteredHandler {
    let pumper: Pumper = relay;
    pumper();
}
"#;
    accepted(covered);
}

/// Acceptance case 4 (`invokes_entry_ceiling.md`): an application-authored
/// provider of an ordinary `ProgramToProvider` slot that calls another
/// `ProgramToProvider` slot and enters no callback adds no `invokes` demand.
#[test]
fn application_authored_provider_calling_ordinary_slot_adds_no_invokes_demand() {
    let source = r#"
boundary trait Output {}
boundary trait HostConsole {
    machine emit(value: u32) reaches Output crashes none;
}
boundary trait Logger {
    machine log(value: u32) -> u32 reaches Output crashes none;
}
AppLogger satisfies Logger {
    machine log(value: u32) -> u32 reaches Output crashes none {
        HostConsole::emit(value);
        value
    }
}
data Step = machine(value: u32) -> u32 reaches Output crashes none;
machine run_step(value: u32) -> u32 reaches Output crashes none {
    Logger::log(value)
}
machine entry() -> u32 reaches Output crashes none {
    let step: Step = run_step;
    step(5u32)
}
"#;
    let trees = crate::tests::build_purpose::frontier_of(source, "machine build_entry() { }");
    let entry_symbol = crate::tests::build_purpose::symbol(&trees, "entry");
    let frozen = crate::prepare_fixture(trees);
    let inner = frozen.trees();
    let slot = inner
        .trait_machine_signatures
        .iter()
        .find(|(_, sig)| sig.name.as_str() == "log")
        .unwrap()
        .1
        .symbol;
    let provider = inner
        .conformances()
        .iter()
        .find(|conformance| inner.symbols.name(conformance.symbol) == "AppLogger")
        .unwrap()
        .symbol;
    let compilation = crate::lowering::prepare_compilation(
        &frozen,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry_symbol],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[crate::lowering::Supply { slot, provider }],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("provider calling another ordinary slot lowers cleanly");
    let verdicts = crate::judge_compilation(compilation.program);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let verdict = verdict.expect("provider conformance and caller check without fault");
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "provider entering no callback adds no invokes demand: {verdict:?}"
        );
    }
}
