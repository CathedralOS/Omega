//! A supplied provider is judged against its exact requirement. The main
//! controls nominate a named implementation and check both the runtime
//! closure and its separate refinement witness.

use crate::tests::*;

/// The program as the Product source of one package: a portable module
/// needs the declaring package of each boundary requirement.
fn typed(text: &str) -> crate::source_state::TypedTrees {
    crate::tests::build_purpose::frontier_of(text, "machine build_entry() { }")
}

fn entry(typed: &crate::source_state::TypedTrees) -> symbols::SymbolHandle {
    crate::tests::build_purpose::symbol(typed, "entry")
}

/// One requirement and one provider machine, each with the clauses given.
fn program(required: &str, supplied: &str, body: &str) -> String {
    format!(
        r#"
boundary trait Output {{}}
boundary trait Other {{
    machine emit(value: u32) reaches Output;
}}
boundary trait Service {{
    machine go(value: u32) -> u32 {required};
}}
Native satisfies Service {{
    machine go(value: u32) -> u32 {supplied} {{ {body} }}
}}
machine entry() {{
    let reply: u32 = Service::go(3);
}}
"#
    )
}

fn declared(typed: &crate::source_state::TypedTrees, name: &str) -> symbols::SymbolHandle {
    typed
        .traits()
        .iter()
        .map(|declared| (declared.name.as_str(), declared.symbol))
        .chain(
            typed
                .data_definitions()
                .iter()
                .map(|declared| (declared.name.as_str(), declared.symbol)),
        )
        .chain(
            typed
                .conformances()
                .iter()
                .map(|declared| (typed.symbols.name(declared.symbol), declared.symbol)),
        )
        .find(|(declared, _)| *declared == name)
        .unwrap()
        .1
}

/// The machines of the accepted compilation that claims `Native` as the
/// supply of `slot`, or what the first part that does not accept says.
fn supplied(text: &str, slot: &str) -> Result<Vec<String>, String> {
    supplied_with_subjects(text, slot, &[])
}

fn supplied_with_subjects(
    text: &str,
    slot: &str,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Result<Vec<String>, String> {
    supplied_trees(typed(text), slot, subjects)
}

pub(in crate::tests) fn supplied_trees(
    typed: crate::source_state::TypedTrees,
    slot: &str,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Result<Vec<String>, String> {
    let typed = crate::prepare_fixture(typed);
    let trees = typed.trees();
    let slot = match slot {
        "Service::go" => {
            trees
                .trait_machine_signatures
                .iter()
                .find(|(_, signature)| signature.name.as_str() == "go")
                .unwrap()
                .1
                .symbol
        }
        whole => declared(trees, whole),
    };
    let supplies = [crate::lowering::Supply {
        slot,
        provider: declared(trees, "Native"),
    }];
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry(trees)],
                subjects,
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &supplies,
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    let mut closure = None;
    for (part, verdict) in verdicts.into_iter().enumerate() {
        match verdict {
            Ok(RouteVerdict::Accepted(accepted)) => {
                if part == 0 {
                    closure = Some(accepted);
                }
            }
            Ok(RouteVerdict::Rejected {
                formations,
                violations,
                unproved,
                unestablished,
                conflicts,
                exceeded,
            }) => {
                let messages = formations
                    .iter()
                    .map(|entry| entry.reject_diagnostic().message)
                    .chain(violations.iter().map(crate::RuleViolation::message))
                    .chain(unproved.iter().map(crate::UnprovedObligation::message))
                    .chain(unestablished.iter().map(crate::UnestablishedUse::message))
                    .chain(conflicts.iter().map(crate::ConflictingUse::message))
                    .chain(exceeded.iter().map(crate::ExceededReach::message))
                    .collect::<Vec<_>>();
                assert!(
                    !messages.is_empty(),
                    "part {part} rejection names no failure"
                );
                return Err(format!("part {part} rejected: {}", messages.join("\n")));
            }
            Ok(RouteVerdict::Incomplete(_)) => return Err(format!("part {part} incomplete")),
            Ok(RouteVerdict::FallBack(refusal)) => {
                return Err(format!("part {part} not supported: {}", refusal.detail));
            }
            Ok(RouteVerdict::Laws(_)) => {}
            Ok(RouteVerdict::UnprovedLaws(laws)) => {
                return Err(format!("part {part} leaves laws unproved: {laws:?}"));
            }
            Err(refusal) => return Err(format!("part {part} refused: {refusal:?}")),
        }
    }
    let closure = closure.expect("a successful supply includes its runtime closure");
    closure
        .publish()
        .expect("an accepted supply can publish its runtime module");
    Ok(closure
        .elaboration
        .machines
        .iter()
        .map(|(_, symbol)| trees.symbols.display_path(*symbol, "::"))
        .collect())
}

const CONTRACT: &str = "requires value <= 10 ensures result <= 11 reaches none";

/// Check the selected entry and its provider refinements as a portable package.
pub(in crate::tests) fn checked_provider_closure(
    source: &str,
    entry: &str,
    supply: Option<(&str, &str)>,
) -> Box<crate::AcceptedClosure> {
    let typed = crate::prepare_fixture(typed(source));
    let trees = typed.trees();
    let supplies = supply.map(|(slot, provider)| crate::lowering::Supply {
        slot: declared(trees, slot),
        provider: declared(trees, provider),
    });
    let entries = [crate::tests::build_purpose::symbol(trees, entry)];
    let subjects = [Some(crate::tests::build_purpose::package())];
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &entries,
            subjects: &subjects,
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: supplies.as_slice(),
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("fixture must lower to checker input");
    let mut accepted = None;
    for (part, verdict) in crate::judge_compilation(prepared.program)
        .into_iter()
        .enumerate()
    {
        let Ok(RouteVerdict::Accepted(closure)) = verdict else {
            panic!("provider part {part} did not accept: {verdict:?}");
        };
        if part == 0 {
            accepted = Some(closure);
        }
    }
    accepted.expect("the runtime closure")
}

#[test]
fn multiple_provider_declarations_publish_in_portable_order() {
    // All three maps in the kept program are checked declarations. Selecting
    // one must not stop the other exact candidates from being published.
    let accepted = checked_provider_closure(
        include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../tests/fixtures/providers/run/target_selected_implementation/main.omg"
        )),
        "main",
        Some(("TargetConstants", "WindowsConstants")),
    );
    assert_eq!(
        accepted
            .elaboration
            .module
            .interfaces
            .provider_candidates
            .len(),
        6
    );
    let publication = accepted.publish().expect("all provider rows publish");
    let artifact = publication.artifact;
    let restored = terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes())
        .expect("the published provider roster decodes");
    assert_eq!(
        restored.semantic_module().interfaces.provider_candidates,
        accepted.elaboration.module.interfaces.provider_candidates,
    );
}

#[test]
fn a_data_owned_provider_reports_the_attachment_violation() {
    let text = format!(
        r#"
boundary trait Service {{
    machine go(value: u32) -> u32 {CONTRACT};
}}
data Native {{}}
machine Native::go(value: u32) -> u32 satisfies Service::go {CONTRACT} {{ value + 1 }}
machine entry() {{ let reply: u32 = Service::go(3); }}
"#
    );
    let tokens = crate::frontend_fixture::Lexer::new(&text)
        .tokenize()
        .unwrap();
    let syntax = crate::frontend_fixture::parse_syntax_trees(&tokens).unwrap();
    let diagnostics = crate::resolution::test_support::resolve_complete(
        crate::resolution::ResolutionRequest::new(syntax),
    )
    .expect_err("data-owned provider machine must reject at resolution");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Resolution(
                    diagnostics::ResolutionRefusalKind::DataOwnedMachine,
                ))
                && diagnostic.message
                    == "a data declaration cannot own a machine; declare an ordinary static machine"
        }),
        "{diagnostics:?}"
    );
}

/// An inherited-only schema must not become an empty accepted supply merely
/// because its own declaration lists no machine signatures.
#[test]
fn an_unserved_inherited_whole_trait_supply_is_not_vacuously_accepted() {
    let text = "boundary trait Parent { machine go() reaches none; }
        boundary trait Service: Parent {}
        Native satisfies Service { machine go() reaches none {} }
        machine entry() {}";
    let error = supplied(text, "Service").unwrap_err();
    assert!(
        error.contains("whole-trait supply with inherited methods"),
        "{error}"
    );
}

/// A provider can keep its own ceilings while exceeding the contract it
/// supplies, on either axis, service reach or callback invocation.
///
/// Where its body makes the call that exceeds the requirement, either the
/// runtime body or the conformance witness rejects the excess reach or
/// synchronous invocation against the requirement ceiling.
///
/// Where the provider only declares the wider ceiling and its body makes no
/// such call, the production conformance witness, part 1, rejects the clause
/// that does not refine the requirement.
#[test]
fn conformance_witness_checks_reach_and_invocation_ceilings() {
    let program = |required: &str, body: &str| {
        format!(
            r#"
boundary trait Output {{}}
boundary trait Handler {{}}
boundary trait Console {{
    machine write(value: u32) reaches Output invokes Handler;
}}
boundary trait Service {{
    machine go(value: u32) -> u32 {required};
}}
Native satisfies Service {{
    machine go(value: u32) -> u32 reaches Output invokes Handler {{
        {body}
        value
    }}
}}
machine entry() {{ let reply: u32 = Service::go(3); }}
"#
        )
    };
    let calling = "Console::write(value);";
    supplied(
        &program("reaches Output invokes Handler", calling),
        "Service::go",
    )
    .unwrap();
    for (required, axis) in [
        ("reaches none invokes Handler", "reach"),
        ("reaches Output", "synchronous invocation"),
    ] {
        let rejection = supplied(&program(required, calling), "Service::go").unwrap_err();
        assert!(
            rejection.contains("rejected:") && rejection.contains("Native::go"),
            "{rejection}"
        );
        assert!(
            rejection.contains(if axis == "reach" { "Output" } else { "Handler" }),
            "{rejection}"
        );
        assert!(
            rejection.contains(axis) || rejection.contains("reaches `none`"),
            "{rejection}"
        );
        let declared = supplied(&program(required, ""), "Service::go").unwrap_err();
        assert!(declared.starts_with("part 1 rejected"), "{declared}");
        assert!(declared.contains(axis), "{declared}");
    }
}

/// The provider's machine is a root of the compilation beside the entry's
/// closure, and the compilation is accepted with its refinement proved,
/// whether the supply names the requirement or the whole trait.
#[test]
fn a_provider_that_refines_its_requirement_is_judged_as_a_root() {
    let text = program(CONTRACT, CONTRACT, "value + 1");
    for slot in ["Service::go", "Service"] {
        let machines = supplied(&text, slot).unwrap();
        assert!(
            machines
                .iter()
                .any(|machine| machine.ends_with("Native::go")),
            "{slot}: {machines:?}"
        );
    }
    // Without the supply the provider is no part of the compilation.
    let typed = crate::prepare_fixture(typed(&text));
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry(typed.trees())],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    let [Ok(RouteVerdict::Accepted(accepted))] = verdicts.as_slice() else {
        panic!("the entry closure alone is accepted: {verdicts:?}");
    };
    assert_eq!(accepted.elaboration.machines.len(), 1);
}

fn referenced_provider(contract: &str) -> String {
    format!(
        r#"
boundary trait Service {{
    machine go(value: u32) -> u32 {CONTRACT};
}}
machine provider_go(value: u32) -> u32 satisfies Service::go {contract} {{ value + 1 }}
Native satisfies Service {{
    Service::go = provider_go;
}}
machine entry() {{ let reply: u32 = Service::go(3); }}
"#
    )
}

#[test]
fn a_provider_supply_judges_the_existing_machine_selected_by_its_row() {
    let exact = referenced_provider(CONTRACT);
    let stricter = referenced_provider("requires value <= 5 ensures result <= 11 reaches none");
    let subjects = [Some(crate::tests::build_purpose::package())];
    for slot in ["Service::go", "Service"] {
        let machines = supplied_with_subjects(&exact, slot, &subjects).unwrap();
        assert_eq!(machines, ["entry", "provider_go"]);
        let rejected = supplied_with_subjects(&stricter, slot, &subjects).unwrap_err();
        assert!(rejected.starts_with("part 1 rejected:"), "{rejected}");
        assert!(rejected.contains("value <= 5"), "{rejected}");
    }
}

#[test]
fn a_named_provider_selection_needs_no_edge_on_its_machine() {
    let without_edge =
        |contract| referenced_provider(contract).replacen(" satisfies Service::go ", " ", 1);
    let plain = without_edge(CONTRACT);
    let stricter = without_edge("requires value <= 5 ensures result <= 11 reaches none");
    for slot in ["Service::go", "Service"] {
        assert_eq!(supplied(&plain, slot).unwrap(), ["entry", "provider_go"]);
        let rejection = supplied(&stricter, slot).unwrap_err();
        assert!(rejection.starts_with("part 1 rejected:"), "{rejection}");
        assert!(rejection.contains("value <= 5"), "{rejection}");
    }

    // The selected route limits its input to 5. A direct call still sees
    // the plain machine's own contract, which accepts input 7.
    let narrowed = plain.replacen(
        CONTRACT,
        "requires value <= 5 ensures result <= 11 reaches none",
        1,
    );
    let direct = narrowed.replace("Service::go(3)", "provider_go(7)");
    assert_eq!(
        supplied(&direct, "Service").unwrap(),
        ["entry", "provider_go"]
    );
    let routed = narrowed.replace("Service::go(3)", "Service::go(7)");
    let rejection = supplied(&routed, "Service").unwrap_err();
    assert!(
        rejection.starts_with(
            "part 0 rejected: cannot prove requires clause 1 of the called machine `go`:"
        ),
        "{rejection}"
    );
}

#[test]
fn a_provider_supply_requires_exactly_one_row_for_each_requirement() {
    let mut typed = typed(&referenced_provider(CONTRACT));
    let implementation = typed
        .tables
        .conformances
        .get_mut(typed.roots.conformances.start());
    let [row] = implementation.rows.as_slice() else {
        panic!("the source selects exactly one requirement row");
    };
    assert_eq!(
        row.source,
        crate::source_state::trait_definition::ConformanceRowSource::Reference
    );
    let supply = crate::lowering::Supply {
        slot: row.requirement,
        provider: implementation.symbol,
    };
    let row = row.clone();
    implementation.rows.clear();
    assert_eq!(
        supply.realization(&typed, supply.slot).unwrap_err(),
        "provider does not give the supplied requirement exactly one machine"
    );
    let implementation = typed
        .tables
        .conformances
        .get_mut(typed.roots.conformances.start());
    implementation.rows.extend([row.clone(), row]);
    assert_eq!(
        supply.realization(&typed, supply.slot).unwrap_err(),
        "provider does not give the supplied requirement exactly one machine"
    );
}

/// Each twin changes one clause of the provider or its body and leaves the
/// requirement alone. The entry's closure is the same accepted program in
/// every one; what fails is the provider.
#[test]
fn a_provider_that_does_not_refine_its_requirement_is_not_accepted() {
    // It demands more of its caller than the requirement lets it.
    let stricter = supplied(
        &program(
            CONTRACT,
            "requires value <= 5 ensures result <= 11 reaches none",
            "value + 1",
        ),
        "Service::go",
    )
    .unwrap_err();
    assert!(stricter.starts_with("part 1 rejected"), "{stricter}");
    // It promises less than the requirement promises its caller.
    let weaker = supplied(
        &program(
            CONTRACT,
            "requires value <= 10 ensures result <= 12 reaches none",
            "value + 2",
        ),
        "Service::go",
    )
    .unwrap_err();
    // The runtime body itself now owes the requirement's advertised
    // result <= 11, so it fails before its separate refinement witness.
    assert!(weaker.starts_with("part 0 rejected"), "{weaker}");
    assert!(weaker.contains("ensures contract"), "{weaker}");
    assert!(weaker.contains("result <= 11"), "{weaker}");
    // Its own body does not keep its own contract: the provider is judged
    // as a root, not taken at its word.
    let broken = supplied(&program(CONTRACT, CONTRACT, "value + 2"), "Service::go").unwrap_err();
    assert!(broken.starts_with("part 0 rejected"), "{broken}");
    // It reaches a service the requirement's `reaches none` excludes.
    let reaching = supplied(
        &program(
            CONTRACT,
            "requires value <= 10 ensures result <= 11 reaches Output",
            "Other::emit(value); value + 1",
        ),
        "Service::go",
    )
    .unwrap_err();
    assert!(reaching.contains("reach"), "{reaching}");
    // It may crash where the requirement says `crashes none`.
    let crashing = supplied(
        &program(
            CONTRACT,
            "requires value <= 10 ensures result <= 11 reaches none crashes Trap",
            "value + 1",
        ),
        "Service::go",
    )
    .unwrap_err();
    assert!(crashing.contains("crash"), "{crashing}");
}

/// A supply the route cannot pair with exactly one machine per requirement
/// is refused by name, never accepted unjudged.
#[test]
fn a_provider_cannot_supply_an_unrelated_trait_or_a_data_type() {
    let text = program(CONTRACT, CONTRACT, "value + 1");
    // Other's requirements belong to a different nominal trait application.
    let uncovered = supplied(&text, "Other").unwrap_err();
    assert!(
        uncovered.contains("supply lost its declaring trait application"),
        "{uncovered}"
    );
    // A data type is not a slot.
    let no_slot = supplied(&format!("data NotSlot {{}}\n{text}"), "NotSlot").unwrap_err();
    assert!(
        no_slot.contains("slot that is not a trait or one of its requirements"),
        "{no_slot}"
    );
}

#[test]
fn a_supplied_body_has_no_cached_or_selected_named_entry() {
    let text = program(CONTRACT, CONTRACT, "value + 1");
    // Supply roots are read before entry bodies. The provider is already
    // cached when this otherwise valid call tries to use its own name.
    let named = text.replace("Service::go(3)", "Native::go(3)");
    let refusal = supplied(&named, "Service").expect_err("a supplied body has no named entry");
    assert!(refusal.contains("rejected:"), "{refusal}");
    assert!(refusal.contains("Service::go"), "{refusal}");
    assert!(refusal.contains("Native::go"), "{refusal}");

    let typed = crate::prepare_fixture(typed(&text));
    let trees = typed.trees();
    let member = trees
        .machines()
        .iter()
        .find(|machine| trees.symbols.display_path(machine.symbol, "::") == "Native::go")
        .unwrap()
        .symbol;
    let supplies = [crate::lowering::Supply {
        slot: declared(trees, "Service"),
        provider: declared(trees, "Native"),
    }];
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[member],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &supplies,
            },
            terminal_codec::TerminalPublication::Portable,
        )
        .expect("fixture must lower to checker input")
        .program,
    );
    assert!(
        matches!(verdicts.as_slice(), [Ok(RouteVerdict::FallBack(refusal))]
        if refusal.detail.contains("boundary conformer is callable only through its provider slot")),
        "a provider cannot be selected as an ordinary named program entry"
    );
}

#[test]
fn a_unit_call_names_the_boundary_slot_for_a_supplied_provider() {
    let source = r#"
boundary trait Service { machine go() reaches none; }
Native satisfies Service { machine go() reaches none {} }
machine entry() { Service::go(); }
"#;
    supplied(source, "Service").expect("the unit call can use its supplied slot");
    let direct = source.replace("Service::go();", "Native::go();");
    let refusal = supplied(&direct, "Service").expect_err("a named provider has no unit entry");
    assert!(refusal.contains("rejected:"), "{refusal}");
    assert!(refusal.contains("Service::go"), "{refusal}");
    assert!(refusal.contains("Native::go"), "{refusal}");
}

#[test]
fn an_ordinary_policy_supply_checks_its_body_without_declaring_a_boundary() {
    let ordinary = |body| {
        program(CONTRACT, "", body)
            .replace("boundary trait Service", "trait Service")
            .replace("Service::go(3)", "Native::go(3)")
    };
    let accepted = supplied(&ordinary("value + 1"), "Service::go").unwrap();
    assert!(
        accepted
            .iter()
            .any(|machine| machine.ends_with("Native::go"))
    );
    let refused = supplied(&ordinary("value + 2"), "Service::go").unwrap_err();
    assert!(refused.contains("rejected"), "{refused}");
}

#[test]
fn a_provider_method_callback_contract_is_checked_contravariantly() {
    let source = |provider_limit: u64| {
        format!(
            r#"
data CallbackPublic<Value> = machine(argument: @Value, count: u64) -> bool
    requires count <= 512
    reaches none;
data CallbackProvider<Value> = machine(argument: @Value, count: u64) -> bool
    requires count <= {provider_limit}
    reaches none;
machine accept_small(argument: @u64, count: u64) -> bool
    requires count <= 512
    reaches none
{{ count <= $argument }}
boundary trait Service {{
    machine go<Value, const Callback: CallbackPublic<Value>>(value: @Value, limit: u64) -> bool
        requires limit <= 64
        reaches none;
}}
Native satisfies Service {{
    machine go<Value, const Callback: CallbackProvider<Value>>(value: @Value, limit: u64) -> bool
        requires limit <= 64
        reaches none
    {{ Callback(value, limit) }}
}}
machine entry() {{
    let item: u64 = 7;
    let _ok: bool = Service::go::<u64, accept_small>(@item, 12);
}}
"#
        )
    };
    let accepted = supplied(&source(64), "Service").expect(
        "a provider demanding a narrower callback precondition than the public requirement must pass",
    );
    assert!(
        accepted.iter().any(|machine| machine == "accept_small"),
        "{accepted:?}"
    );

    let refused = supplied(&source(1024), "Service").unwrap_err();
    assert!(
        refused.contains("Unproved") && refused.contains("the bounds do not decide the comparison"),
        "a provider allowing a weaker callback precondition (wider call domain) than the public requirement must be refused: {refused}"
    );
}

#[test]
fn a_provider_method_callback_preserves_its_invocation_lifetime_across_alpha_renaming() {
    let source = |provider_callback: &str| {
        format!(
            r#"
data Holder<'held> [copy] {{ reference: @'held u64; }}
machine pick<'call, Context [copy]>(context: Context, item: @'call u64) -> @'call u64 {{ item }}
data ContextApply<Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'fresh u64 reaches none;
data ContextApplyOuter<'outer, Context [copy]> = machine<'fresh>(environment: Context, value: @'fresh u64) -> @'outer u64 reaches none;
boundary trait Service {{
    machine go<'item, Context [copy], const Selected: ContextApply<Context>>(context: Context, item: @'item u64) -> @'item u64
        reaches none;
}}
Native satisfies Service {{
    machine go<'borrow, Environment [copy], const Callback: {provider_callback}>(environment: Environment, value: @'borrow u64) -> @'borrow u64
    {{ Callback(environment, value) }}
}}
machine relay<'call>(context: Holder<'call>, item: @'call u64) -> @'call u64 {{
    Service::go::<Holder<'call>, pick<Holder<'call>>>(context, item)
}}
machine entry() {{
    let left: u64 = 17;
    let right: u64 = 42;
    let holder: Holder = Holder {{ reference: @left }};
    let _picked: @u64 = relay(holder, @right);
}}
"#
        )
    };
    let accepted = supplied(&source("ContextApply<Environment>"), "Service").expect(
        "a provider callback with an invocation lifetime should pass across alpha renaming",
    );
    assert!(
        accepted.iter().any(|machine| machine.starts_with("pick")),
        "{accepted:?}"
    );

    let refused = supplied(
        &source("ContextApplyOuter<'borrow, Environment>"),
        "Service",
    )
    .unwrap_err();
    assert!(
        refused.contains("call that gives one lifetime two regions"),
        "a provider callback tying its result to an outer method lifetime instead of its invocation lifetime must be refused: {refused}"
    );
}

/// A provider that states `requires $chosen == 17` forwards to a private
/// helper, and the helper's read needs that fact. The provider's refinement
/// witness reads the helper's body again, and must give it the caller's fact
/// as the whole-program check does. The twin's helper selects the other
/// reference, about which no caller says anything.
#[test]
fn a_provider_passes_its_requirement_to_a_private_helper() {
    let text = r#"
boundary trait Service {
    machine go(chosen: @i64, spare: @i64) -> i64 requires $chosen == 17 reaches none;
}
Native satisfies Service {
    machine go(chosen: @i64, spare: @i64) -> i64 requires $chosen == 17 reaches none {
        apply(chosen, spare)
    }
}
machine choose() -> bool ensures result == true { true }
machine read_through(place: @i64) -> i64 requires $place == 17 { $place }
machine apply(chosen: @i64, spare: @i64) -> i64 {
    let joined: @i64 = match choose() {
        true -> chosen,
        false -> spare
    };
    read_through(joined)
}
machine entry() {
    let chosen: i64 = 17;
    let spare: i64 = 5;
    let reply: i64 = Service::go(@chosen, @spare);
}
"#;
    // The helper is private only in a package the compilation checks whole.
    let subjects = [Some(crate::tests::build_purpose::package())];
    supplied_with_subjects(text, "Service", &subjects)
        .expect("every call of the helper passes a reference to 17");
    let other = text
        .replace("true -> chosen,", "true -> spare,")
        .replace("false -> spare", "false -> chosen");
    let refused = supplied_with_subjects(&other, "Service", &subjects)
        .expect_err("no caller establishes `$spare == 17`");
    assert!(refused.contains("rejected"), "{refused}");
}

#[test]
fn a_provider_conformance_witness_infers_private_helper_inputs() {
    let source = |native_body: &str, sibling_body: &str| {
        format!(
            r#"
machine compute(counter: @mutable u64) -> u64
requires $counter == 0
{{
    $counter = $counter + 1;
    0
}}
machine apply(chosen: @mutable [i64; 2], other: @mutable [i64; 2], visits: @mutable u64) -> i64 {{
    let selected: @mutable i64 = match chosen[compute(visits)] {{
        17 -> @mutable chosen[0],
        _ -> @mutable other[0]
    }};
    $selected = 41;
    $selected
}}
boundary trait ComputedRootWrite {{
    machine write(chosen: @mutable [i64; 2], other: @mutable [i64; 2], visits: @mutable u64) -> i64
    requires $visits == 0
    reaches none;
}}
Native satisfies ComputedRootWrite {{
    machine write(chosen: @mutable [i64; 2], other: @mutable [i64; 2], visits: @mutable u64) -> i64
    requires $visits == 0
    reaches none {{
        {native_body}
    }}
}}
OtherTarget satisfies ComputedRootWrite {{
    machine write(chosen: @mutable [i64; 2], other: @mutable [i64; 2], visits: @mutable u64) -> i64
    requires $visits == 0
    reaches none {{
        {sibling_body}
    }}
}}
machine entry() {{
    let mutable chosen: [i64; 2] = [17, 5];
    let mutable other: [i64; 2] = [0, 8];
    let mutable visits: u64 = 0;
    let _written: i64 = ComputedRootWrite::write(@mutable chosen, @mutable other, @mutable visits);
}}
"#
        )
    };

    let subjects = [Some(crate::tests::build_purpose::package())];
    let accepted = supplied_with_subjects(
        &source(
            "apply(chosen, other, visits)",
            "apply(chosen, other, visits)",
        ),
        "ComputedRootWrite",
        &subjects,
    )
    .expect(
        "provider conformance witness should infer private helper inputs from its implementation",
    );
    assert!(
        accepted.iter().any(|machine| machine == "apply"),
        "{accepted:?}"
    );

    let broken_active = supplied_with_subjects(
        &source(
            "$visits = 1; apply(chosen, other, visits)",
            "apply(chosen, other, visits)",
        ),
        "ComputedRootWrite",
        &subjects,
    );
    assert!(
        broken_active.is_err(),
        "provider breaking the helper's required condition must be rejected: {broken_active:?}"
    );

    let broken_sibling = supplied_with_subjects(
        &source(
            "apply(chosen, other, visits)",
            "$visits = 1; apply(chosen, other, visits)",
        ),
        "ComputedRootWrite",
        &subjects,
    );
    assert!(
        broken_sibling.is_err(),
        "sibling provider breaking the shared helper's required condition must be rejected: {broken_sibling:?}"
    );
}
