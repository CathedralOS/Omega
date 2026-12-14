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
            "/../../../../../../../tests/fixtures/providers/run/target_selected_implementation/main.omg"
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
    let mut implementation = typed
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
    drop(implementation);
    assert_eq!(
        supply.realization(&typed, supply.slot).unwrap_err(),
        "provider does not give the supplied requirement exactly one machine"
    );
    let mut implementation = typed
        .tables
        .conformances
        .get_mut(typed.roots.conformances.start());
    implementation.rows.extend([row.clone(), row]);
    drop(implementation);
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
        matches!(verdicts.as_slice(), [Ok(RouteVerdict::Rejected { violations, .. })]
        if violations.iter().any(|violation| {
            violation
                .statement
                .contains("boundary conformer is callable only through its provider slot")
        })),
        "a provider cannot be selected as an ordinary named program entry: {verdicts:?}"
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

#[test]
fn provider_refinement_reads_applied_aliased_inherited_domains_and_generic_data() {
    // 1. Closed applied domain (`AtMost<10>`).
    let applied_domain = |provider_req: &str| {
        format!(
            r#"
domain<const Max: u32> u32::AtMost<Max> requires self <= Max;
boundary trait Service {{
    machine go(value: u32 in AtMost<10>) -> u32 ensures result <= 11 reaches none;
}}
Native satisfies Service {{
    machine go(value: u32 in AtMost<10>) -> u32 requires {provider_req} ensures result <= 11 reaches none {{
        (value as -AtMost<10>) + 1
    }}
}}
machine entry() {{
    let x: u32 = 4;
    let _reply: u32 = Service::go(x as +AtMost<10>);
}}
"#
        )
    };
    assert_eq!(
        supplied(&applied_domain("(value as -AtMost<10>) <= 10"), "Service").unwrap(),
        ["entry", "Native::go"]
    );
    let refused_applied =
        supplied(&applied_domain("(value as -AtMost<10>) <= 9"), "Service").unwrap_err();
    assert!(
        refused_applied.contains("cannot prove that requirement `go` implies")
            && refused_applied.contains("<= 9"),
        "stricter requirement on applied domain must be refused: {refused_applied}"
    );

    // 2. Domain alias (`Small = Positive & AtMostTen`) and inherited domain (`Nested::EvenSmall`).
    let aliased_and_inherited = |provider_req: &str| {
        format!(
            r#"
domain u32::Positive requires self >= 1;
domain u32::AtMostTen requires self <= 10;
domain u32::Small = u32::Positive & u32::AtMostTen;
domain u32::Nested requires self in Positive;
domain u32::Nested::EvenSmall requires self <= 8;
boundary trait Service {{
    machine go(a: u32 in Small, b: u32 in Nested::EvenSmall) -> u32 ensures result <= 18 reaches none;
}}
Native satisfies Service {{
    machine go(a: u32 in Small, b: u32 in Nested::EvenSmall) -> u32 requires {provider_req} ensures result <= 18 reaches none {{
        (a as -Small) + (b as -Nested::EvenSmall -Nested)
    }}
}}
machine entry() {{
    let a: u32 = 5;
    let b: u32 = 6;
    let _reply: u32 = Service::go(a as +Small, b as +Nested +Nested::EvenSmall);
}}
"#
        )
    };
    assert_eq!(
        supplied(
            &aliased_and_inherited(
                "(a as -Small) >= 1 && (a as -Small) <= 10 && (b as -Nested::EvenSmall -Nested) >= 1 && (b as -Nested::EvenSmall -Nested) <= 8"
            ),
            "Service",
        )
        .unwrap(),
        ["entry", "Native::go"]
    );
    let refused_inherited = supplied(
        &aliased_and_inherited("(b as -Nested::EvenSmall -Nested) <= 7"),
        "Service",
    )
    .unwrap_err();
    assert!(
        refused_inherited.contains("cannot prove that requirement `go` implies")
            && refused_inherited.contains("<= 7"),
        "stricter requirement on inherited domain must be refused: {refused_inherited}"
    );

    // 3. Transparent type alias (`PosU32`) and closed generic data (`Bounded<10>`).
    let alias_and_generic_data = |provider_req: &str| {
        format!(
            r#"
domain u32::Positive requires self >= 1;
data PosU32 = u32 in Positive;
data Bounded<const Limit: u32> requires self.value <= Limit {{
    value: u32;
}}
boundary trait Service {{
    machine go(a: PosU32, b: Bounded<10>) -> u32 ensures result >= 1 reaches none;
}}
Native satisfies Service {{
    machine go(a: PosU32, b: Bounded<10>) -> u32 requires {provider_req} ensures result >= 1 reaches none {{
        a as -Positive
    }}
}}
machine entry() {{
    let a: u32 = 3;
    let b: Bounded<10> = Bounded::<10> {{ value: 7 }};
    let _reply: u32 = Service::go(a as +Positive, b);
}}
"#
        )
    };
    assert_eq!(
        supplied(
            &alias_and_generic_data("(a as -Positive) >= 1 && b.value <= 10"),
            "Service",
        )
        .unwrap(),
        ["entry", "Native::go"]
    );
    let refused_generic = supplied(&alias_and_generic_data("b.value <= 9"), "Service").unwrap_err();
    assert!(
        refused_generic.contains("cannot prove that requirement `go` implies")
            && refused_generic.contains("b.value <= 9"),
        "stricter requirement on closed generic data must be refused: {refused_generic}"
    );
}

#[test]
fn non_trait_boundary_machine_provider_sets_absent_applications_and_passes_wire_validation() {
    let source = r#"
boundary trait Compute {
    machine run(value: u32) -> u32 reaches none;
}
Native satisfies Compute {
    machine run(value: u32) -> u32 reaches none {
        value
    }
}
machine entry() -> u32 {
    Compute::run(7)
}
"#;
    let typed = crate::prepare_fixture(crate::tests::build_purpose::frontier_with_core(
        source,
        "machine builder() {}",
        source_provenance::DependencyScope::Product,
        &[],
    ));
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "entry");
    let mut prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::tests::build_purpose::roster(
            &[entry],
            &[Some(crate::tests::build_purpose::package())],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Portable,
    )
    .expect("fixture must lower to checker input");

    // First verify the trait control emits non-absent trait applications and passes validation.
    let mut trait_verdicts = crate::judge_compilation(prepared.program.clone());
    let trait_accepted = match trait_verdicts.remove(0) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("expected trait entry acceptance, got {other:?}"),
    };
    let trait_module = &trait_accepted.elaboration.module;
    let trait_candidate = trait_module
        .interfaces
        .provider_candidates
        .iter()
        .find(|candidate| {
            trait_module
                .boundary_machine(candidate.boundary)
                .is_some_and(|boundary| {
                    boundary.kind == terminal_psi::BoundaryRequirementKind::Trait
                })
        })
        .expect("expected a trait provider candidate");
    assert!(!trait_candidate.declaration_application.is_absent());
    assert!(!trait_candidate.receiving_application.is_absent());

    // Now switch the lowered boundary requirement to a non-trait machine requirement
    // (as with target-realized `F64::multiply_then_add`) and verify both applications
    // are emitted as ABSENT and pass wire + artifact validation.
    let terminal_check_tables::TerminalCompilation::Prepared(compilation) = &mut prepared.program
    else {
        panic!("expected prepared compilation");
    };
    let closure = compilation
        .closure
        .as_mut()
        .expect("closure must be elaborated");
    for boundary in &mut closure.module.interfaces.boundary_machines {
        boundary.kind = terminal_psi::BoundaryRequirementKind::Machine;
        boundary.owning_service = None;
    }

    let mut verdicts = crate::judge_compilation(prepared.program);
    let accepted = match verdicts.remove(0) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("expected entry acceptance, got {other:?}"),
    };
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
        "all routes should be accepted: {verdicts:?}"
    );
    let module = &accepted.elaboration.module;
    let non_trait_candidate = module
        .interfaces
        .provider_candidates
        .iter()
        .find(|candidate| {
            module
                .boundary_machine(candidate.boundary)
                .is_some_and(|boundary| {
                    boundary.kind != terminal_psi::BoundaryRequirementKind::Trait
                })
        })
        .expect("expected a non-trait boundary machine provider candidate");
    assert!(
        non_trait_candidate.declaration_application.is_absent(),
        "non-trait provider must omit declaration_application"
    );
    assert!(
        non_trait_candidate.receiving_application.is_absent(),
        "non-trait provider must omit receiving_application"
    );
    assert!(
        non_trait_candidate.receiving_region_arguments.is_empty(),
        "non-trait provider must have empty receiving_region_arguments"
    );

    let wire_bytes = terminal_codec::encode_module(module).expect("terminal module encodes");
    terminal_codec::decode_module(&wire_bytes)
        .expect("wire inspection must accept non-trait provider");
    let closed = terminal_codec::ClosedTerminalModule::new(module.clone())
        .expect("closed terminal module encodes");
    terminal_codec::ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes())
        .expect("independent artifact receiving must accept non-trait provider");
}
