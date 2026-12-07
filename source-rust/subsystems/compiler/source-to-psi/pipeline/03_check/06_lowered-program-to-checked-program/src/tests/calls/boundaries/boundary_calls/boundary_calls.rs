//! Interface contracts must survive ordinary source preparation and the
//! actual call, including its borrowed inputs. These tests do not install a
//! provider or claim native execution.

mod installed_interrupts;

use crate::tests::*;
use std::sync::Arc;

pub(in crate::tests) fn typed(text: &str) -> crate::source_state::TypedTrees {
    try_typed(text).expect("boundary-call fixture must pass source typing")
}

pub(in crate::tests) fn try_typed(
    text: &str,
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    // The boundary belongs to this fixture's user package. Its declared
    // owner is required by ordinary header publication; it grants no
    // toolchain identity or provider-execution authority.
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xbc; 32])
        .expect("nonempty fixture package identity");
    try_typed_in_package(text, Some(package))
}

fn try_typed_in_package(
    text: &str,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            "boundary_calls/source.omg".into(),
            text,
            "boundary_calls".into(),
            package,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .unwrap();
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
    let indexing_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/collections/indexing.omg"
    ));
    let indexing_source = sources
        .add_checked_instance(
            "core/collections/indexing.omg".into(),
            indexing_text,
            "core".into(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let indexing_tokens = crate::frontend_fixture::Lexer::new(indexing_text)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, indexing_source, &indexing_tokens).unwrap();
    let core_root = std::path::PathBuf::from("core");
    let has_numeric_policy = text.contains("numeric_policy")
        || text.contains("use {omega}/language/core/memory/layout.omg");
    if has_numeric_policy {
        for (rel, core_text) in [
            (
                "numeric/integer.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/numeric/integer.omg"
                )),
            ),
            (
                "numeric/numeric_policy.omg",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/numeric/numeric_policy.omg"
                )),
            ),
        ] {
            let core_source = sources
                .add_checked_instance(
                    core_root.join(rel),
                    core_text,
                    core_root.clone(),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let core_tokens = crate::frontend_fixture::Lexer::new(core_text)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, core_source, &core_tokens).unwrap();
        }
    }
    if text.contains("use {omega}/language/core/memory/layout.omg") {
        macro_rules! core_file {
            ($file:literal) => {
                (
                    concat!("core/", $file),
                    include_str!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../../../../source/library/core/",
                        $file
                    )),
                )
            };
        }
        for (path, core_text) in [
            core_file!("memory/access.omg"),
            core_file!("proof/algebra.omg"),
            core_file!("memory/content.omg"),
            core_file!("hardware/device.omg"),
            core_file!("memory/extent.omg"),
            core_file!("proof/foundation.omg"),
            core_file!("memory/layout.omg"),
            core_file!("math/nat.omg"),
            core_file!("types/option.omg"),
            core_file!("types/reflect.omg"),
            core_file!("memory/run.omg"),
        ] {
            let core_source = sources
                .add_checked_instance(
                    path.into(),
                    core_text,
                    "core".into(),
                    None,
                    source_admission::SourceOrigin::Toolchain,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let core_tokens = crate::frontend_fixture::Lexer::new(core_text)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, core_source, &core_tokens).unwrap();
        }
    }
    let top_level_bindings = if has_numeric_policy {
        crate::resolution::test_support::fixture_local_and_core_imports(
            &syntax, &sources, &core_root,
        )
    } else {
        Vec::new()
    };
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings,
            retained_base: None,
        })
        .unwrap();
    let mut typed = crate::typing::lower_symbol_resolved_trees(&resolved)?;
    populate_issued_by_plans(&mut typed)?;
    Ok(typed)
}

/// Stage 06 sits below `source-compiler`, whose driver runs compile-time Psi
/// evaluation of `AccessPolicy::plan`. Unit tests inside stage 06 that author
/// `access |layout|::IssuedBy<...>` or `IssuedByAny<N, [...]>` populate the
/// resulting `CheckedDomainAccessPlan` directly from the typed callable
/// reflection operands so they exercise the same `DomainIssuance::Only` paths
/// without introducing a cyclic dependency on `source-compiler`.
pub(in crate::tests) fn populate_issued_by_plans(
    typed: &mut crate::source_state::TypedTrees,
) -> Result<(), diagnostics::Diagnostic> {
    use crate::source_state::domain::{
        AccessPlanJudgment, CheckedDomainAccessPlan, CheckedIssuance,
    };
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::TypeReferenceNode;
    use source_declarations::DomainEstablishmentRoute;

    let mut updates = Vec::new();
    for (handle, domain) in typed.domain_definitions.iter() {
        let Some(policy) = &domain.access_policy else {
            continue;
        };
        if !matches!(policy.plan, AccessPlanJudgment::Unevaluated) {
            continue;
        }
        let policy_name = policy
            .selection
            .path
            .last()
            .and_then(|segment| segment.as_str().rsplit("::").next())
            .unwrap_or("");
        if policy_name != "IssuedBy" && policy_name != "IssuedByAny" {
            continue;
        }
        let Some(application) = &policy.selection.application else {
            continue;
        };
        let route_expr_index = if policy_name == "IssuedBy" { 0 } else { 1 };
        let Some(arg) = application.arguments.get(route_expr_index) else {
            continue;
        };
        let TypeReferenceNode::ConstExpression(expr) = typed
            .type_reference_table
            .type_reference(arg.type_reference)
        else {
            continue;
        };
        let mut call_exprs = Vec::new();
        match typed.expression_table.expression(*expr) {
            ExpressionNode::ArrayLiteral(elements) => {
                call_exprs.extend_from_slice(typed.expression_table.expression_handles(*elements));
            }
            ExpressionNode::Call(_) => call_exprs.push(*expr),
            _ => continue,
        }
        let mut routes = Vec::new();
        for call_expr in call_exprs {
            let ExpressionNode::Call(call) = typed.expression_table.expression(call_expr) else {
                continue;
            };
            let [operand_expr] = typed.expression_table.expression_handles(call.arguments) else {
                continue;
            };
            let Ok(selected) = typed.declaration_operand_from_expression(*operand_expr) else {
                continue;
            };
            if let Some((trait_def, requirement)) = typed.trait_machine_signature(selected.symbol) {
                if trait_def.is_boundary {
                    routes.push(DomainEstablishmentRoute::BoundaryRequirement {
                        boundary_trait: trait_def.symbol,
                        requirement: requirement.symbol,
                    });
                } else {
                    routes.push(DomainEstablishmentRoute::CheckedRequirement {
                        trait_definition: trait_def.symbol,
                        requirement: requirement.symbol,
                    });
                }
            } else if let Some(machine) = typed
                .machine_by_symbol(selected.symbol)
                .or_else(|| typed.machine_holding_state(selected.symbol))
            {
                if !machine.satisfies.is_empty()
                    || typed
                        .owned_conformance_realization(machine.symbol)
                        .is_some()
                {
                    return Err(diagnostics::Diagnostic::error(
                        "a callable description cannot select a declared conformer; name its requirement instead",
                    ));
                }
                routes.push(DomainEstablishmentRoute::ExactMachine {
                    machine: machine.symbol,
                });
            }
        }
        updates.push((handle, domain.symbol, domain.target_type, routes));
    }
    for (handle, domain_symbol, target_type, routes) in updates {
        let query =
            crate::source_state::reflection::construction::SchemaQuery::Authored(domain_symbol);
        let schema_type = match typed.type_reference_table.type_reference(target_type) {
            TypeReferenceNode::FixedArray { element_type, .. } => *element_type,
            _ => target_type,
        };
        let Ok(schema) =
            crate::source_state::reflection::construction::construct_semantic_schema_graph_for_type(
                typed,
                schema_type,
                query,
            )
        else {
            continue;
        };
        if let Some(policy) = &mut typed.domain_definitions.get_mut(handle).access_policy {
            policy.plan = AccessPlanJudgment::Checked(CheckedDomainAccessPlan {
                plan_machine: symbols::SymbolHandle::invalid(),
                normalized: access_admission::AccessPlan {
                    schema,
                    issuance: Some(Vec::new()),
                    readers: Vec::new(),
                    writers: Vec::new(),
                    observations: Vec::new(),
                    reach: Default::default(),
                },
                issuance: CheckedIssuance::Only(routes),
            });
        }
    }
    Ok(())
}

pub(in crate::tests) fn entry(typed: &crate::source_state::TypedTrees) -> symbols::SymbolHandle {
    typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "entry")
        .unwrap()
        .symbol
}

pub(in crate::tests) fn invocation(
    typed: crate::source_state::TypedTrees,
) -> Checked<crate::lowering::Elaboration> {
    lower_boundary(typed, terminal_codec::TerminalPublication::Invocation)
}

pub(in crate::tests) fn lower_boundary(
    typed: crate::source_state::TypedTrees,
    publication: terminal_codec::TerminalPublication,
) -> Checked<crate::lowering::Elaboration> {
    // These are the package's actual declarations in this invocation's
    // activation scope. No provider is installed or executed by the test.
    let entry = entry(&typed);
    let frozen: crate::source_state::FrozenTypedTrees = typed.into();
    crate::lowering::elaborate_for(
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
        publication,
    )
}

fn boundary_source(reach: &str, actual: u32) -> String {
    format!(
        r#"
boundary trait Probe {{
    machine read(value: u32) -> u32
    {reach}
    requires value <= 10
    ensures result <= 10
;
}}
machine entry() -> u32 {{ Probe::read({actual}) }}
"#
    )
}

fn boundary(reach: &str, actual: u32) -> Checked<crate::lowering::Elaboration> {
    let typed = typed(&boundary_source(reach, actual));
    invocation(typed)
}

/// Judge the exported entry and every declaration owned by the same package.
fn judge_boundary_package(source: &str) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xbc; 32]).unwrap();
    let trees = try_typed_in_package(source, Some(package)).unwrap();
    let entry = entry(&trees);
    let prepared = crate::preparation::prepare_typed_trees(trees, &[], &[]).unwrap();
    let lowered = crate::lowering::prepare_compilation(
        &prepared,
        crate::lowering::Compilation {
            entries: &[entry],
            subjects: &[Some(package)],
            purpose: source_provenance::DependencyScope::Product,
            declaration_metadata: &[],
            selected: &[],
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap();
    crate::judge_compilation(lowered.program)
}

#[test]
fn a_named_boundary_operator_checks_the_contract_of_its_trait_member() {
    let source = r#"
data Meter [copy] { raw: u32; }
boundary trait Ops {
    machine + sum(left: Meter, right: Meter) -> u32 reaches none
        ensures result == 12u32;
}
machine add(left: Meter, right: Meter) -> u32 satisfies Ops::sum { 12u32 }
Choice satisfies Ops { Ops::sum = add; }
machine entry() -> u32 ensures result == 12u32 {
    Ops::sum(Meter { raw: 9u32 }, Meter { raw: 3u32 })
}
"#;
    let accepted = judge_boundary_package(source);
    assert!(
        accepted
            .iter()
            .all(|row| matches!(row, Ok(RouteVerdict::Accepted(_)))),
        "{accepted:?}"
    );
    let refused = judge_boundary_package(&source.replace("{ 12u32 }", "{ 0u32 }"));
    assert!(
        refused.iter().any(|row| matches!(row, Ok(RouteVerdict::Rejected { unproved, .. })
            if unproved.iter().any(|item| matches!(item.kind, ObligationKind::NormalGuarantee { .. })))),
        "{refused:?}"
    );
}

#[test]
fn a_record_index_and_a_machine_argument_name_the_same_enum_case() {
    let source =
        include_str!("../../../../../tests/fixtures/enum_case_record_index/pass/matching/main.omg");
    let check = |source: &str| {
        let prepared = crate::preparation::prepare_typed_trees(typed(source), &[], &[]).unwrap();
        judge(invocation(prepared.into_inner()))
    };
    let positive = check(source);
    assert!(
        matches!(positive, Ok(RouteVerdict::Accepted(_))),
        "{positive:?}"
    );
    let negative = source.replace("read::<Mode::Fixed>", "read::<Mode::Split>");
    let negative = check(&negative);
    assert!(
        matches!(negative, Ok(RouteVerdict::Rejected { .. })),
        "{negative:?}"
    );
}

#[test]
fn a_forwarded_operation_record_keeps_its_complete_schema() {
    let source = r"
trait Factory<T> { machine make() -> T reaches none; }
Words satisfies Factory<u32> { machine make() -> u32 reaches none { 7u32 } }
Flags satisfies Factory<bool> { machine make() -> bool reaches none { true } }
data Slot<T, const Ops: Factory<T>> { value: T; }
data Bundle<T, const Active: Factory<T>> { slot: Slot<T, Active>; }
machine entry(box: Bundle<u32, Words>) -> u32 { box.slot.value }
";
    let prepared = crate::preparation::prepare_typed_trees(typed(source), &[], &[]).unwrap();
    let verdict = judge(invocation(prepared.into_inner())).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let wrong = source.replace("Bundle<u32, Words>", "Bundle<u32, Flags>");
    let error = try_typed(&wrong).expect_err("Flags provides Factory<bool>");
    assert!(
        error
            .message
            .contains("does not supply the declared `Factory` application of `Bundle`"),
        "{}",
        error.message
    );
}

#[test]
fn record_indices_and_static_machine_arguments_require_a_complete_case_of_the_carrier() {
    let declarations = "data Mode [copy] { case Fixed; case Split; case Sized(bytes:u32); }
        data Other [copy] { case Fixed; }
        data Restricted [copy] requires self in Restricted::Allowed { case Allowed; case Denied; }
        const page: Mode = Mode::Sized { bytes: 4096u32 };";
    let record = "data Packet<const M: CARRIER> { value:u32; }
        machine entry(packet: Packet<ARGUMENT>) -> u32 { packet.value }";
    let machine = "machine read<const M: CARRIER>() -> u32 { 7 }
        machine entry() -> u32 { read::<ARGUMENT>() }";
    for use_site in [record, machine] {
        for (carrier, argument, accepted) in [
            ("Mode", "Mode::Fixed", true),
            ("Mode", "Mode::Split", true),
            ("Mode", "page", true),
            ("Mode", "Mode::Sized", false),
            ("Mode", "Other::Fixed", false),
            ("Restricted", "Restricted::Allowed", false),
            ("Restricted", "Restricted::Denied", false),
        ] {
            let use_site = use_site
                .replace("CARRIER", carrier)
                .replace("ARGUMENT", argument);
            let source = format!("{declarations}\n{use_site}");
            let result = try_typed(&source)
                .map_err(|error| error.message)
                .and_then(|typed| {
                    crate::preparation::prepare_typed_trees(typed, &[], &[])
                        .map_err(|errors| format!("{errors:?}"))
                })
                .and_then(|prepared| {
                    judge(invocation(prepared.into_inner())).map_err(|error| format!("{error:?}"))
                });
            assert_eq!(
                matches!(result, Ok(RouteVerdict::Accepted(_))),
                accepted,
                "{use_site}: {result:?}"
            );
        }
    }
}

#[test]
fn a_boundary_call_selects_its_structural_const_by_value() {
    let source = r#"
        data Storage [copy] { case Fixed; case Split; }
        const fixed_plan: Storage = Storage::Fixed;
        data WorkerFn<T> = machine(value: T) -> T reaches none;
        boundary trait Runtime {
            machine register<T, const Worker: WorkerFn<T>, const Plan: Storage>(value: T) -> T
            ensures true reaches none;
        }
        machine worker(value: u32) -> u32 reaches none { value }
        machine entry() -> u32 reaches Runtime invokes Runtime {
            let first: u32 = Runtime::register::<u32, worker, Storage::Fixed>(3u32);
            let second: u32 = Runtime::register::<u32, worker, fixed_plan>(first);
            Runtime::register::<u32, worker, Storage::Split>(second)
        }
    "#;
    let mut verdicts = judge_boundary_package(source).into_iter();
    let Ok(RouteVerdict::Accepted(accepted)) = verdicts.next().unwrap() else {
        panic!("closed boundary calls must type-check");
    };
    let checks = verdicts.collect::<Vec<_>>();
    assert!(
        !checks.is_empty(),
        "the package must also check the generic declaration"
    );
    for verdict in checks {
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "{verdict:?}"
        );
    }
    let publication = accepted.publish().unwrap();
    let reopened =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&publication.artifact.to_bytes())
            .unwrap();
    let module = reopened.semantic_module();
    let [first, second] = module.interfaces.boundary_machines.as_slice() else {
        panic!("two distinct storage values must publish exactly two requirements");
    };
    let arguments = |requirement: &terminal_psi::BoundaryMachineDeclaration| {
        let declaration = requirement.declaration.as_ref().unwrap();
        let [
            terminal_psi::ClosedReachArgument::Type(_),
            worker @ terminal_psi::ClosedReachArgument::Machine { .. },
            terminal_psi::ClosedReachArgument::Const(plan),
        ] = declaration.method_arguments.as_slice()
        else {
            panic!("incomplete requirement application")
        };
        (worker.clone(), *plan)
    };
    let (first_worker, first_plan) = arguments(first);
    let (second_worker, second_plan) = arguments(second);
    assert_eq!(first_worker, second_worker);
    assert_ne!(first_plan, second_plan);
    let calls: Vec<_> = module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter_map(|operation| match operation.kind {
            terminal_psi::OperationKind::BoundaryCall { boundary, .. } => Some(boundary),
            _ => None,
        })
        .collect();
    let [direct, alias, alternate] = calls.as_slice() else {
        panic!("expected all three calls");
    };
    assert_eq!(direct, alias);
    assert_ne!(direct, alternate);
}

#[test]
fn a_record_index_retains_a_closed_enum_case_across_a_call() {
    let source = r#"
        data Mode [copy] { case Fixed; case Split; }
        data Slot<const Plan: Mode> { value: u32; }
        machine observe(value: @Slot<Mode::Fixed>) -> u32 { value.value }
        machine entry(input: @Slot<Mode::Fixed>) -> u32 { observe(input) }
    "#;
    let result = judge_boundary_package(source);
    assert!(!result.is_empty());
    assert!(
        result
            .iter()
            .all(|v| matches!(v, Ok(RouteVerdict::Accepted(_)))),
        "{result:?}"
    );
    let wrong = source.replace(
        "entry(input: @Slot<Mode::Fixed>",
        "entry(input: @Slot<Mode::Split>",
    );
    let negative = judge_boundary_package(&wrong);
    assert!(
        negative.iter().any(
            |v| matches!(v, Ok(RouteVerdict::Rejected { violations, .. }) if !violations.is_empty())
        ),
        "{negative:?}"
    );
}

#[test]
fn a_generic_boundary_caller_forwards_its_plan_and_checks_the_worker() {
    let source = r#"
        data Storage [copy] { case Fixed; case Split; }
        data WorkerFn<T> = machine(value: T) -> T reaches none;
        boundary trait Runtime {
            machine register<T, const Worker: WorkerFn<T>, const Plan: Storage>(value: T) -> T
            ensures true reaches none;
        }
        machine worker(value: u32) -> u32 reaches none { value }
        machine schedule<T, const Candidate: WorkerFn<T>, const Plan: Storage>(value: T) -> T
        reaches Runtime invokes Runtime {
            Runtime::register::<T, Candidate, Plan>(value)
        }
        machine entry() -> u32 reaches Runtime invokes Runtime {
            let first: u32 = schedule::<u32, worker, Storage::Fixed>(3u32);
            schedule::<u32, worker, Storage::Split>(first)
        }
    "#;
    let verdicts = judge_boundary_package(source);
    assert!(
        verdicts.len() >= 3,
        "caller, wrapper, and boundary declaration"
    );
    for verdict in verdicts {
        assert!(
            matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "{verdict:?}"
        );
    }

    // An unused generic wrapper still owes the required callback contract.
    let negative = source.split("machine schedule").next().unwrap().replace(
        "machine worker(value: u32) -> u32 reaches none",
        "machine worker(value: u32) -> u32 requires value == 3 reaches none",
    ) + r#"
        machine schedule<const Plan: Storage>(value: u32) -> u32
        reaches Runtime invokes Runtime {
            Runtime::register::<u32, worker, Plan>(value)
        }
        machine entry() -> u32 reaches none { 0u32 }
    "#;
    let verdicts = judge_boundary_package(&negative);
    assert!(matches!(
        verdicts.first(),
        Some(Ok(RouteVerdict::Accepted(_)))
    ));
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
            Err(crate::CompilationRefusal::Elaboration(refusal))
            if refusal.detail.contains("cannot prove the input precondition of `worker`")
        )),
        "{verdicts:?}"
    );
}

#[test]
fn a_boundary_call_checks_the_requested_machine_at_its_closed_contract() {
    let source = r#"
        data WorkerFn<T> = machine(value: T) -> T reaches none;
        boundary trait Runtime {
            machine register<T, const Worker: WorkerFn<T>>(value: T) -> T
            ensures true reaches none;
        }
        machine worker(value: u32) -> u32 reaches none { value }
        machine entry() -> u32 reaches Runtime invokes Runtime {
            Runtime::register::<u32, worker>(3u32)
        }
    "#;
    let publish = |source: &str, selected: &str| {
        let prepared = crate::preparation::prepare_typed_trees(typed(source), &[], &[])
            .unwrap()
            .into_inner();
        let symbol = prepared
            .machines()
            .iter()
            .find(|m| m.name.as_str() == selected)
            .unwrap()
            .symbol;
        let expected = prepared
            .normalized_hermetic_symbol_identity(symbol)
            .unwrap();
        let verdict = judge(lower_boundary(
            prepared,
            terminal_codec::TerminalPublication::Portable,
        ))
        .unwrap();
        let RouteVerdict::Accepted(accepted) = verdict else {
            panic!("{verdict:?}")
        };
        let publication = accepted.publish().unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&publication.artifact.to_bytes())
                .unwrap();
        let module = artifact.semantic_module();
        let [boundary] = module.interfaces.boundary_machines.as_slice() else {
            panic!("expected one applied requirement")
        };
        let declaration = boundary.declaration.as_ref().unwrap();
        let [
            terminal_psi::ClosedReachArgument::Type(_),
            worker @ terminal_psi::ClosedReachArgument::Machine {
                identity,
                contract_commitment,
            },
        ] = declaration.method_arguments.as_slice()
        else {
            panic!(
                "lost the selected machine: {:?}",
                declaration.method_arguments
            )
        };
        assert_eq!(module.identities.text(*identity), Some(expected.as_str()));
        let selected = module
            .machines
            .iter()
            .find(|body| {
                body.declaration
                    .as_ref()
                    .is_some_and(|d| d.semantic_declaration == *identity)
            })
            .unwrap();
        assert_eq!(
            worker.checked_body(module, selected.id).map(|body| body.id),
            Some(selected.id)
        );
        let wrong = module
            .machines
            .iter()
            .find(|body| body.id != selected.id)
            .unwrap();
        assert!(worker.checked_body(module, wrong.id).is_none());
        // Even with the same ID, signature and contract, swapping just the
        // declaration must not let another producer answer for this worker.
        let mut replaced = module.clone();
        replaced
            .machines
            .iter_mut()
            .find(|body| body.id == selected.id)
            .unwrap()
            .contract
            .declaration
            .as_mut()
            .unwrap()
            .semantic_declaration = wrong.declaration.as_ref().unwrap().semantic_declaration;
        assert!(worker.checked_body(&replaced, selected.id).is_none());
        let mut changed_contract = *contract_commitment;
        changed_contract[0] ^= 1;
        let changed = terminal_psi::ClosedReachArgument::Machine {
            identity: *identity,
            contract_commitment: changed_contract,
        };
        assert!(changed.checked_body(module, selected.id).is_none());
        declaration
            .source
            .specialization
            .as_ref()
            .unwrap()
            .commitment
    };
    let alternate = source.replace(
        "machine entry",
        "machine alternate(value: u32) -> u32 reaches none { value } machine entry",
    );
    assert_ne!(
        publish(&alternate, "worker"),
        publish(
            &alternate.replace("u32, worker>", "u32, alternate>"),
            "alternate"
        )
    );

    for (program, expected) in [
        (
            source.replace(
                "machine worker(value: u32) -> u32",
                "machine worker(value: bool) -> bool",
            ),
            "formal or result shape differs",
        ),
        (
            source.replace(
                "machine worker(value: u32) -> u32 reaches none",
                "machine worker(value: u32) -> u32 requires value == 3 reaches none",
            ),
            "cannot prove the input precondition of `worker`",
        ),
    ] {
        let prepared = crate::preparation::prepare_typed_trees(typed(&program), &[], &[]).unwrap();
        let failure = judge(invocation(prepared.into_inner())).unwrap_err();
        assert!(failure.detail.contains(expected), "{failure:?}");
    }
}

#[test]
fn matching_literal_domain_indices_survive_publication() {
    let round_trip = |input: &str, output: &str| {
        let text = format!(
            "const KEY: u8 = 4u8; domain<const N: u8> u32::At<N>; \
             machine entry(value: u32 in At<{input}>) -> u32 in At<{output}> {{ value }}"
        );
        let prepared = crate::preparation::prepare_typed_trees(typed(&text), &[], &[]).unwrap();
        judge(invocation(prepared.into_inner()))
    };
    for (input, output) in [("4", "4u8"), ("KEY", "4"), ("4", "KEY")] {
        match round_trip(input, output) {
            Ok(RouteVerdict::Accepted(_)) => {}
            other => panic!("{input} to {output}: {other:?}"),
        }
    }
    let mismatch = round_trip("4", "5").unwrap();
    assert!(
        matches!(mismatch, RouteVerdict::Rejected { .. }),
        "{mismatch:?}"
    );
}

#[test]
fn a_source_boundary_requires_an_explicit_reach_ceiling() {
    let text = boundary_source("", 7);
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add("boundary_calls/omitted.omg".into(), text.clone())
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(&text)
        .tokenize()
        .unwrap();
    let refusal = match crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens) {
        Ok(_) => panic!("an open boundary reach contract must refuse"),
        Err(refusal) => refusal,
    };
    assert_eq!(
        refusal.message,
        "boundary trait method `Probe::read` must declare an explicit `reaches` clause (use `reaches none` for pure methods)"
    );
    let elaboration = boundary("reaches none", 7).unwrap();
    assert_eq!(elaboration.module.interfaces.boundary_machines.len(), 1);
    let boundary = &elaboration.module.interfaces.boundary_machines[0];
    assert!(boundary.owning_service.is_some());
    assert!(boundary.fixed_service_reach.is_empty());
    assert!(boundary.published_service_ceiling.is_empty());
}

#[test]
fn source_boundary_calls_keep_their_actual_input_obligations() {
    assert!(matches!(
        judge(boundary("reaches none", 7)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let verdict = judge(boundary("reaches none", 11)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{verdict:?}"
    );
}

const STRUCTURAL_BOUNDARY_SOURCE: &str = r#"
data Ticket [copy] { number: u32; }
domain Ticket::Stamped;
domain Ticket::Other;
data Envelope [copy] { left: Ticket in Stamped; right: Ticket in Other; }
domain Envelope::Ready;
domain Envelope::OtherReady;
boundary trait Probe {
    machine read(ordinal: u32, packet: Envelope in Ready) -> u32 reaches none;
}
machine entry(packet: Envelope in Ready, bare: Envelope,
    other: Envelope in OtherReady) -> u32 {
    Probe::read(0u32, packet)
}
"#;

fn structural_boundary() -> crate::lowering::Elaboration {
    invocation(typed(STRUCTURAL_BOUNDARY_SOURCE)).unwrap()
}

#[test]
fn boundary_formal_domains_reuse_the_exact_input_type() {
    for projected in [false, true] {
        let mut elaboration = structural_boundary();
        let [boundary] = elaboration
            .module
            .interfaces
            .boundary_machines
            .as_mut_slice()
        else {
            panic!("the source calls one boundary");
        };
        let [formal] = boundary.structural_parameters.as_slice() else {
            panic!("the boundary has one structural formal");
        };
        assert_eq!(
            boundary.parameter_order,
            [
                terminal_psi::BoundaryParameterKind::Scalar,
                terminal_psi::BoundaryParameterKind::Structural
            ]
        );
        assert_eq!(boundary.requires.len(), 1);
        assert_eq!(boundary.requires[0].argument_index, 0);
        assert_eq!(boundary.requires[0].domain, formal.qualifications[0]);
        assert!(boundary.requires[0].path.is_empty());
        assert_eq!(formal.projected_qualifications.len(), 2);
        if projected {
            // A field's declared membership is already part of this exact
            // input type, just as the root's Ready membership is.
            let field = &formal.projected_qualifications[0];
            boundary
                .requires
                .push(terminal_psi::StructuralDomainRequirement {
                    argument_index: formal.position,
                    path: field.path.clone(),
                    domain: field.domain,
                });
        }
        let verdict = judge(Ok(elaboration)).unwrap();
        let RouteVerdict::Accepted(accepted) = verdict else {
            panic!("the actual delivers the formal's exact domains: {verdict:?}");
        };
        accepted.publish_invocation().unwrap();
    }
}

#[test]
fn boundary_formal_domains_require_the_exact_actual_memberships() {
    for position in [1, 2] {
        let mut elaboration = structural_boundary();
        let caller = elaboration
            .module
            .machines
            .iter_mut()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::BoundaryCall { .. }
                    )
                })
            })
            .unwrap();
        // These three formals have the same storage type. The second has no
        // root domain and the third carries a different nominal domain.
        assert_eq!(caller.structural_parameters.len(), 3);
        assert!(caller.structural_parameters.iter().all(|parameter| {
            parameter.structural_type == caller.structural_parameters[0].structural_type
        }));
        let replacement = caller.structural_parameters[position].place;
        let call = caller
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find_map(|operation| match &mut operation.kind {
                terminal_psi::OperationKind::BoundaryCall {
                    structural_arguments,
                    ..
                } => Some(structural_arguments),
                _ => None,
            })
            .unwrap();
        call[0].place = replacement;
        let refusal = judge(Ok(elaboration)).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert!(
            refusal
                .detail
                .contains("a structural call argument does not deliver its formal's exact domains"),
            "actual {position}: {refusal:?}"
        );
    }
}

#[test]
fn boundary_formal_domains_cannot_cover_extra_requirements() {
    for fault in 0..3 {
        let mut elaboration = structural_boundary();
        let other = elaboration
            .module
            .machines
            .iter()
            .find_map(|machine| {
                (machine.structural_parameters.len() == 3)
                    .then(|| machine.structural_parameters[2].qualifications[0])
            })
            .unwrap();
        let boundary = &mut elaboration.module.interfaces.boundary_machines[0];
        match fault {
            0 => boundary.requires[0].domain = other,
            1 => {
                let fields = &boundary.structural_parameters[0].projected_qualifications;
                // Both fields hold Ticket, but the sibling's different
                // membership cannot supply this domain at that path.
                boundary
                    .requires
                    .push(terminal_psi::StructuralDomainRequirement {
                        argument_index: 0,
                        path: fields[1].path.clone(),
                        domain: fields[0].domain,
                    });
            }
            2 => boundary.requires[0].argument_index = 1,
            _ => unreachable!(),
        }
        let verdict = judge(Ok(elaboration));
        assert!(
            !matches!(verdict, Ok(RouteVerdict::Accepted(_))),
            "forged boundary requirement {fault} accepted"
        );
    }
}

fn source_service_signature(typed: &crate::source_state::TypedTrees, owner: &str) -> [u8; 32] {
    use crate::source_state::service_declarations::{
        projection::from_typed, provider_declarations::ProviderPlanningContext,
    };
    let declaration = typed
        .traits()
        .iter()
        .find(|declaration| declaration.name.as_str() == owner)
        .unwrap();
    let surface = from_typed(
        ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product),
        declaration,
    )
    .unwrap();
    let [method] = surface.declaration.methods.as_slice() else {
        panic!("the source declares one service method");
    };
    method.declared_type_signature
}

fn published_service_signature(elaboration: &crate::lowering::Elaboration) -> [u8; 32] {
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("one requirement is called");
    };
    let source = &boundary.declaration.as_ref().unwrap().source;
    let parameters = source
        .parameter_types
        .iter()
        .map(|identity| elaboration.module.identities.text(*identity).unwrap());
    service_surface::declared_type_signature(
        parameters,
        elaboration
            .module
            .identities
            .text(source.result_type)
            .unwrap(),
    )
    .unwrap()
}

// Inherited methods retain their parent's actual type argument and declaration.
// Two paths applying that same parent differently cannot supply one schema.
#[test]
fn inherited_boundary_schemas_keep_declaring_applications_and_refuse_conflicts() {
    let source = r#"
boundary trait Parent<Value> {
    machine echo(value: Value) -> Value reaches none;
}
boundary trait Child: Parent<i32> {}
boundary trait Concrete {
    machine echo(value: i32) -> i32 reaches none;
}
machine entry() reaches Child {}
"#;
    let program = typed(source);
    assert_eq!(
        source_service_signature(&program, "Child"),
        source_service_signature(&program, "Concrete"),
        "the inherited signature must use i32, not its unapplied parent binder"
    );
    let parent = program
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Parent")
        .unwrap();
    let child = program
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Child")
        .unwrap();
    let projected = crate::source_state::service_declarations::projection::from_typed(
        crate::source_state::provider_declarations::ProviderPlanningContext::new(
            &program,
            source_provenance::DependencyScope::Product,
        ),
        child,
    )
    .unwrap();
    projected.validate_correspondence().unwrap();
    assert_eq!(projected.requirements.len(), 1);
    assert_eq!(projected.requirements[0].declaring_trait, parent.symbol);
    assert_eq!(
        projected.requirements[0].symbol,
        program.trait_machine_signatures(parent)[0].symbol
    );
    let form = |program: crate::source_state::TypedTrees| {
        let child = program
            .traits()
            .iter()
            .find(|owner| owner.name.as_str() == "Child")
            .unwrap()
            .symbol;
        let entry = entry(&program);
        let frozen: crate::source_state::FrozenTypedTrees = program.into();
        crate::lowering::elaborate_for(
            &frozen,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[child],
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[child],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
    };
    // The generic comparison above checks the typed projection. Standalone
    // generic service publication remains unavailable. These nongeneric
    // parents match the real hosted entry and must also lower and check.
    let entry_program = typed(
        r#"
boundary trait Parent {
    machine echo(value: i32) -> i32 reaches none;
}
boundary trait Child: Parent {}
machine entry() reaches Child {}
"#,
    );
    let parent = entry_program
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Parent")
        .unwrap();
    let parent_symbol = parent.symbol;
    let required = entry_program.trait_machine_signatures(parent)[0].symbol;
    let elaboration = form(entry_program).expect("the inherited schema keeps its original parent");
    let parent_schema = elaboration
        .static_schemas
        .iter()
        .find(|schema| schema.declaration == parent_symbol)
        .expect("the parent still owns its requirement schema");
    assert_eq!(parent_schema.requirements.len(), 1);
    assert_eq!(parent_schema.requirements[0].declaration, required);
    assert!(matches!(
        judge(Ok(elaboration)).unwrap(),
        RouteVerdict::Accepted(_)
    ));

    let conflicting = source.replace(
        "boundary trait Child: Parent<i32> {}",
        "boundary trait Other: Parent<bool> {}
boundary trait Child: Parent<i32> + Other {}",
    );
    let refused = try_typed(&conflicting)
        .expect_err("two different parent applications cannot become one schema");
    assert!(
        refused
            .message
            .contains("inherited with different applications"),
        "{refused:?}"
    );
}

#[test]
fn source_boundary_applied_signature_keeps_actual_types_and_caller_lifetimes() {
    use crate::source_state::service_declarations::{
        projection::from_typed_application, provider_declarations::ProviderPlanningContext,
    };
    use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
    use crate::source_state::type_identity::{
        TypeIdentityRequest, descriptive_type_identity_in_region_scope,
    };
    let program = typed(
        r#"
boundary trait Write<'storage, Value> {
    machine write(value: @'storage mutable Value) -> @'storage mutable Value reaches none;
}
machine carrier<'left, 'right>(first: @'left mutable i32, second: @'right mutable i64) -> i64 { 0 }
"#,
    );
    let owner = program
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Write")
        .unwrap();
    let signature = &program.trait_machine_signatures(owner)[0];
    let caller = program
        .machines()
        .iter()
        .find(|caller| caller.name.as_str() == "carrier")
        .unwrap();
    let mut states = program.machine_states(caller).iter();
    let state = states.next().expect("one caller state");
    assert!(states.next().is_none(), "one caller state");
    let parameters = program.state_parameters(state);
    let scalar = |position: usize| {
        let crate::source_state::types::TypeReferenceNode::Reference { referee, .. } = program
            .type_reference_table
            .type_reference(parameters[position].type_reference)
        else {
            panic!("the actual caller declares a reference");
        };
        *referee
    };
    let applied = |value, lifetime: &str| {
        let scope = AppliedTraitScope::new(
            &program,
            owner,
            TraitApplicationArguments {
                lexical_owner: caller.symbol,
                enclosing_data_applications: &[],
                arguments: &[value],
                lifetimes: &[lifetime.into()],
            },
        )
        .unwrap();
        let types = program.requirement_definition_types(&scope, signature)?;
        let surface = from_typed_application(
            ProviderPlanningContext::new(&program, source_provenance::DependencyScope::Product),
            scope,
        )
        .unwrap();
        let [method] = surface.declaration.methods.as_slice() else {
            panic!("one declared method");
        };
        assert_eq!(
            method.declared_type_signature,
            service_surface::declared_type_signature(types.0.iter(), &types.1).unwrap()
        );
        Some(types)
    };
    let left_i32 = applied(scalar(0), "left").unwrap();
    let left_i64 = applied(scalar(1), "left").unwrap();
    let right_i32 = applied(scalar(0), "right").unwrap();
    assert!(
        applied(scalar(0), "absent").is_none(),
        "a missing caller lifetime cannot become a fresh method binder"
    );
    let caller_type = descriptive_type_identity_in_region_scope(
        &program,
        TypeIdentityRequest::package_qualified(parameters[0].type_reference),
        caller.symbol,
        caller.symbol,
        &[],
        &[],
    )
    .and_then(|identity| program.type_identity_text(identity))
    .unwrap();
    assert_eq!(left_i32.0, std::slice::from_ref(&caller_type));
    assert_eq!(
        left_i32.1, caller_type,
        "the result keeps the same captured lifetime"
    );
    assert_eq!(
        left_i32.2, 0,
        "a supplied lifetime introduces no elided binder"
    );
    assert_ne!(
        left_i32.0, left_i64.0,
        "the actual type argument must survive"
    );
    assert_ne!(
        left_i32.0, right_i32.0,
        "caller lifetimes must remain distinct"
    );
    assert!(
        !left_i32.0[0].contains("owner(schema)"),
        "a captured caller lifetime is not a new invocation binder"
    );
}

#[test]
fn source_boundary_top_level_schema_keeps_independent_input_lifetimes() {
    use crate::source_state::service_declarations::{
        projection::from_typed_boundary_requirement, provider_declarations::ProviderPlanningContext,
    };
    let program = typed(
        r#"
data Host {}
boundary machine + Operations::write(left: @mutable Host, right: @mutable Host) reaches none;
machine entry() {}
"#,
    );
    let program = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
    let trees = program.trees();
    let requirement = trees
        .machines()
        .iter()
        .find(|requirement| requirement.name.as_str() == "Operations::write")
        .unwrap();
    let surface = from_typed_boundary_requirement(
        ProviderPlanningContext::new(trees, source_provenance::DependencyScope::Product),
        requirement,
    )
    .unwrap();
    let (parameters, result) = trees.machine_definition_types(requirement).unwrap();
    assert!(parameters[0].contains("region(owner(schema),ordinal(0))"));
    assert!(parameters[1].contains("region(owner(schema),ordinal(1))"));
    let expected = service_surface::declared_type_signature(parameters.iter(), &result).unwrap();
    assert_eq!(
        surface.declaration.methods[0].declared_type_signature,
        expected
    );
}

#[test]
fn source_boundary_schema_and_header_share_elided_input_lifetimes() {
    let source = r#"
boundary trait Write {
    machine write(left: @mutable i64, right: @mutable i64)
    reaches none;
}
machine entry() {
    mutable left: i64 = 17;
    mutable right: i64 = 23;
    Write::write(@mutable left, @mutable right);
}
"#;
    let typed = typed(source);
    let expected = source_service_signature(&typed, "Write");
    let elaboration = invocation(typed).unwrap();
    assert_eq!(published_service_signature(&elaboration), expected);
}

#[test]
fn source_boundary_calls_retain_independent_input_lifetime_binders() {
    let source = r#"
boundary trait Write {
    machine write<'left, 'right>(left: @'left mutable i64, right: @'right mutable i64)
    reaches none;
}
machine entry() {
    mutable left: i64 = 17;
    mutable right: i64 = 23;
    Write::write(@mutable left, @mutable right);
}
"#;
    let typed = typed(source);
    let expected = source_service_signature(&typed, "Write");
    let elaboration = invocation(typed).unwrap();
    assert_eq!(published_service_signature(&elaboration), expected);
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("one requirement is called");
    };
    let declaration = boundary.declaration.as_ref().unwrap();
    let [left, right] = declaration.source.parameter_types.as_slice() else {
        panic!("the public signature carries both borrowed parameters");
    };
    assert_ne!(left, right, "each input keeps its own lifetime");
    assert!(declaration.method_arguments.is_empty());
    assert!(declaration.source.specialization.is_none());
    let verdict = judge(Ok(elaboration)).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("independent mutable inputs must be accepted, got {verdict:?}");
    };
    accepted.publish_invocation().unwrap();
}

#[test]
fn source_boundary_contract_alternatives_keep_each_actual_argument() {
    for actual in [34603008, 36700160] {
        let source = boundary_source("reaches none", actual).replace(
            "requires value <= 10",
            "requires value == 34603008 || value == 36700160",
        );
        let verdict = judge(invocation(typed(&source))).unwrap();
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    }
    let source = boundary_source("reaches none", 0).replace(
        "requires value <= 10",
        "requires value == 34603008 || value == 36700160",
    );
    let verdict = judge(invocation(typed(&source))).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{verdict:?}",
    );
}

/// A boundary requirement may take a type parameter of its own. It has no
/// body, so a call that applies it, `Probe::take<Reading>(..)`, is held to
/// the requirement's signature and contract with `Reading` where it named
/// `Item` (generics.md, "Closed applications and canonical identity"). Typed
/// preparation closes the requirement once per application, as it generates
/// one machine per application of a generic machine, so the program is read
/// after that stage.
fn applied_boundary_prepared(limit: u32) -> prepared_source::PreparedTypedTrees {
    let typed = typed(&format!(
        r#"
data Reading {{ level: u32; }}
boundary trait Probe {{
    machine take<Item>(item: Item, limit: u32) -> u32
    reaches none
    requires limit <= 10
    ensures result <= 10
;
}}
machine entry() -> u32 {{
    let first: u32 = Probe::take::<u32>(7, {limit});
    let room: u32 = 10u32 - first;
    let second: u32 = Probe::take::<Reading>(Reading {{ level: 3 }}, 4);
    let third: u32 = Probe::take::<u32>(9, 2);
    room
}}
"#
    ));
    crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap()
}

fn read_applied_boundary(
    frozen: &crate::source_state::FrozenTypedTrees,
) -> Checked<crate::lowering::Elaboration> {
    let entry = entry(frozen);
    crate::lowering::elaborate_for(
        frozen,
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
}

fn applied_boundary(limit: u32) -> Checked<crate::lowering::Elaboration> {
    read_applied_boundary(applied_boundary_prepared(limit).trees())
}

#[test]
fn inferred_boundary_const_arguments_keep_their_value_and_carrier() {
    let source = r#"
boundary trait Probe {
    machine size<const N: u64>(bytes: @[u8; N]) -> u64 reaches none;
    machine marker<const N: u32>() -> u32 reaches none;
}
machine entry(three: @[u8; 3], four: @[u8; 4]) -> u64 {
    let a: u64 = Probe::size(three);
    let b: u64 = Probe::size(four);
    let c: u64 = Probe::size::<0x3u64>(three);
    let marker: u32 = Probe::marker::<3u32>();
    a
}
"#;
    let prepared = crate::preparation::prepare_typed_trees(typed(source), &[], &[]).unwrap();
    let verdict = judge(read_applied_boundary(prepared.trees())).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let mut program = prepared.into_inner();
    let calls: Vec<_> = program
        .expression_table
        .iter_expressions()
        .filter_map(|(_, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            program.closed_requirement_application(call.target_symbol)?;
            Some((call.target_symbol, call.authored_machine_application))
        })
        .collect();
    let [three, four, explicit_three, marker] = calls.as_slice() else {
        panic!("expected the three array applications and the u32 marker");
    };
    let operand = |call: &(_, _)| {
        program
            .expression_table
            .static_machine_application_arguments(call.1)[0]
            .clone()
    };
    let matching = operand(explicit_three);
    let wrong_value = operand(four);
    let wrong_carrier = operand(marker);
    for (argument, expected) in [
        (matching, true),
        (wrong_value, false),
        (wrong_carrier, false),
    ] {
        program
            .expression_table
            .static_machine_application_arguments_mut(three.1)[0] = argument;
        let actual = program.require_closed_requirement_call_application(three.0, three.1);
        if expected {
            actual.expect("another spelling of the landed three");
        } else {
            assert_eq!(
                actual,
                Err("closed requirement call argument differs from its retained binding")
            );
        }
    }
    // Sharing the same wrong carrier in both stored rows cannot satisfy u64.
    let narrow_binding = program
        .expression_table
        .static_machine_application_bindings(marker.1)[0]
        .value
        .clone();
    program
        .expression_table
        .static_machine_application_bindings_mut(three.1)[0]
        .value = narrow_binding;
    assert_eq!(
        program.require_closed_requirement_call_application(three.0, three.1),
        Err("closed requirement call argument differs from its retained binding")
    );
}

#[test]
fn a_boundary_requirement_is_judged_at_the_type_a_call_applies_it_at() {
    let elaboration = applied_boundary(10).unwrap();
    // `take` at `u32` and at `Reading` are two declarations of one
    // requirement; the two calls at `u32` name one of them.
    let boundaries = &elaboration.module.interfaces.boundary_machines;
    assert_eq!(boundaries.len(), 2);
    let declared: Vec<_> = boundaries
        .iter()
        .map(|boundary| boundary.declaration.as_ref().unwrap())
        .collect();
    assert!(declared.iter().all(|declared| {
        declared.method_arguments.len() == 1 && declared.source.specialization.is_some()
    }));
    assert_ne!(
        declared[0]
            .source
            .specialization
            .as_ref()
            .unwrap()
            .commitment,
        declared[1]
            .source
            .specialization
            .as_ref()
            .unwrap()
            .commitment
    );
    // What the requirement guarantees at `u32` keeps `10 - first` exact.
    assert!(matches!(
        judge(Ok(elaboration)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    // The twin differs only in one argument: `limit` of 11 breaks
    // `limit <= 10`.
    let verdict = judge(applied_boundary(11)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{verdict:?}"
    );

    // Separate authored calls at the same tuple share a closed signature,
    // but an application at another tuple must never authenticate that call.
    let mut typed = applied_boundary_prepared(10).into_inner();
    let calls = typed
        .expression_table
        .iter_expressions()
        .filter_map(|(handle, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            typed.closed_requirement_application(call.target_symbol)?;
            Some((
                handle,
                call.target_symbol,
                call.authored_machine_application,
            ))
        })
        .collect::<Vec<_>>();
    let [first, second, third] = calls.as_slice() else {
        panic!("three authored applications of the boundary requirement");
    };
    assert_eq!(first.1, third.1);
    assert_ne!(first.2, third.2);
    assert_ne!(first.1, second.1);
    assert!(
        typed
            .require_closed_requirement_call_application(first.1, third.2)
            .is_ok()
    );
    let stale =
        crate::source_state::static_applications::StaticMachineApplicationHandle::from_parts(
            first.2.arena_index(),
            first.2.generation() + 1,
        );
    assert_eq!(
        typed.require_closed_requirement_call_application(first.1, stale),
        Err("closed requirement call has a stale declaration or application"),
    );
    let original = typed
        .expression_table
        .static_machine_application_bindings(third.2)[0]
        .value
        .clone();
    let changed = typed
        .expression_table
        .static_machine_application_bindings(second.2)[0]
        .value
        .clone();
    typed
        .expression_table
        .static_machine_application_bindings_mut(third.2)[0]
        .value = changed;
    assert_eq!(
        typed.require_closed_requirement_call_application(first.1, third.2),
        Err("closed requirement call argument differs from its retained binding"),
    );
    let crate::source_state::static_applications::StaticMachineBindingValue::Type(reference) =
        &original
    else {
        panic!("the original application binds its type parameter");
    };
    let stale_reference = crate::source_state::types::TypeReferenceHandle::from_parts(
        reference.arena_index(),
        reference.generation() + 1,
    );
    typed
        .expression_table
        .static_machine_application_bindings_mut(third.2)[0]
        .value =
        crate::source_state::static_applications::StaticMachineBindingValue::Type(stale_reference);
    assert_eq!(
        typed.require_closed_requirement_call_application(first.1, third.2),
        Err("closed requirement call has a stale operand input"),
    );
    typed
        .expression_table
        .static_machine_application_bindings_mut(third.2)[0]
        .value = original;
    assert_eq!(
        typed.require_closed_requirement_call_application(first.1, second.2),
        Err("closed requirement call selects another bound application"),
    );
    let crate::source_state::expression::ExpressionNode::Call(call) =
        typed.expression_table.expression_mut(first.0)
    else {
        panic!("the retained source occurrence is a call");
    };
    call.authored_machine_application = second.2;
    let refusal = read_applied_boundary(&typed.into()).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .starts_with("closed requirement call selects another bound application"),
        "{refusal:?}"
    );
}

#[test]
fn closed_boundary_calling_templates_keep_one_declaration() {
    let source = typed(
        r#"
boundary trait Pair {
    machine first<const Limit: u64>(value: u32) -> u32
    reaches none requires value <= Limit;
    machine second<const Limit: u64>(value: u32) -> u32
    reaches none requires value <= Limit;
}
machine entry() -> u32 {
    let first: u32 = Pair::first::<4>(3);
    let second: u32 = Pair::second::<4>(3);
    first
}
"#,
    );
    let prepared = crate::preparation::prepare_typed_trees(source, &[], &[]).unwrap();
    let elaboration = read_applied_boundary(prepared.trees()).unwrap();
    let module = &elaboration.module;
    let [first, second] = module.interfaces.boundary_machines.as_slice() else {
        panic!("two requirements of the same trait");
    };
    let a = first.declaration.as_ref().unwrap();
    let b = second.declaration.as_ref().unwrap();
    let abi_a = module.calling_abi_identity(first.id).unwrap();
    let abi_b = module.calling_abi_identity(second.id).unwrap();
    assert_eq!(abi_a.declaring_application, abi_b.declaring_application);
    assert_eq!(abi_a.operands, abi_b.operands);
    assert_ne!(abi_a.requirement_identity, abi_b.requirement_identity);
    for (declaration, abi) in [(a, &abi_a), (b, &abi_b)] {
        assert!(
            declaration
                .matches_calling_abi(&module.identities, abi)
                .unwrap()
        );
    }
    let mut changed = a.clone();
    changed.source.semantic_declaration = b.source.semantic_declaration;
    changed
        .source
        .specialization
        .as_mut()
        .unwrap()
        .template_semantic_declaration = b
        .source
        .specialization
        .as_ref()
        .unwrap()
        .template_semantic_declaration;
    assert!(
        !changed
            .matches_calling_abi(&module.identities, &abi_a)
            .unwrap(),
        "a changed semantic template pair must not authenticate the original callable and ABI"
    );
    for entry_only in [false, true] {
        let mut changed = a.clone();
        let template = changed.source.specialization.as_mut().unwrap();
        let other = b.source.specialization.as_ref().unwrap();
        template.template_entry = other.template_entry.clone();
        if !entry_only {
            template.template = other.template.clone();
        }
        assert!(
            !changed
                .matches_calling_abi(&module.identities, &abi_a)
                .unwrap(),
            "nominal template coordinates must name the same callable: entry_only={entry_only}"
        );
    }
    assert!(matches!(
        judge(Ok(elaboration)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
}

// The requirement name and static tuple are equal, but its runtime signature
// selects a different overload. That declaration identity must survive too.
#[test]
fn overloaded_boundary_calling_templates_keep_one_signature() {
    use crate::declaration_selection::product_operands::{
        ProductStaticApplication, ProductStaticOperand, ProductStaticOperandGraph,
    };
    use crate::declaration_selection::{ProductDeclarationOperand, ProductOperandRole};
    // These are accepted headers. The original ambiguous generic call source
    // remains a separate recorded refusal, not a requirement for this identity check.
    let source = typed(
        r#"
boundary trait Pair {
    machine take<const Limit: u64>(value: u32) -> u32
    reaches none requires value <= Limit;
    machine take<const Limit: u64>(value: i32) -> i32
    reaches none requires value <= Limit;
}
machine entry() -> u32 { 3 }
"#,
    );
    let mut program = crate::preparation::prepare_typed_trees(source, &[], &[])
        .unwrap()
        .into_inner();
    let pair = program
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Pair")
        .unwrap()
        .symbol;
    let requirements = program
        .trait_machine_signatures(program.trait_definition_by_symbol(pair).unwrap())
        .iter()
        .map(|header| header.symbol)
        .collect::<Vec<_>>();
    let mut selected = Vec::new();
    for requirement in requirements {
        // Rejoin an exact retained declaration, then let the normal Product
        // instantiator form its complete <4> header. No overload is selected by name.
        let mut graph = ProductStaticOperandGraph::default();
        let value = graph.operands.insert(ProductStaticOperand {
            integer: Some(numeric_literals::IntegerLiteral::from_value(4)),
            ..Default::default()
        });
        let arguments = graph.static_arguments.insert_many([value]);
        let application = graph.applications.insert(ProductStaticApplication {
            arguments,
            ..Default::default()
        });
        graph.root = graph.operands.insert(ProductStaticOperand {
            application,
            ..Default::default()
        });
        let operand = ProductDeclarationOperand {
            path: "Pair::take<4>".into(),
            source_span: program.symbols.symbol_source_span(requirement).unwrap(),
            application: Some(Arc::new(graph)),
        };
        let application =
            typed_trees::product_operand::formation::prepare_retained_product_application(
                &mut program,
                &operand,
                ProductOperandRole::Requirement,
                requirement,
            )
            .unwrap();
        let closed = program
            .product_requirement_application(application)
            .unwrap();
        assert_eq!(closed.template, requirement);
        selected.push(closed.signature.symbol);
    }
    let program: crate::source_state::FrozenTypedTrees = program.into();
    let elaboration = crate::lowering::elaborate_for(
        &program,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[pair],
            entries: &[entry(&program)],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &selected,
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let module = &elaboration.module;
    let [first, second] = module.interfaces.boundary_machines.as_slice() else {
        panic!("two exact closed headers");
    };
    let a = first.declaration.as_ref().unwrap();
    let b = second.declaration.as_ref().unwrap();
    let abi_a = module.calling_abi_identity(first.id).unwrap();
    let abi_b = module.calling_abi_identity(second.id).unwrap();
    assert_eq!(abi_a.declaring_application, abi_b.declaring_application);
    assert_eq!(abi_a.operands, abi_b.operands);
    assert_ne!(a.source.semantic_declaration, b.source.semantic_declaration);
    for (declaration, other, abi) in [(a, b, &abi_a), (b, a, &abi_b)] {
        assert!(
            declaration
                .matches_calling_abi(&module.identities, abi)
                .unwrap()
        );
        let mut changed = declaration.clone();
        changed.source.semantic_declaration = other.source.semantic_declaration;
        changed
            .source
            .specialization
            .as_mut()
            .unwrap()
            .template_semantic_declaration = other
            .source
            .specialization
            .as_ref()
            .unwrap()
            .template_semantic_declaration;
        assert!(
            !changed
                .matches_calling_abi(&module.identities, abi)
                .unwrap(),
            "a different overload's semantic template cannot authenticate this callable and ABI"
        );
    }
    let RouteVerdict::Accepted(accepted) = judge(Ok(elaboration)).unwrap() else {
        panic!("the selected closed headers must be accepted");
    };
    accepted.publish_invocation().unwrap();
}

/// A boundary requirement with a value parameter, `take<const Count: u64>`,
/// whose contract compares an `i32` formal with that `u64` parameter. Typed
/// preparation closes it once per application, so `take<4>` has an array
/// formal of four bytes and the clause `used <= 4`. `calls` is the entry's
/// body; it may apply the requirement or not.
fn value_generic_boundary(calls: &str) -> prepared_source::PreparedTypedTrees {
    let typed = typed(&format!(
        r#"
boundary trait Sink {{
    machine take<const Count: u64>(items: @[u8; Count], used: i32) -> u32
    reaches none
    requires used <= Count
;
}}
machine entry() -> u32 {{
    let buffer: [u8; 4] = [0, 0, 0, 0];
    {calls}
}}
"#
    ));
    crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap()
}

#[test]
fn a_forwarded_boundary_method_const_keeps_its_declared_binder_and_preconditions() {
    const SOURCE: &str = r#"
public boundary trait ObjectiveC {
    machine send_byte_string<const Count: u64>(recv: u64, sel: u64, text: @[u8; Count]) -> u64
    requires Count > 0
    requires text[Count - 1] == 0
    reaches none;
}
public machine entry<const Count: u64>(title: @[u8; Count]) -> u64
requires Count > 0
{caller_fact}
reaches none
invokes ObjectiveC
{
    ObjectiveC::send_byte_string::<Count>(7u64, 9u64, title)
}
"#;
    let check = |text: &str| {
        let prepared = crate::preparation::prepare_typed_trees(typed(text), &[], &[]).unwrap();
        let typed = prepared.trees();
        judge(crate::lowering::elaborate_generic(typed, entry(typed))).unwrap()
    };
    let source = SOURCE.replace("{caller_fact}", "requires title[Count - 1] == 0");
    let accepted = check(&source);
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "{accepted:?}"
    );

    let missing = check(&SOURCE.replace("{caller_fact}", ""));
    assert!(
        matches!(missing, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{missing:?}"
    );

    // The callee asks for a shared loan, but a write through the caller's
    // mutable input invalidates its original value.
    let overwritten = source
        .replace(
            "entry<const Count: u64>(title: @[u8;",
            "entry<const Count: u64>(title: @mutable [u8;",
        )
        .replace(
            "    ObjectiveC::send_byte_string::<Count>",
            "    title[Count - 1] = 1u8;\n    ObjectiveC::send_byte_string::<Count>",
        );
    let stale = check(&overwritten);
    assert!(
        matches!(stale, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{stale:?}"
    );

    let unrelated = source
        .replace(
            "entry<const Count: u64>",
            "entry<const Count: u64, const Other: u64>",
        )
        .replace("send_byte_string::<Count>", "send_byte_string::<Other>");
    let mismatch = check(&unrelated);
    assert!(
        matches!(mismatch, RouteVerdict::FallBack(ref refusal) if refusal.detail.contains("argument types")),
        "{mismatch:?}"
    );
}

/// What a native binding of `Sink::take` claims: the generic requirement,
/// named as the Build names it.
fn claimed(
    frozen: &crate::source_state::FrozenTypedTrees,
    requirement: symbols::SymbolHandle,
) -> Checked<crate::lowering::Elaboration> {
    let entry = entry(frozen);
    crate::lowering::elaborate_for(
        frozen,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[requirement],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
}

fn sink_requirement(frozen: &crate::source_state::FrozenTypedTrees) -> symbols::SymbolHandle {
    let sink = frozen
        .traits()
        .iter()
        .find(|declared| declared.name.as_str() == "Sink")
        .expect("the program declares `Sink`");
    frozen.trait_machine_signatures(sink)[0].symbol
}

/// numeric_values.md, "Integer equality and order": integers of different
/// types compare by their exact values, in contracts too. A native binding
/// claims each closed application of a value-generic requirement, because
/// only those have a contract with literal array lengths, and claims nothing
/// when nothing applies it.
#[test]
fn a_value_generic_boundary_is_claimed_and_judged_at_each_application() {
    let applied = value_generic_boundary("Sink::take::<4>(@buffer, 3)");
    let requirement = sink_requirement(applied.trees());
    let elaboration = claimed(applied.trees(), requirement).unwrap();
    // The claim and the call name the one closed application.
    assert_eq!(elaboration.module.interfaces.boundary_machines.len(), 1);
    let verdict = judge(Ok(elaboration)).unwrap();
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // The twin differs in one argument: an `i32` of 5 is past the `u64` 4.
    let verdict = judge(claimed(
        value_generic_boundary("Sink::take::<4>(@buffer, 5)").trees(),
        requirement,
    ))
    .unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "{verdict:?}"
    );

    // With no application there is no contract to read, so the claim
    // publishes no boundary; a consumer's call would close its own.
    let unapplied = value_generic_boundary("7u32");
    let elaboration = claimed(unapplied.trees(), sink_requirement(unapplied.trees())).unwrap();
    assert!(elaboration.module.interfaces.boundary_machines.is_empty());
}

#[test]
fn a_closed_boundary_application_does_not_authorize_an_unrelated_selection() {
    use crate::source_state::expression::ExpressionNode;

    let mut prepared = applied_boundary_prepared(10).into_inner();
    let unrelated = entry(&prepared);
    let expression = prepared
        .expression_table
        .iter_expressions()
        .find_map(|(expression, node)| match node {
            ExpressionNode::Call(call)
                if prepared
                    .closed_requirement_application(call.target_symbol)
                    .is_some() =>
            {
                Some(expression)
            }
            _ => None,
        })
        .expect("the prepared entry calls a closed boundary requirement");
    let ExpressionNode::Call(call) = prepared.expression_table.expression(expression) else {
        unreachable!()
    };
    let source = prepared
        .authored_declaration_selections()
        .get(call.authored_call_selection.unwrap())
        .unwrap()
        .source_span();
    let selection = prepared
        .record_resolved_authored_declaration_selection_once(
            source,
            crate::source_state::AuthoredDeclarationSelectionExposure::PrivateImplementation,
            crate::source_state::AuthoredDeclarationSelectionKind::Call,
            unrelated,
        )
        .unwrap();
    let ExpressionNode::Call(call) = prepared.expression_table.expression_mut(expression) else {
        unreachable!()
    };
    call.authored_call_selection = Some(selection);
    let refusal = read_applied_boundary(&prepared.into()).unwrap_err();
    assert!(
        refusal
            .detail
            .contains("selection resolved to another declaration"),
        "{refusal:?}"
    );
}

// The two applications have identical runtime carriers. Their different
// constant limits still select different contracts, so shape checking cannot
// substitute for the source application's own binding relation.
#[test]
fn a_closed_boundary_call_keeps_its_source_application() {
    use crate::source_state::expression::ExpressionNode;

    let program = typed(
        r#"
boundary trait Probe {
    machine take<const Limit: u64>(value: u32) -> u32
    reaches none
    requires value <= Limit
;
}
machine entry() -> u32 {
    let first: u32 = Probe::take::<4>(3);
    let second: u32 = Probe::take::<8>(7);
    first
}
"#,
    );
    let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
    let trees = prepared.trees();
    let elaboration = read_applied_boundary(trees).unwrap();
    let module = &elaboration.module;
    assert_eq!(module.interfaces.boundary_machines.len(), 2);
    let owner = trees
        .traits()
        .iter()
        .find(|owner| trees.symbols.name(owner.symbol) == "Probe")
        .unwrap();
    let surface = crate::source_state::service_declarations::projection::from_typed(
        crate::source_state::provider_declarations::ProviderPlanningContext::new(
            trees,
            source_provenance::DependencyScope::Product,
        ),
        owner,
    );
    let surface = surface.unwrap();
    assert_eq!(
        surface.declaration.methods.len(),
        1,
        "closed occurrences must not add universal provider obligations"
    );
    assert_eq!(module.interfaces.service_schemas.len(), 1);
    for boundary in &module.interfaces.boundary_machines {
        let service = module
            .interfaces
            .services
            .iter()
            .find(|service| Some(service.id) == boundary.owning_service)
            .unwrap();
        let schema = module
            .service_schema(boundary.owner.identity(), service.identity)
            .expect("each closed boundary retains its complete service schema");
        assert_eq!(schema.surface.as_ref(), surface.declaration.as_ref());
        let abi = module.boundary_calling_abi(boundary.id).unwrap();
        let storage = abi
            .storage
            .as_ref()
            .expect("the exact closed application must retain its physical storage projection");
        assert_eq!(storage.parameters.len(), 1);
        assert_eq!(
            storage.parameters[0].access,
            terminal_psi::StructuralAccess::Owned
        );
        assert_eq!(storage.result, Some(storage.parameters[0].structural_type));

        assert_eq!(
            module.identities.text(abi.requirement_identity),
            Some(
                schema
                    .surface
                    .identity_text(schema.surface.methods[0].requirement_identity)
            )
        );
    }
    let first = module.interfaces.calling_signatures[0].clone();
    let mut duplicate = module.clone();
    duplicate
        .interfaces
        .calling_signatures
        .insert(0, first.clone());
    assert_eq!(
        duplicate.boundary_calling_abi(first.boundary).unwrap_err(),
        "boundary has no unique Terminal calling declaration"
    );
    let mut missing = module.clone();
    missing
        .interfaces
        .calling_signatures
        .retain(|row| row.boundary != first.boundary);
    assert_eq!(
        missing.boundary_calling_abi(first.boundary).unwrap_err(),
        "boundary has no unique Terminal calling declaration"
    );
    let abis = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|boundary| module.calling_abi_identity(boundary.id).unwrap())
        .collect::<Vec<_>>();
    for (ordinal, boundary) in module.interfaces.boundary_machines.iter().enumerate() {
        let declaration = boundary.declaration.as_ref().unwrap();
        let abi = &abis[ordinal];
        assert!(
            declaration
                .matches_calling_abi(&module.identities, abi)
                .unwrap_or_else(|reason| panic!(
                    "{reason}; semantic={:?}; template={:?}; ABI={abi:?}",
                    module
                        .identities
                        .text(declaration.source.semantic_declaration),
                    declaration
                        .source
                        .specialization
                        .as_ref()
                        .and_then(|application| module
                            .identities
                            .text(application.template_semantic_declaration)),
                ))
        );
        for mutation in 0..5 {
            let mut changed = abi.clone();
            match mutation {
                0 => changed.operands[0].identity = abis[1 - ordinal].operands[0].identity.clone(),
                1 => changed.operands[0].kind = semantic_vocabulary::CallingOperandKind::Type,
                2 => changed.requirement_identity.push_str("other-template"),
                3 => changed.declaring_application.push_str("other-owner"),
                4 => changed.operands.clear(),
                _ => unreachable!(),
            }
            assert!(
                !declaration
                    .matches_calling_abi(&module.identities, &changed)
                    .unwrap(),
                "another argument, kind, template, owner or tuple must not share calling authority: {mutation}"
            );
        }
        let other = module.interfaces.boundary_machines[1 - ordinal]
            .declaration
            .as_ref()
            .unwrap();
        let mut changed = declaration.clone();
        changed.source.semantic_declaration = other.source.semantic_declaration;
        assert!(
            !changed
                .matches_calling_abi(&module.identities, &abis[1 - ordinal])
                .unwrap(),
            "a different semantic tuple must not retain the original method tuple and commitment"
        );
        let mut changed = declaration.clone();
        changed.method_arguments.clone_from(&other.method_arguments);
        let arguments = changed
            .method_arguments
            .iter()
            .map(|argument| {
                use application_identity::conformance_identity::MachineOperandSelectionIdentity;
                let terminal_psi::ClosedReachArgument::Const(identity) = argument else {
                    panic!("this source applies one constant");
                };
                MachineOperandSelectionIdentity::Const(
                    module.identities.text(*identity).unwrap().to_owned(),
                )
            })
            .collect::<Vec<_>>();
        let application = changed.source.specialization.as_mut().unwrap();
        application.commitment =
            application_identity::conformance_identity::requirement_application_commitment(
                module
                    .identities
                    .text(application.template_callable)
                    .unwrap(),
                &arguments,
            )
            .unwrap();
        assert!(
            !changed
                .matches_calling_abi(&module.identities, abi)
                .unwrap(),
            "a new method tuple and recomputed commitment must not retain another semantic tuple"
        );
        changed.source.semantic_declaration = other.source.semantic_declaration;
        assert!(
            !changed
                .matches_calling_abi(&module.identities, &abis[1 - ordinal])
                .unwrap(),
            "coherent changed metadata must still match the original closed callable"
        );
        let application = declaration.source.specialization.as_ref().unwrap();
        let identity = module
            .identities
            .text(declaration.source.semantic_declaration)
            .unwrap();
        let template = module
            .identities
            .text(application.template_semantic_declaration)
            .unwrap();
        for malformed in [
            format!("{identity}trailing"),
            identity[..identity.len() - 1].to_owned(),
        ] {
            assert!(
                application_identity::type_identity::closed_requirement_matches_calling_abi(
                    &malformed,
                    template,
                    module
                        .identities
                        .text(application.template.identity())
                        .unwrap(),
                    module.identities.text(declaration.source.callable).unwrap(),
                    abi,
                )
                .is_err()
            );
        }
        let callable = module.identities.text(declaration.source.callable).unwrap();
        for malformed in [
            format!("{callable}trailing"),
            callable[..callable.len() - 1].to_owned(),
        ] {
            assert!(
                application_identity::type_identity::closed_requirement_matches_calling_abi(
                    identity,
                    template,
                    module
                        .identities
                        .text(application.template.identity())
                        .unwrap(),
                    &malformed,
                    abi,
                )
                .is_err()
            );
        }
    }
    let positive = judge(Ok(elaboration)).unwrap();
    assert!(
        matches!(positive, RouteVerdict::Accepted(_)),
        "{positive:?}"
    );
    // Native binding preparation also nominates the generic declaration's
    // schema. Its abstract header is metadata, while these two calls are closed.
    let probe = trees
        .traits()
        .iter()
        .find(|declaration| declaration.name.as_str() == "Probe")
        .unwrap()
        .symbol;
    let elaboration = crate::lowering::elaborate_for(
        trees,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[probe],
            entries: &[entry(trees)],
            subjects: &[],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let publication_scope = format!(
        "requirements={:?}, envelopes={}, binders={:?}, values={:?}, rigid={:?}",
        elaboration.requirements,
        elaboration.check_form_envelopes.len(),
        elaboration.generic_binders,
        elaboration.value_parameters,
        elaboration
            .tables
            .machines
            .iter()
            .flat_map(|(machine, row)| row
                .values
                .iter()
                .filter_map(move |(value, row)| row.rigid.map(|rigid| (machine, value, rigid))))
            .collect::<Vec<_>>()
    );
    let verdict = judge(Ok(elaboration)).unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("closed calls with their declaration schema: {verdict:?}");
    };
    accepted.publish_invocation().unwrap_or_else(|error| {
        panic!(
            "closed calls must publish with their nominated schema: {error:?}; {publication_scope}"
        )
    });
    // A normal product also checks every declaration owned by its package.
    // Use the actual compilation entrance so generic source forms are judged
    // separately from the executable closure that must be published.
    let package = trees
        .symbols
        .source_map()
        .unwrap()
        .files()
        .next()
        .unwrap()
        .package_identity
        .unwrap();
    for publication in [
        terminal_codec::TerminalPublication::Portable,
        terminal_codec::TerminalPublication::Invocation,
        terminal_codec::TerminalPublication::LayoutPolicyInvocation,
    ] {
        let compilation = crate::lowering::prepare_compilation(
            &prepared,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[probe],
                entries: &[entry(trees)],
                subjects: &[Some(package)],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            publication,
        )
        .expect("fixture must lower to checker input");
        let mut verdicts = crate::judge_compilation(compilation.program).into_iter();
        let Ok(RouteVerdict::Accepted(executable)) = verdicts.next().unwrap() else {
            panic!("the package's closed caller must be accepted");
        };
        for verdict in verdicts {
            assert!(
                matches!(verdict, Ok(RouteVerdict::Accepted(_))),
                "{verdict:?}"
            );
        }
        match publication {
            terminal_codec::TerminalPublication::Portable => {
                executable.publish().unwrap();
            }
            terminal_codec::TerminalPublication::Invocation
            | terminal_codec::TerminalPublication::LayoutPolicyInvocation => {
                executable.publish_invocation().unwrap();
            }
        }
    }
    // A standalone generic check still owns an inherited method's binder.
    // This only forms that check input; its declaration-only judgment has an
    // independent diagnostic-context limitation.
    let open = typed(
        "trait Parent { machine read<const Limit: u64>(value: u32) -> u32 requires value <= Limit; } trait Child: Parent {} machine entry() {}",
    );
    let child = open
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Child")
        .unwrap();
    let parent = open
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Parent")
        .unwrap();
    let method = &open.trait_machine_signatures(parent)[0];
    let binder = open.state_signature_type_parameters(method)[0].symbol;
    let mut forms = crate::lowering::elaborate_generic_forms(&open, &[child.symbol]).unwrap();
    let form = forms.remove(0);
    assert_eq!(form.generic_binders, [binder]);
    let mut wrongly_accepted = Vec::new();
    for missing in [false, true] {
        let mut changed = prepared.clone().into_inner();
        let calls = changed
            .expression_table
            .iter_expressions()
            .filter_map(|(at, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                changed
                    .closed_requirement_application(call.target_symbol)
                    .map(|closed| (at, call.target_symbol, closed.template))
            })
            .collect::<Vec<_>>();
        let [first, second] = calls.as_slice() else {
            panic!("the source has exactly two closed applications: {calls:?}");
        };
        assert_eq!(first.2, second.2, "both apply the same declaration");
        assert_ne!(first.1, second.1, "the limits select different contracts");
        let ExpressionNode::Call(call) = changed.expression_table.expression_mut(first.0) else {
            unreachable!()
        };
        let expected = if missing {
            call.authored_machine_application = Default::default();
            "closed requirement call has a stale declaration or application"
        } else {
            call.target_symbol = second.1;
            "closed requirement call selects another bound application"
        };
        match read_applied_boundary(&changed.into()) {
            Err(refusal) => assert!(refusal.detail.contains(expected), "{refusal:?}"),
            Ok(elaboration) => {
                let verdict = judge(Ok(elaboration)).unwrap();
                if matches!(verdict, RouteVerdict::Accepted(_)) {
                    wrongly_accepted.push(if missing {
                        "missing receipt"
                    } else {
                        "wrong closed application"
                    });
                } else {
                    panic!("the mismatched call reached a different refusal: {verdict:?}");
                }
            }
        }
    }
    assert!(
        wrongly_accepted.is_empty(),
        "reader and checker accepted: {wrongly_accepted:?}"
    );
}

#[test]
fn changed_boundary_effects_must_match_the_published_call_envelope() {
    for blocks in [false, true] {
        let mut elaboration = boundary("reaches none", 7).unwrap();
        elaboration.module.machines[0].contract.published_writes = None;
        let declaration = &mut elaboration.module.interfaces.boundary_machines[0]
            .declaration
            .as_mut()
            .unwrap()
            .source;
        declaration.published_may_block = blocks;
        declaration.published_may_suspend = !blocks;
        let refusal =
            discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            refusal.detail,
            "internal compiler error: exported operational contract differs from its declared or inferred signature"
        );
    }
}

#[test]
fn source_boundary_effects_still_require_their_invocation_proof() {
    for (effect, acknowledgement) in [("suspends?", "suspend"), ("blocks?", "block")] {
        // The source declares the effect; no mutation of the published
        // metadata supplies it. This ordinary call has no operational proof.
        let text = boundary_source(&format!("reaches none {effect}"), 7).replace(
            "machine entry() -> u32",
            &format!("machine entry() -> u32 {effect}"),
        );
        let mut elaboration = invocation(typed(&text))
            .expect("the declared boundary contract reaches invocation checking");
        let published = &elaboration.module.interfaces.boundary_machines[0]
            .declaration
            .as_ref()
            .unwrap()
            .source;
        assert_eq!(published.published_may_suspend, effect == "suspends?");
        assert_eq!(published.published_may_block, effect == "blocks?");
        let refusal =
            discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap_err();
        assert_eq!(refusal.reason, RefusalReason::Violation);
        let site = refusal
            .source_span
            .expect("the authored call's operational violation");
        let call = text.rfind("read(").expect("the authored boundary call");
        assert_eq!(site.span, source_text::Span::new(call, call + "read".len()));
        let terminal_check_tables::Construct::Operation(operation) =
            refusal.site.in_machine().unwrap().1
        else {
            panic!("the boundary has a normal call operation");
        };
        let origins = elaboration
            .sources
            .get(refusal.site.in_machine().unwrap().0)
            .unwrap();
        let full = origins
            .operations
            .get(operation)
            .unwrap()
            .authored_span()
            .unwrap();
        assert_eq!(&text[full.span.start..full.span.end], "Probe::read(7)");
        let operand = text.rfind('7').expect("the authored operand");
        let operand = source_text::SourceSpan::new(
            full.source_id,
            source_text::Span::new(operand, operand + 1),
        );
        assert!(
            origins
                .operations
                .iter()
                .any(|(_, origin)| origin.authored_span() == Some(operand)),
            "argument evaluation retains its own source span"
        );
        assert_eq!(
            refusal.detail,
            format!(
                "call may {acknowledgement} and requires a `{effect}` or `{}` acknowledgement",
                effect.trim_end_matches('?')
            )
        );
    }
}

#[test]
fn source_boundary_crashes_are_not_erased_by_the_call_operand_shape() {
    let call = |actual| {
        let typed = typed(&format!(
            r#"
boundary trait Probe {{
    machine read(value: u32) -> u32
    reaches none
    crashes? Trap value == 0;
}}
machine entry() -> u32 {{ Probe::read({actual}) }}
"#
        ));
        invocation(typed)
    };
    assert!(matches!(judge(call(1)).unwrap(), RouteVerdict::Accepted(_)));
    let verdict = judge(call(0)).unwrap();
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. }))),
        "{verdict:?}"
    );
}

/// Both total carrier arithmetic and mathematical arithmetic are restated at
/// the call, rather than rejected by a narrower crash-only term reader.
#[test]
fn source_crash_guards_substitute_total_operations_at_the_call() {
    for guard in ["value +% 1 == 0", "embed(value) + 1 == 4294967296"] {
        let call = |actual| {
            invocation(typed(&format!(
                r#"
boundary trait Probe {{
    machine read(value: u32) -> u32
    reaches none
    crashes? Trap {guard};
}}
machine entry() -> u32 {{ Probe::read({actual}) }}
"#
            )))
        };
        let accepted = judge(call(1)).unwrap();
        let RouteVerdict::Accepted(accepted) = accepted else {
            panic!("{guard}: {accepted:?}");
        };
        accepted.publish_invocation().unwrap();
        let rejected = judge(call(u32::MAX)).unwrap();
        assert!(
            matches!(rejected, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. }))),
            "{guard}: {rejected:?}"
        );
    }
}

fn borrowed_requirement(second: &str, caller_bound: &str) -> crate::lowering::Elaboration {
    let typed = typed(&format!(
        r#"
trait Touch {{
    machine write(left: @mutable u32, right: @mutable u32)
    requires $left < 10
;
}}
machine entry<const Selected: Touch>(left: @mutable u32, right: @mutable u32)
requires $left {caller_bound}
{{
    Selected::write(left, {second});
}}
"#
    ));
    crate::lowering::elaborate_generic(&typed, entry(&typed)).unwrap()
}

#[test]
fn borrowed_generic_requirements_preserve_input_proofs_and_exclusive_loans() {
    let mut valid = borrowed_requirement("right", "< 10");
    let discharged = discharge(&mut valid, &mut crate::ProofSearchActivity::default()).unwrap();
    let entry = discharged.machines.get(id(1)).unwrap();
    assert!(entry.conflicts.is_empty());
    assert!(entry.unestablished().next().is_none());
    assert!(
        entry.verdicts.values().all(Result::is_ok),
        "{:?}",
        entry.verdicts
    );

    let mut missing_input = borrowed_requirement("right", "<= 10");
    let discharged = discharge(
        &mut missing_input,
        &mut crate::ProofSearchActivity::default(),
    )
    .unwrap();
    assert!(
        discharged
            .machines
            .get(id(1))
            .unwrap()
            .verdicts
            .values()
            .any(Result::is_err)
    );

    let mut alias = borrowed_requirement("left", "< 10");
    let discharged = discharge(&mut alias, &mut crate::ProofSearchActivity::default()).unwrap();
    assert!(!discharged.machines.get(id(1)).unwrap().conflicts.is_empty());
}

fn conformer_contracts(member: &str, plain: &str) -> Vec<RouteVerdict> {
    let text = format!(
        r#"
trait Step {{
    machine apply(value: u32) -> u32
    requires value > 0
    ensures result < value
;
}}
Previous satisfies Step {{
    {member}
}}
{plain}
machine entry() {{}}
"#
    );
    compilation_results_for_subjects(&crate::prepare_fixture(typed(&text)), &[None])
        .into_iter()
        .map(Result::unwrap)
        .collect()
}

#[test]
fn inline_conformers_inherit_the_requirements_logical_contract() {
    // The member deliberately uses another formal name: inherited clauses
    // refer to the same logical input by position, not by its spelling.
    let verdicts = conformer_contracts("machine apply(input: u32) -> u32 { input - 1 }", "");
    for verdict in verdicts {
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    }
}

#[test]
fn an_omitted_member_guarantee_still_has_to_hold_of_the_actual_body() {
    let verdicts = conformer_contracts("machine apply(input: u32) -> u32 { input }", "");
    assert!(
        verdicts.iter().all(|verdict| matches!(
            verdict,
            RouteVerdict::Accepted(_) | RouteVerdict::Rejected { .. }
        )),
        "{verdicts:?}"
    );
    assert!(
        verdicts.iter().any(|verdict| matches!(
            verdict, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
        )),
        "{verdicts:?}"
    );
}

#[test]
fn a_requirement_does_not_replace_written_inputs_or_donate_them_to_a_selection() {
    for (member, plain) in [
        // The originating requirement admits one, so this omission must
        // not infer the narrower input >= 2 that a private helper could.
        ("machine apply(input: u32) -> u32 { input - 2 }", ""),
        (
            "machine apply(input: u32) -> u32 requires true { input - 1 }",
            "",
        ),
        (
            "Step::apply = previous;",
            "machine previous(input: u32) -> u32 requires true { input - 1 }",
        ),
    ] {
        let verdicts = conformer_contracts(member, plain);
        assert!(
            verdicts.iter().all(|verdict| matches!(
                verdict,
                RouteVerdict::Accepted(_) | RouteVerdict::Rejected { .. }
            )),
            "{verdicts:?}"
        );
        assert!(verdicts.iter().any(|verdict| matches!(
            verdict, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
        )), "{verdicts:?}");
    }
}

fn declared_source(contract: &str, body: &str, actual: &str, promised: &str) -> String {
    format!(
        r#"
trait Step {{
    machine apply(value: u32) -> u32
    requires value > 0
    ensures result < value
;
}}
machine previous(input: u32) -> u32 satisfies Step::apply
{contract}
{{ {body} }}
machine entry() -> u32
{promised}
{{ previous({actual}) }}
"#
    )
}

fn declared_verdicts(text: &str) -> Vec<RouteVerdict> {
    compilation_verdicts_of(&crate::prepare_fixture(typed(text)))
}

fn compilation_verdicts_of(typed: &prepared_source::PreparedTypedTrees) -> Vec<RouteVerdict> {
    compilation_results_for_subjects(typed, &[])
        .into_iter()
        .map(Result::unwrap)
        .collect()
}

pub(in crate::tests) fn compilation_results_of(
    typed: &crate::source_state::TypedTrees,
) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    compilation_results_for_subjects(&crate::prepare_fixture(typed.clone()), &[])
}

pub(in crate::tests) fn compilation_results_for_subjects(
    typed: &prepared_source::PreparedTypedTrees,
    subjects: &[Option<semantic_vocabulary::PackageKeyIdentity>],
) -> Vec<Result<RouteVerdict, crate::CompilationRefusal>> {
    let entry = entry(typed.trees());
    let prepared = crate::lowering::prepare_compilation(
        typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower to checker input")
    .program;
    // Every prepared proof module is judged, including independent body and
    // applied-selection witnesses. Their number is not the number of source
    // conformers; the behavioral assertions below apply to every verdict.
    let expected_verdicts = match &prepared {
        terminal_check_tables::compilation::TerminalCompilation::Prepared(program) => {
            1 + program.forms.len() + program.witnesses.len()
        }
        _ => 1,
    };
    let verdicts = crate::judge_compilation(prepared);
    assert_eq!(verdicts.len(), expected_verdicts);
    verdicts
}

#[test]
fn an_executable_satisfier_keeps_its_concrete_trait_requirement() {
    let good = r#"
trait Convert<T> {
    machine read(tag: T, x: u32) -> u32 ensures result == x;
}
machine narrow(tag: u8, x: u32) -> u32 satisfies Convert<u8>::read { x }
machine wide(tag: u16, x: u32) -> u32 satisfies Convert<u16>::read { x }
machine entry() -> u32 ensures result == 17u32 { narrow(1u8, wide(2u16, 17u32)) }
"#;
    let accepted = declared_verdicts(good);
    assert!(
        accepted
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{accepted:?}"
    );

    let wrong = good.replace("Convert<u16>::read { x }", "Convert<u16>::read { 0u32 }");
    let refused = declared_verdicts(&wrong);
    assert!(
        refused.iter().any(
            |verdict| matches!(verdict, RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. })))
        ),
        "{refused:?}"
    );
}

#[test]
fn a_declared_conformers_name_invokes_its_requirement() {
    let text = declared_source("", "input - 1", "7", "ensures result < 7");
    let mut verdicts = declared_verdicts(&text);
    for verdict in &verdicts {
        assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    }
    let RouteVerdict::Accepted(accepted) = verdicts.remove(0) else {
        unreachable!()
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert_eq!(
        status,
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Scalar(
                terminal_interpreter::TerminalScalarValue::Integer {
                    scalar_type: semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        32
                    )
                    .unwrap(),
                    value: semantic_vocabulary::IntegerValue::Unsigned(6),
                }
            )
        )
    );
}

#[test]
fn a_declared_conformers_written_body_contract_is_independently_owed() {
    for (contract, body, expected) in [("", "input", false), ("requires true", "input - 1", true)] {
        let verdicts = declared_verdicts(&declared_source(contract, body, "7", ""));
        assert!(
            matches!(&verdicts[1], RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| if expected {
                matches!(row.kind, ObligationKind::OperationSafety { .. })
            } else {
                matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            })),
            "{verdicts:?}"
        );
    }
}

#[test]
fn a_conformer_has_no_callable_direct_contract_beside_its_requirement() {
    for (actual, promised, input_failure) in [("0", "", true), ("7", "ensures result == 0", false)]
    {
        let verdicts = declared_verdicts(&declared_source(
            "requires true ensures result == 0",
            "0",
            actual,
            promised,
        ));
        assert!(
            matches!(&verdicts[1], RouteVerdict::Accepted(_)),
            "{verdicts:?}"
        );
        assert!(
            matches!(&verdicts[0], RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| if input_failure {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
            } else {
                matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            })),
            "{verdicts:?}"
        );
    }
}

#[test]
fn recursive_named_calls_in_a_body_witness_keep_the_requirement_inputs() {
    // A postcondition on a call cycle has no served inference rule. This
    // control isolates the named recursive call's input obligation.
    let text = declared_source("requires true terminates?", "previous(0)", "7", "")
        .replace("ensures result < value", "terminates?");
    let typed = typed(&text);
    let member = typed
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "previous")
        .unwrap();
    let Some([edge]) = typed.machine_trait_conformances(member).as_array() else {
        panic!("one declared edge")
    };
    let mut witness = crate::lowering::elaborate_witness(
        &typed,
        edge.symbol,
        edge.requirement_symbol,
        &[],
        member.symbol,
    )
    .unwrap();
    let discharged = discharge(&mut witness, &mut crate::ProofSearchActivity::default()).unwrap();
    let body = id(2);
    let tables = witness.tables.machines.get(body).unwrap();
    let judgments = discharged.machines.get(body).unwrap();
    assert!(
        tables.obligations.iter().any(|(obligation, row)| matches!(
            row.kind,
            ObligationKind::CallRequirement { .. }
        ) && judgments
            .verdicts
            .get(obligation)
            .is_some_and(Result::is_err)),
        "{judgments:?}"
    );
}

#[test]
fn a_boundary_conformer_is_not_a_named_direct_entry() {
    let text = declared_source("", "input - 1", "7", "")
        .replacen("trait Step", "boundary trait Step", 1)
        .replacen("requires value > 0", "reaches none requires value > 0", 1);
    let typed = crate::prepare_fixture(typed(&text));
    let entry = entry(typed.trees());
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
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
    assert!(
        matches!(verdicts.as_slice(), [Ok(RouteVerdict::Rejected { violations, .. })]
        if violations.iter().any(|violation| {
            violation
                .statement
                .contains("boundary conformer is callable only through its provider slot")
        })),
        "{verdicts:?}"
    );
}

#[test]
fn a_declared_conformers_call_keeps_the_requirement_reach_ceiling() {
    // conformances.md: a written requirement reach is a ceiling, so an ordinary
    // implementation may publish a narrower inferred reach while a written
    // ceiling on the implementation is still enforced at its call site.
    for (impl_reach, rejects_caller) in [("", false), (" reaches Service", true)] {
        let typed = crate::prepare_fixture(typed(&format!(
            r#"
boundary trait Service {{}}
trait Read {{
    machine value() -> u32 reaches Service;
}}
machine chosen() -> u32 satisfies Read::value{impl_reach} {{ 7 }}
machine entry() -> u32 reaches none {{ chosen() }}
"#
        )));
        let entry = entry(typed.trees());
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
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
        if rejects_caller {
            assert!(
                matches!(&verdicts[0], Ok(RouteVerdict::Rejected { exceeded, .. })
                if !exceeded.is_empty()),
                "{verdicts:?}"
            );
        } else {
            assert!(
                matches!(&verdicts[0], Ok(RouteVerdict::Accepted(_))),
                "{verdicts:?}"
            );
        }
        assert!(
            matches!(&verdicts[1], Ok(RouteVerdict::Accepted(_))),
            "{verdicts:?}"
        );
    }
}

#[test]
fn named_selected_calls_keep_their_public_reach_ceiling() {
    // conformances.md: an ordinary implementation may publish a narrower
    // written reach (`reaches none`) than its parent requirement (`reaches
    // Service`), while a written `reaches Service` ceiling on the
    // implementation still contributes that service ceiling at its call site.
    for (impl_reach, ceiling, expected_services, accepts) in [
        ("none", "none", 0, true),
        ("Service", "Service", 1, true),
        ("Service", "none", 1, false),
    ] {
        let typed = crate::prepare_fixture(typed(&format!(
            "boundary trait Service {{}}
             trait Read {{ machine value() -> u32 reaches Service; }}
             Named satisfies Read {{
                 machine value() -> u32 reaches {impl_reach} {{ 7 }}
             }}
             machine entry() -> u32 reaches {ceiling} {{ Named::value() }}"
        )));
        let entry = entry(typed.trees());
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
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
        if accepts {
            let Ok(RouteVerdict::Accepted(accepted)) = &verdicts[0] else {
                panic!("the written public ceiling covers the selected call: {verdicts:?}")
            };
            let module = &accepted.elaboration.module;
            let call = module.machines[0].module_invocations().next().unwrap();
            let contract = module
                .invocation_machine_contract(call.inputs.callee, call.inputs.required_contract)
                .unwrap();
            assert!(call.inputs.required_contract.is_some());
            assert_eq!(contract.published_service_ceiling.len(), expected_services);
            assert_eq!(
                module.machines[0].published_service_ceiling,
                contract.published_service_ceiling
            );
        } else {
            assert!(
                matches!(&verdicts[0], Ok(RouteVerdict::Rejected { exceeded, .. })
                    if !exceeded.is_empty()),
                "{verdicts:?}"
            );
        }
    }
}

#[test]
fn a_declared_conformer_cannot_be_rebound_by_a_selection_row() {
    let text = declared_source("", "input - 1", "7", "")
        + r#"
trait Other {
    machine apply(value: u32) -> u32
    requires value > 0 ensures result < value;
}

Rebound satisfies Other { Other::apply = previous; }
"#;
    let typed = crate::prepare_fixture(typed(&text));
    let trees = typed.trees();
    let entry = entry(trees);
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,

                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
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
    assert!(
        matches!(verdicts.as_slice(), [Ok(RouteVerdict::Rejected { violations, .. })]
        if violations.iter().any(|violation| violation.statement.contains("selection row cannot rebind a declared conformer"))),
        "the existing bound entry must not acquire another route: {verdicts:?}"
    );
    // Reached dependency obligations use the same witness admission even
    // when this compilation does not claim that declaration as a subject.
    let other = trees
        .traits()
        .iter()
        .find(|declared| declared.name.as_str() == "Other")
        .unwrap();
    let requirement = &trees.trait_machine_signatures(other)[0];
    let member = trees
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "previous")
        .unwrap();
    let Err(refusal) = crate::lowering::elaborate_witness(
        trees,
        other.symbol,
        requirement.symbol,
        &[],
        member.symbol,
    ) else {
        panic!("matching text cannot rebind an existing nominal route");
    };
    assert!(
        refusal
            .detail
            .contains("conformance witness cannot rebind a declared requirement")
    );
}

#[test]
fn a_reference_row_cannot_rebind_an_instantiated_requirement() {
    for (selected_type, accepts) in [("u32", true), ("u64", false)] {
        let text = format!(
            r#"
trait G<T> {{
    machine go(value: u32) -> u32 reaches none;
}}
Owner satisfies G<u32> {{
    machine go(value: u32) -> u32 reaches none {{ value }}
}}
Selected satisfies G<{selected_type}> {{ G::go = Owner::go; }}
machine entry() -> u32 reaches none {{ 7 }}
"#
        );
        let typed = crate::prepare_fixture(typed(&text));
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry(typed.trees())],
                    subjects: &[None],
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
        if accepts {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "{verdicts:?}"
            );
        } else {
            let [Ok(RouteVerdict::Rejected { violations, .. })] = verdicts.as_slice() else {
                panic!("equal signatures cannot rebind another trait application: {verdicts:?}");
            };
            assert!(
                violations.iter().any(|violation| violation
                    .statement
                    .contains("selection row cannot rebind a declared conformer")),
                "{violations:?}"
            );
        }
    }
}

#[test]
fn same_family_record_transport_discharges_proved_indices_and_refuses_unproved() {
    for (premise, accepts) in [("requires M == N", true), ("", false)] {
        let text = format!(
            r#"
data Bucket<const Limit: u64> [copy] {{
    value: u64;
}}
machine pass<const M: u64, const N: u64>(b: Bucket<M>) -> Bucket<N>
{premise}
reaches none {{
    let moved: Bucket<N> = b;
    moved
}}
machine entry() -> u64 reaches none {{
    let b: Bucket<6> = Bucket {{ value: 5u64 }};
    let moved: Bucket<6> = pass::<6, 6>(b);
    moved.value
}}
"#
        );
        let typed = crate::prepare_fixture(typed(&text));
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry(typed.trees())],
                    subjects: &[None],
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
        if accepts {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "{verdicts:?}"
            );
        } else {
            assert!(
                verdicts.iter().any(|verdict| matches!(
                    verdict,
                    Ok(RouteVerdict::Rejected { unproved, .. })
                        if unproved.iter().any(|obligation| {
                            matches!(
                                obligation.kind,
                                terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility { .. }
                            ) && obligation.reject_diagnostic().refusal_kind == Some(
                                diagnostics::CheckingRefusalKind::UnprovedRecordIndexCompatibility.into(),
                            )
                        })
                )),
                "expected RecordIndexCompatibility refusal, got: {verdicts:?}"
            );
        }
    }
}

#[test]
fn selecting_a_conformer_checks_its_evaluated_const_index() {
    let source = r"
trait G<const N: u64> { machine go(value: u32) -> u32 reaches none; }
Owner satisfies G<2 + 2> { machine go(value: u32) -> u32 reaches none { value } }
machine selected<const Implementation: G<4>>(value: u32) -> u32 reaches none {
    Implementation::go(value)
}
machine entry() -> u32 reaches none { selected::<Owner>(7u32) }
";
    let check = |text: &str| {
        try_typed(text)
            .map_err(|error| error.message)
            .and_then(|typed| {
                crate::preparation::prepare_typed_trees(typed, &[], &[])
                    .map_err(|errors| format!("{errors:?}"))
            })
            .map(|prepared| compilation_results_for_subjects(&prepared, &[None]))
    };
    let matched = check(source).unwrap();
    assert!(
        matched
            .iter()
            .all(|part| matches!(part, Ok(RouteVerdict::Accepted(_)))),
        "{matched:?}"
    );

    let mismatched = check(&source.replace("G<2 + 2>", "G<2 + 3>"));
    assert!(
        format!("{mismatched:?}").contains(
            "expected a complete `G` implementation with the instantiated trait arguments"
        ),
        "{mismatched:?}"
    );
}

#[test]
fn same_family_record_transport_through_generic_calls_accepts_proved_and_refuses_unproved() {
    for (premise, accepts) in [("requires M == N", true), ("", false)] {
        let text = format!(
            r#"
data Bucket<const Limit: u64> [copy] {{
    value: u64;
}}
machine take_doubled<const N: u64>(b: Bucket<2 * N>) -> u64
requires N < 1000
reaches none {{
    b.value
}}
machine pass_algebraic<const N: u64>(b: Bucket<N + N>) -> u64
requires N < 1000
reaches none {{
    take_doubled::<N>(b)
}}
machine bump<const N: u64>(b: @mutable Bucket<N>) reaches none {{
    b.value = b.value +% 1u64;
}}
machine forward_bump<const M: u64, const N: u64>(b: @mutable Bucket<M>)
{premise}
reaches none {{
    bump::<N>(b);
}}
machine entry() -> u64 reaches none {{
    mutable b: Bucket<6> = Bucket {{ value: 5u64 }};
    let a: u64 = pass_algebraic::<3>(b);
    forward_bump::<6, 6>(@mutable b);
    a +% b.value
}}
"#
        );
        let typed = crate::prepare_fixture(typed(&text));
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry(typed.trees())],
                    subjects: &[None],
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
        if accepts {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "{verdicts:?}"
            );
        } else {
            assert!(
                verdicts.iter().any(|verdict| matches!(
                    verdict,
                    Ok(RouteVerdict::Rejected { unproved, .. })
                        if unproved.iter().any(|obligation| {
                            matches!(
                                obligation.kind,
                                terminal_check_tables::obligations::ObligationKind::RecordIndexCompatibility { .. }
                            )
                        })
                )),
                "expected RecordIndexCompatibility refusal, got: {verdicts:?}"
            );
        }
    }
}

#[test]
fn selection_row_accepts_same_const_generic_requirement_and_refuses_unequal_index() {
    for (owner_index, accepts) in [("2 + 2", true), ("2 + 3", false)] {
        let text = format!(
            r#"
trait G<const N: u64> {{
    machine go() -> u32 reaches none;
}}
Owner satisfies G<{owner_index}> {{
    machine go() -> u32 reaches none {{ 42u32 }}
}}
Selected satisfies G<4> {{
    G::go = Owner::go;
}}
machine entry() -> u32 reaches none {{
    Selected::go()
}}
"#
        );
        let typed = crate::prepare_fixture(typed(&text));
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry(typed.trees())],
                    subjects: &[None],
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
        if accepts {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, Ok(RouteVerdict::Accepted(_)))),
                "{verdicts:?}"
            );
        } else {
            assert!(
                verdicts.iter().any(|verdict| matches!(
                    verdict,
                    Ok(RouteVerdict::Rejected { violations, .. })
                        if violations.iter().any(|violation| violation
                            .statement
                            .contains("selection row cannot rebind a declared conformer"))
                )),
                "expected selection row refusal, got: {verdicts:?}"
            );
        }
    }
}

#[test]
fn an_own_progress_promise_does_not_change_a_silent_requirement_contract() {
    let mut published = Vec::new();
    for contract in ["terminates?", ""] {
        let verdicts = declared_verdicts(&declared_source(contract, "input - 1", "7", "").replace(
            "ensures result < value;",
            "ensures result < value terminates?;",
        ));
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_)))
        );
        let RouteVerdict::Accepted(closure) = &verdicts[0] else {
            unreachable!()
        };
        let member = closure.elaboration.module.machine(id(2)).unwrap();
        published.push(member.declaration.as_ref().unwrap().contract);
    }
    assert_eq!(
        published[0], published[1],
        "only the requirement's advertised progress belongs in the routed contract"
    );
}

fn inline_parameter_prepared(actual: &str, guarantee: &str) -> prepared_source::PreparedTypedTrees {
    inline_parameter_prepared_with(actual, guarantee, typed)
}

fn inline_parameter_prepared_with(
    actual: &str,
    guarantee: &str,
    read: impl FnOnce(&str) -> crate::source_state::TypedTrees,
) -> prepared_source::PreparedTypedTrees {
    let text = format!(
        r#"
trait Step {{
    machine apply(value: u32) -> u32
    requires value > 0 ensures result < value;
}}
Inline satisfies Step {{
    machine apply(input: u32) -> u32
    requires true ensures result == 0 {{ 0 }}
}}
machine relay<const Chosen: Step>() -> u32
requires true
{guarantee}
{{ Chosen::apply({actual}) }}
machine entry() -> u32 {{ relay::<Inline>() }}
"#
    );
    // Use the actual specialization pass, retaining the exact source
    // parameter dispatch and selected realization it produces.
    crate::preparation::prepare_typed_trees(read(&text), &[], &[]).unwrap()
}

fn inline_parameter_read(
    prepared: &crate::source_state::FrozenTypedTrees,
    publication: terminal_codec::TerminalPublication,
) -> Checked<crate::lowering::Elaboration> {
    let entry = entry(prepared);
    crate::lowering::elaborate_for(
        prepared,
        crate::lowering::Compilation {
            calling: None,
            providers: None,

            declaration_metadata: &[],
            entries: &[entry],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        publication,
    )
}

fn inline_parameter_dispatch(actual: &str, guarantee: &str) -> crate::lowering::Elaboration {
    let prepared = inline_parameter_prepared(actual, guarantee);
    let elaboration = inline_parameter_read(
        prepared.trees(),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    assert_eq!(
        elaboration.selections.len(),
        1,
        "one genuinely prepared parameter dispatch"
    );
    elaboration
}

#[test]
fn an_owned_inline_parameter_dispatch_owes_the_requirement_inputs() {
    for (actual, accepted) in [("7", true), ("0", false)] {
        let mut elaboration = inline_parameter_dispatch(actual, "");
        let caller = elaboration.selections[0].caller;
        let found =
            discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap();
        let tables = elaboration.tables.machines.get(caller).unwrap();
        let judgments = found.machines.get(caller).unwrap();
        let calls: Vec<_> = tables
            .obligations
            .iter()
            .filter(|(_, row)| matches!(row.kind, ObligationKind::CallRequirement { .. }))
            .collect();
        assert_eq!(
            calls.len(),
            1,
            "own requires true must not erase the requirement input"
        );
        assert_eq!(
            judgments.verdicts.get(calls[0].0).unwrap().is_ok(),
            accepted
        );
    }
}

#[test]
fn an_owned_inline_parameter_dispatch_exposes_only_the_requirement_guarantee() {
    let mut elaboration = inline_parameter_dispatch("7", "ensures result == 0");
    let caller = elaboration.selections[0].caller;
    let found = discharge(&mut elaboration, &mut crate::ProofSearchActivity::default()).unwrap();
    let tables = elaboration.tables.machines.get(caller).unwrap();
    let judgments = found.machines.get(caller).unwrap();
    assert!(
        tables.obligations.iter().any(|(obligation, row)| matches!(
            row.kind,
            ObligationKind::NormalGuarantee { .. }
        ) && judgments
            .verdicts
            .get(obligation)
            .is_some_and(Result::is_err)),
        "the implementation's stronger result == 0 is not the routed guarantee"
    );
}

#[test]
fn an_owned_inline_parameter_dispatch_keeps_exact_selection_checks() {
    use crate::source_state::expression::ExpressionNode;

    for (corruption, expected) in [
        (
            0,
            "static record receiver lost its current binder or caller",
        ),
        (1, "changed its requirement or supplying owner"),
        (2, "call"),
    ] {
        let mut prepared = inline_parameter_prepared("7", "").into_inner();
        let (expression, application) = prepared
            .expression_table
            .iter_expressions()
            .find_map(|(expression, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                let app = call.authored_machine_application;
                (app.is_valid()
                    && prepared
                        .expression_table
                        .static_machine_application(app)
                        .source_record_receiver
                        .is_some())
                .then_some((expression, app))
            })
            .expect("one generated static record requirement call");
        match corruption {
            0 => {
                prepared
                    .expression_table
                    .static_machine_application_mut(application)
                    .source_record_receiver = Some(Default::default());
            }
            1 => {
                prepared
                    .expression_table
                    .static_machine_application_mut(application)
                    .lexical_owner = Default::default();
            }
            2 => {
                let ExpressionNode::Call(call) =
                    prepared.expression_table.expression_mut(expression)
                else {
                    panic!("selected call");
                };
                call.target_symbol = Default::default();
            }
            _ => unreachable!(),
        }
        let prepared = prepared.into();
        let Err(refusal) =
            inline_parameter_read(&prepared, terminal_codec::TerminalPublication::Invocation)
        else {
            panic!("a changed selection must refuse: {expected}");
        };
        assert!(refusal.detail.contains(expected), "{refusal:?}");
    }
}

#[test]
fn an_anonymous_parameter_application_cannot_transfer_its_template_identity() {
    let prepared = inline_parameter_prepared_with("7", "", |text| {
        try_typed_in_package(text, None).expect("type the unowned invocation")
    });
    let trees = prepared.trees();
    let first =
        inline_parameter_read(trees, terminal_codec::TerminalPublication::Invocation).unwrap();
    let second =
        inline_parameter_read(trees, terminal_codec::TerminalPublication::Invocation).unwrap();
    let template = |elaboration: &crate::lowering::Elaboration| {
        elaboration
            .module
            .machines
            .iter()
            .find_map(|machine| machine.declaration.as_ref()?.specialization.as_ref())
            .unwrap()
            .template
            .clone()
    };
    let first_template = template(&first);
    let second_template = template(&second);
    assert!(
        first
            .module
            .identities
            .is_invocation_local(first_template.identity())
    );
    assert!(
        !first_template.same_identity_as(
            &first.module.identities,
            &second_template,
            &second.module.identities,
        ),
        "equal source bytes do not transfer an invocation's declaration authority"
    );
    let Err(refusal) = inline_parameter_read(trees, terminal_codec::TerminalPublication::Portable)
    else {
        panic!("anonymous specialization must not acquire a hermetic package owner");
    };
    // Portable publication needs a real source owner before the anonymous
    // specialization can even ask for a hermetic template identity.
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert_eq!(
        refusal.site.in_machine().unwrap().1,
        terminal_check_tables::Construct::Machine
    );
    assert!(
        refusal
            .detail
            .contains("no exact package or toolchain owner"),
        "{refusal:?}"
    );
}

#[test]
fn an_anonymous_parameter_application_rejects_a_foreign_template_handle() {
    let mut prepared = inline_parameter_prepared_with("7", "", |text| {
        try_typed_in_package(text, None).expect("type the unowned invocation")
    })
    .into_inner();
    let template = prepared.machine_specializations[0].template;
    prepared.machine_specializations.edit(|rows| {
        rows[0].template =
            symbols::SymbolHandle::from_parts(template.arena_index(), template.generation() + 1)
    });
    assert!(
        !prepared
            .symbols
            .symbols()
            .nodes()
            .is_valid(prepared.machine_specializations[0].template)
    );
    let prepared = prepared.into();
    let Err(refusal) =
        inline_parameter_read(&prepared, terminal_codec::TerminalPublication::Invocation)
    else {
        panic!("a foreign generation cannot supply the specialization's template");
    };
    assert!(
        refusal
            .detail
            .contains("executable application lost its template machine"),
        "{refusal:?}"
    );
}

fn required_progress_source(body: &str) -> String {
    format!(
        r#"
trait Finish {{
    machine finish() -> u32;
}}
machine finish() -> u32 satisfies Finish::finish {{ {body} }}
machine entry() -> u32 {{ finish() }}
"#
    )
}

#[test]
fn a_declared_conformer_inherits_a_bare_required_termination_promise() {
    let mut verdicts = declared_verdicts(&required_progress_source("7"));
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );
    let RouteVerdict::Accepted(accepted) = verdicts.remove(0) else {
        unreachable!()
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(7),
                        ..
                    }
                )
            )
        ),
        "{status:?}"
    );
}

#[test]
fn an_inherited_termination_promise_does_not_validate_an_unranked_cycle() {
    let source = required_progress_source("finish()");
    // The second caller supplies no separate progress obligation. The
    // callee must still keep the promise inherited from its requirement.
    let silent_caller = source.replacen(
        "machine entry() -> u32",
        "machine entry() -> u32 terminates?",
        1,
    );
    assert_ne!(source, silent_caller);
    for source in [&source, &silent_caller] {
        let Err(refusal) = invocation(typed(source)) else {
            panic!("the requirement promise is owed by the actual recursive body");
        };
        assert_eq!(refusal.reason, RefusalReason::Violation);
        assert!(
            refusal
                .detail
                .contains("recursive machine-call cycle has no ordinary termination proof"),
            "{refusal:?}"
        );
    }
}

fn named_owned_source(actual: &str, promised: &str, body: &str) -> String {
    format!(
        r#"
trait Step {{
    machine apply(value: u32) -> u32
    requires value > 0 ensures result < value;
}}
Inline satisfies Step {{
    machine apply(input: u32) -> u32
    requires true ensures result == 0 {{ {body} }}
}}
machine entry() -> u32 {promised} {{ Inline::apply({actual}) }}
"#
    )
}

#[test]
fn a_named_owned_inline_member_calls_through_its_requirement() {
    let text = named_owned_source("7", "", "0");
    let prepared = typed(&text);
    for node in prepared.expression_table.expression_nodes() {
        if let crate::source_state::expression::ExpressionNode::Call(call) = node {
            let selection = prepared
                .authored_declaration_selections()
                .get(call.authored_call_selection.unwrap())
                .unwrap();
            assert!(
                matches!(selection.target(), crate::source_state::AuthoredDeclarationSelectionTarget::Resolved(selected)
                if selected.selected_symbol() == call.target_symbol),
                "the public requirement must be closed before lowering"
            );
            let namespace = prepared
                .expression_table
                .name_path_node(call.receiver)
                .unwrap()
                .symbol;
            let (owner, row, _) = prepared
                .named_conformance_member(namespace, call.target_symbol)
                .unwrap()
                .unwrap();
            assert_eq!(owner.symbol, namespace);
            assert_eq!(row.requirement, call.target_symbol);
        }
    }
    let mut verdicts = declared_verdicts(&text);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );
    let RouteVerdict::Accepted(accepted) = verdicts.remove(0) else {
        unreachable!()
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        ..
                    }
                )
            )
        ),
        "{status:?}"
    );
}

#[test]
fn a_named_owned_member_keeps_public_inputs_and_guarantees() {
    for (actual, promised, bad_input) in [("0", "", true), ("7", "ensures result == 0", false)] {
        let program = crate::prepare_fixture(typed(&named_owned_source(actual, promised, "0")));
        let entry = entry(program.trees());
        let mut conformances = program.trees().conformances().iter();
        let conformance = conformances
            .next()
            .expect("the authored Inline conformance");
        assert!(conformances.next().is_none());
        let [row] = conformance.rows.as_slice() else {
            panic!("the named map owns exactly its authored Step::apply row");
        };
        assert_eq!(row.declaring_trait, conformance.trait_symbol);
        assert!(row.source.owns_realization());
        let prepared_source = crate::lowering::prepare_compilation(
            &program,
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
        .expect("fixture must lower to checker input");
        assert_eq!(prepared_source.source.forms.len(), 2);
        assert!(prepared_source.source.forms.iter().all(Option::is_some));
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
            prepared_source.program
        else {
            panic!("the same authored program must reach ordinary Terminal judgment");
        };
        assert!(prepared.forms.is_empty());
        assert!(prepared.arrivals.is_empty());
        // The selected call's header agrees with the owning row, so the call
        // proves the same refinement as the body's own conformance and
        // shares its one witness instead of proving a second copy.
        assert_eq!(prepared.witnesses.len(), 1);
        assert_eq!(prepared.selection_witnesses, [(0, 0)]);
        let closure = prepared.closure.as_ref().expect("the actual entry closure");
        assert_eq!(closure.machines.get(id(1)), Some(&entry));
        let [selected] = closure.selections.as_slice() else {
            panic!("the actual source makes one named call");
        };
        assert_eq!(selected.caller, id(1));
        assert_eq!(selected.declaring_trait, row.declaring_trait);
        assert_eq!(selected.requirement, row.requirement);
        assert_eq!(
            closure.machines.get(selected.implementation),
            Some(&row.realization_machine)
        );
        assert!(selected.required_contract.is_some());
        for witness in &prepared.witnesses {
            let witness = witness
                .as_ref()
                .expect("both source witnesses were prepared");
            let Some(semantic_vocabulary::TargetMachineCallable::Machine(root)) =
                witness.module.entry
            else {
                panic!("each logical witness has its actual requirement root");
            };
            assert_eq!(witness.machines.get(root), Some(&row.requirement));
            let bodies = witness
                .machines
                .values()
                .filter(|symbol| **symbol == row.realization_machine)
                .count();
            assert_eq!(
                bodies, 1,
                "each witness checks the exact authored Inline body"
            );
        }
        let verdicts = crate::judge_compilation(
            terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared),
        )
        .into_iter()
        .map(Result::unwrap)
        .collect::<Vec<_>>();
        assert_eq!(verdicts.len(), 2, "{verdicts:?}");
        let RouteVerdict::Rejected { unproved, .. } = &verdicts[0] else {
            panic!("{verdicts:?}")
        };
        assert!(
            unproved.iter().any(|row| if bad_input {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
            } else {
                matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            }),
            "{verdicts:?}"
        );
        assert!(
            matches!(verdicts[1], RouteVerdict::Accepted(_)),
            "the shared own-body witness remains valid: {verdicts:?}"
        );
    }
}

#[test]
fn a_named_owned_member_still_owes_its_actual_body() {
    let verdicts = declared_verdicts(&named_owned_source("7", "", "1"));
    assert!(
        verdicts.iter().any(|verdict| matches!(verdict,
        RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|row|
            matches!(row.kind, ObligationKind::NormalGuarantee { .. })))),
        "{verdicts:?}"
    );
}

#[test]
fn a_named_owned_resultless_call_keeps_its_requirement() {
    for (actual, accepted) in [(7, true), (0, false)] {
        let text = format!(
            r#"
trait Step {{ machine apply(value: u32) requires value > 0; }}
Inline satisfies Step {{ machine apply(input: u32) requires true {{ }} }}
machine entry() {{ Inline::apply({actual}); }}
"#
        );
        let verdicts = declared_verdicts(&text);
        assert_eq!(
            matches!(verdicts[0], RouteVerdict::Accepted(_)),
            accepted,
            "{verdicts:?}"
        );
        if !accepted {
            let RouteVerdict::Rejected { unproved, .. } = &verdicts[0] else {
                panic!("{verdicts:?}")
            };
            assert!(
                unproved
                    .iter()
                    .any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })),
                "{verdicts:?}"
            );
        }
    }
}

#[test]
fn a_named_boundary_implementation_has_no_direct_entry() {
    let text = r#"
boundary trait Step {
    machine apply(value: u32) -> u32
    requires value > 0 ensures result < value reaches none;
}
Inline satisfies Step {
    machine apply(input: u32) -> u32
    requires true ensures result == 0 reaches none { 0 }
}
machine entry() -> u32 reaches none { Inline::apply(7) }
"#;
    let Err(refusal) = invocation(typed(text)) else {
        panic!("a boundary implementation requires its provider slot")
    };
    assert!(
        refusal
            .detail
            .contains("boundary conformer is callable only through its provider slot"),
        "{refusal:?}"
    );
}

fn named_two_packages(public_map: bool) -> crate::source_state::TypedTrees {
    let visibility = if public_map { "public " } else { "" };
    let library = format!(
        r#"
public trait Step {{
    machine apply(value: u32) -> u32
    requires value > 0 ensures result < value;
}}
machine private_apply(input: u32) -> u32
requires true ensures result == 0 {{ 0 }}
{visibility}Inline satisfies Step {{
    Step::apply = private_apply;
}}
"#
    );
    let client = "machine entry() -> u32 { Inline::apply(7) }";
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut syntax = None;
    let mut source_ids = Vec::new();
    for (path, root, text, identity) in [
        ("library/api.omg", "library", library.as_str(), [1; 32]),
        ("client/main.omg", "client", client, [2; 32]),
    ] {
        let id = sources
            .add_checked_instance(
                path.into(),
                text,
                root.into(),
                Some(semantic_vocabulary::PackageKeyIdentity::from_digest(identity).unwrap()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        source_ids.push(id);
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        if let Some(syntax) = &mut syntax {
            crate::frontend_fixture::parse(syntax, id, &tokens).unwrap();
        } else {
            syntax =
                Some(crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap());
        }
    }
    let mut request = crate::resolution::ResolutionRequest::new(syntax.unwrap());
    request.sources = Some(Arc::new(sources));
    request
        .top_level_bindings
        .push(crate::source_symbols::SourceScopedTopLevelBinding::new(
            source_ids[1],
            source_ids[0],
            "Inline",
        ));
    let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
    crate::typing::lower_symbol_resolved_trees(&resolved).unwrap()
}

#[test]
fn a_named_map_controls_visibility_without_publishing_its_private_body() {
    let prepared = crate::prepare_fixture(named_two_packages(true));
    let verdicts = compilation_verdicts_of(&prepared);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );
    let private_map = named_two_packages(false);
    let Err(refusal) = invocation(private_map) else {
        panic!("a private map cannot be named by another package")
    };
    assert!(
        refusal
            .detail
            .contains("private machine of another package"),
        "{refusal:?}"
    );

    // A generated bare call cannot borrow the public map's visibility.
    // Retain the real source and body, removing only the routed selection.
    let mut bare = prepared.into_inner();
    let (handle, body) = bare
        .expression_table
        .expression_entries()
        .find_map(|(handle, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            let namespace = bare.expression_table.name_path_node(call.receiver)?.symbol;
            let (_, row, _) = bare
                .named_conformance_member(namespace, call.target_symbol)
                .ok()??;
            Some((handle, row.realization_machine))
        })
        .unwrap();
    assert!(!bare.machine_by_symbol(body).unwrap().is_public);
    let crate::source_state::expression::ExpressionNode::Call(call) =
        bare.expression_table.expression_mut(handle)
    else {
        unreachable!()
    };
    call.target_symbol = body;
    call.receiver = Default::default();
    call.authored_call_selection = None;
    call.authored_call_binding = None;
    call.authored_machine_application = Default::default();
    let Err(refusal) = invocation(bare) else {
        panic!("the private body has no direct foreign entry")
    };
    assert!(
        refusal
            .detail
            .contains("private machine of another package"),
        "{refusal:?}"
    );
}

fn closed_named_source(actual: &str, promised: &str, body: &str) -> String {
    named_owned_source(actual, promised, body)
        .replacen("trait Step {", "trait Step<Value> {", 1)
        .replacen(
            "machine apply(value: u32) -> u32",
            "machine apply(value: Value) -> Value",
            1,
        )
        .replacen("Inline satisfies Step {", "Inline satisfies Step<u32> {", 1)
}

fn assert_named_invocation_value(
    mut verdicts: Vec<RouteVerdict>,
    expected: semantic_vocabulary::IntegerValue,
) {
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );
    let RouteVerdict::Accepted(accepted) = verdicts.remove(0) else {
        unreachable!()
    };
    let publication = accepted.publish_invocation().unwrap();
    let program =
        terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
    let mut instance = program.instantiate(Default::default()).unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(1_000))
        .unwrap();
    assert!(
        matches!(
            &status,
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::Integer {
                        value,
                        ..
                    }
                )
            ) if value == &expected
        ),
        "{status:?}"
    );
}

#[test]
fn a_closed_named_trait_application_keeps_its_applied_contract() {
    assert_named_invocation_value(
        declared_verdicts(&closed_named_source("7", "", "0")),
        semantic_vocabulary::IntegerValue::Unsigned(0),
    );
}

#[test]
fn a_closed_named_member_exposes_only_its_applied_requirement() {
    for (actual, promised, bad_input) in [("0", "", true), ("7", "ensures result == 0", false)] {
        let verdicts = declared_verdicts(&closed_named_source(actual, promised, "0"));
        assert!(
            matches!(&verdicts[0], RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| if bad_input {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
            } else {
                matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            })),
            "{verdicts:?}"
        );
        assert!(
            matches!(verdicts[1], RouteVerdict::Accepted(_)),
            "the owning body's private clauses remain valid: {verdicts:?}"
        );
    }
}

#[test]
fn a_closed_named_member_still_owes_its_weaker_written_inputs() {
    let text = closed_named_source("7", "", "input - 1").replacen(
        "ensures result == 0",
        "ensures result < input",
        1,
    );
    let verdicts = declared_verdicts(&text);
    assert!(
        matches!(&verdicts[0], RouteVerdict::Accepted(_)),
        "the runtime body is safe under the public positive input: {verdicts:?}"
    );
    assert!(
        matches!(&verdicts[1], RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))),
        "the own body still admits zero under its written requires true: {verdicts:?}"
    );
}

#[test]
fn a_closed_named_member_inherits_its_applied_logical_contract() {
    for (body, accepted) in [("0", true), ("input", false)] {
        let text =
            closed_named_source("7", "", body).replacen("requires true ensures result == 0", "", 1);
        let verdicts = declared_verdicts(&text);
        if accepted {
            assert!(
                verdicts
                    .iter()
                    .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
                "{verdicts:?}"
            );
        } else {
            assert!(
                matches!(&verdicts[1], RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))),
                "the actual body owes the inherited result clause: {verdicts:?}"
            );
        }
    }
}

#[test]
fn closed_named_members_keep_two_applications_of_one_trait_distinct() {
    let text = r#"
trait Step<Value> {
    machine apply(value: Value) -> Value
    requires value > 0 ensures result < value;
}
Small satisfies Step<u32> {
    machine apply(input: u32) -> u32
    requires true ensures result == 0 { 0 }
}
Large satisfies Step<u64> {
    machine apply(input: u64) -> u64
    requires input > 0 ensures result < input { input - 1 }
}
machine entry() -> u64 {
    let first: u32 = Small::apply(7);
    Large::apply(9)
}
"#;
    let prepared = crate::prepare_fixture(typed(text));
    let verdicts = compilation_verdicts_of(&prepared);
    let RouteVerdict::Accepted(accepted) = &verdicts[0] else {
        panic!("both applied calls must be accepted")
    };
    let [small, large] = accepted.elaboration.selections.as_slice() else {
        panic!("the entry must retain both selected operations")
    };
    assert_eq!(small.declaring_trait, large.declaring_trait);
    assert_eq!(small.requirement, large.requirement);
    assert!(small.required_contract.is_some());
    assert!(large.required_contract.is_some());
    assert_ne!(small.required_contract, large.required_contract);
    assert_ne!(small.implementation, large.implementation);
    assert_named_invocation_value(verdicts, semantic_vocabulary::IntegerValue::Unsigned(8));
}

#[test]
fn a_closed_named_witness_cannot_borrow_another_application_scope() {
    let wrong_application = closed_named_source("7", "", "0").replacen("Step<u32>", "Step<u64>", 1);
    let Err(refusal) = invocation(typed(&wrong_application)) else {
        panic!("a u32 body cannot serve the u64 application")
    };
    assert!(
        refusal
            .detail
            .contains("member signature differs from its requirement"),
        "{refusal:?}"
    );

    let text = format!(
        "{}{}",
        closed_named_source("7", "", "0"),
        r#"
trait Other<Value> {
    machine apply(value: Value) -> Value
    requires value > 0 ensures result < value;
}
machine plain(input: u32) -> u32
requires input > 0 ensures result < input { input - 1 }
"#
    );
    let prepared = typed(&text);
    let step = prepared
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Step")
        .unwrap();
    let other = prepared
        .traits()
        .iter()
        .find(|owner| owner.name.as_str() == "Other")
        .unwrap();
    let owned = prepared
        .machines()
        .iter()
        .find(|machine| {
            prepared
                .owned_conformance_realization(machine.symbol)
                .is_some()
        })
        .unwrap();
    let plain = prepared
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "plain")
        .unwrap();
    let Err(refusal) = crate::lowering::elaborate_witness(
        &prepared,
        other.symbol,
        prepared.trait_machine_signatures(other)[0].symbol,
        &[],
        owned.symbol,
    ) else {
        panic!("matching shapes cannot rebind the owning requirement")
    };
    assert!(
        refusal.detail.contains("conformance witness cannot rebind"),
        "{refusal:?}"
    );

    let Err(refusal) = crate::lowering::elaborate_witness(
        &prepared,
        step.symbol,
        prepared.trait_machine_signatures(step)[0].symbol,
        &[],
        plain.symbol,
    ) else {
        panic!("a plain body cannot infer an application from an available map")
    };
    assert!(
        refusal
            .detail
            .contains("witness needs its exact closed trait application"),
        "{refusal:?}"
    );
}

fn generic_named_map_source() -> &'static str {
    r#"
trait Step<Value> {
    machine apply(value: Value) -> Value reaches none;
}
Selected<Value> satisfies Step<Value> {
    machine apply(input: Value) -> Value reaches none { input }
}
machine entry() -> u32 reaches none { Selected::<u32>::apply(7) }
"#
}

fn generic_named_map_call(
    program: &crate::source_state::TypedTrees,
) -> &crate::source_state::expression::TableCallExpression {
    let mut calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            program
                .expression_table
                .name_path_node(call.receiver)
                .filter(|path| program.conformance_by_symbol(path.symbol).is_some())
                .map(|_| call)
        });
    let call = calls.next().expect("one direct named map call");
    assert!(calls.next().is_none());
    call
}

#[test]
fn generic_named_map_source_retains_its_explicit_application() {
    let program = typed(generic_named_map_source());
    let call = generic_named_map_call(&program);
    let (owner, row, signature) = program
        .named_conformance_call_member(call)
        .unwrap()
        .unwrap();
    assert_eq!(program.conformance_type_parameters(owner).len(), 1);
    assert_eq!(row.requirement, call.target_symbol);
    assert_eq!(signature.symbol, row.requirement);
    let carrier = program
        .primitive_type_reference(signature.return_type)
        .and_then(|primitive| primitive.fixed_integer())
        .expect("the public result retains its canonical integer carrier");
    assert_eq!((carrier.width(), carrier.is_signed()), (32, false));
    let selection = program
        .authored_declaration_selections()
        .get(call.authored_call_selection.unwrap())
        .unwrap();
    assert_eq!(
        selection.target().as_resolved().unwrap().selected_symbol(),
        row.requirement
    );
    assert_ne!(row.requirement, row.realization_state);
    assert!(
        program
            .named_conformance_member(owner.symbol, row.requirement)
            .is_err(),
        "a bare generic map cannot borrow the call's explicit application"
    );
}

#[test]
fn generic_named_map_source_refuses_missing_foreign_or_rebound_applications() {
    let program = typed(generic_named_map_source());
    let call = generic_named_map_call(&program);
    let (_, row, _) = program
        .named_conformance_call_member(call)
        .unwrap()
        .unwrap();
    let mut missing = call.clone();
    missing.requirement_application = crate::source_state::types::TypeReferenceHandle::invalid();
    assert!(program.named_conformance_call_member(&missing).is_err());
    let mut foreign = call.clone();
    foreign.requirement_application = crate::source_state::types::TypeReferenceHandle::from_parts(
        call.requirement_application.arena_index(),
        call.requirement_application.generation() + 1,
    );
    assert!(program.named_conformance_call_member(&foreign).is_err());
    let mut source = call.clone();
    source.authored_machine_application =
        crate::source_state::static_applications::StaticMachineApplicationHandle::from_parts(
            call.authored_machine_application.arena_index(),
            call.authored_machine_application.generation() + 1,
        );
    assert!(program.named_conformance_call_member(&source).is_err());
    let mut body = call.clone();
    body.target_symbol = row.realization_state;
    assert!(
        program.named_conformance_call_member(&body).is_err(),
        "the owning body cannot replace its public requirement selection"
    );
}

#[test]
fn generic_named_map_invokes_its_closed_own_telescope() {
    let prepared =
        crate::preparation::prepare_typed_trees(typed(generic_named_map_source()), &[], &[])
            .unwrap();
    let verdicts = compilation_verdicts_of(&prepared);
    assert_named_invocation_value(verdicts, semantic_vocabulary::IntegerValue::Unsigned(7));
}

#[test]
fn generic_named_map_body_uses_its_own_rigid_telescope() {
    let program = typed(generic_named_map_source());
    let call = generic_named_map_call(&program);
    let (_, row, _) = program
        .named_conformance_call_member(call)
        .unwrap()
        .unwrap();
    let mut form = crate::lowering::elaborate_generic(&program, row.realization_machine).unwrap();
    let discharged = discharge(&mut form, &mut crate::ProofSearchActivity::default()).unwrap();
    let root = discharged
        .machines
        .get(id(1))
        .expect("the actual generic body was judged");
    assert!(root.conflicts.is_empty(), "{:?}", root.conflicts);
    assert!(root.unestablished().next().is_none());
    assert!(
        root.verdicts.values().all(Result::is_ok),
        "{:?}",
        root.verdicts
    );
}

#[test]
fn generic_named_map_body_cannot_be_an_unapplied_runtime_entry() {
    let program = typed(generic_named_map_source());
    let call = generic_named_map_call(&program);
    let (_, row, _) = program
        .named_conformance_call_member(call)
        .unwrap()
        .unwrap();
    let refusal =
        crate::lowering::elaborate_closure(&program, row.realization_machine).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert!(
        refusal
            .detail
            .contains("generic map body needs its complete selected application"),
        "{refusal:?}"
    );
}

#[test]
fn generic_named_map_source_keeps_parameter_dispatch_separate() {
    let program = typed(generic_named_map_source());
    let call = generic_named_map_call(&program);
    let (owner, row, _) = program
        .named_conformance_call_member(call)
        .unwrap()
        .unwrap();
    let mut mixed = call.clone();
    mixed.static_requirement_dispatch = Some(crate::source_state::StaticRequirementDispatch {
        evidence_parameter: program.conformance_type_parameters(owner)[0].symbol,
        declaring_trait: row.declaring_trait,
        requirement: row.requirement,
        realization_machine: row.realization_machine,
        realization_state: row.realization_state,
    });
    assert!(
        program
            .named_conformance_call_member(&mixed)
            .unwrap()
            .is_none(),
        "a nominal receiver cannot replace an existing parameter dispatch"
    );
    assert!(
        program
            .named_conformance_capture_key(&mixed)
            .unwrap()
            .is_none()
    );
}

#[test]
fn generic_named_map_source_capture_identity_keeps_unused_binders() {
    let text = generic_named_map_source()
        .replacen(
            "Selected<Value> satisfies",
            "Selected<Value, Unused> satisfies",
            1,
        )
        .replacen(
            "Selected::<u32>::apply(7)",
            "let first: u32 = Selected::<u32, u64>::apply(7); Selected::<u32, bool>::apply(8)",
            1,
        );
    let program = typed(&text);
    let calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            program
                .expression_table
                .name_path_node(call.receiver)
                .filter(|path| program.conformance_by_symbol(path.symbol).is_some())
                .map(|_| call)
        })
        .collect::<Vec<_>>();
    let [left, right] = calls[..] else {
        panic!("two explicit applications")
    };
    let left_key = program
        .named_conformance_capture_key(left)
        .unwrap()
        .unwrap();
    let right_key = program
        .named_conformance_capture_key(right)
        .unwrap()
        .unwrap();
    assert_eq!(left_key.0, right_key.0, "one actual lexical source owner");
    assert_ne!(
        left_key.1, right_key.1,
        "the map's unused binder still belongs to its body identity"
    );
    let left_scope = program
        .applied_requirement_scope(left_key.0, left.requirement_application)
        .unwrap();
    let right_scope = program
        .applied_requirement_scope(right_key.0, right.requirement_application)
        .unwrap();
    assert!(
        left_scope.same_application(&program, &right_scope),
        "equal public trait scopes must not collapse the independently bound map tuples"
    );
}

#[test]
fn generic_named_map_source_application_retains_actual_constructor_bindings() {
    let text = generic_named_map_source()
        .replacen(
            "Selected<Value> satisfies",
            "Selected<Value, Unused> satisfies",
            1,
        )
        .replacen(
            "Selected::<u32>::apply(7)",
            "let first: u32 = Selected::<u32, u64>::apply(7); Selected::<u32, bool>::apply(8)",
            1,
        );
    let mut program = typed(&text);
    let calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                return None;
            };
            program
                .expression_table
                .name_path_node(call.receiver)
                .filter(|path| program.conformance_by_symbol(path.symbol).is_some())
                .map(|_| call.clone())
        })
        .collect::<Vec<_>>();
    let [left, right] = &calls[..] else {
        panic!("two explicit constructor applications")
    };
    for call in [left, right] {
        let operand = program
            .static_operand_from_type_reference(call.requirement_application)
            .unwrap();
        let crate::source_state::types::TypeReferenceNode::Generic { arguments, .. } = program
            .type_reference_table
            .type_reference(call.requirement_application)
        else {
            panic!("the source retains its complete map application")
        };
        let references = program
            .type_reference_table
            .type_reference_handles(*arguments);
        let actual = &operand.application.as_ref().unwrap().arguments;
        assert_eq!(actual.len(), references.len());
        for (argument, reference) in actual.iter().zip(references) {
            assert_eq!(
                argument.type_reference, *reference,
                "the same source payload survives conversion for every used or unused map argument"
            );
        }
    }
    let expected_owner = program
        .named_conformance_capture_key(left)
        .unwrap()
        .unwrap()
        .0;
    let left_application = program
        .prepare_named_conformance_application(left)
        .unwrap()
        .unwrap();
    let right_application = program
        .prepare_named_conformance_application(right)
        .unwrap()
        .unwrap();
    assert_ne!(
        left_application, right_application,
        "different unused arguments are different owned bodies"
    );
    let left_scope = left_application.trait_scope.scope(&program).unwrap();
    let right_scope = right_application.trait_scope.scope(&program).unwrap();
    assert!(left_scope.same_application(&program, &right_scope));
    for application in [left_application, right_application] {
        assert_eq!(application.arguments.len(), 2);
        assert_eq!(application.type_arguments.len(), 2);
        assert!(application.const_arguments.is_empty() && application.machine_arguments.is_empty());
        assert!(!application.identity_encoding.is_empty());
        assert!(!application.commitment.is_zero());
        let source = program
            .expression_table
            .static_machine_application(application.callable_application);
        assert_eq!(source.lexical_owner, expected_owner);
        assert_eq!(source.registration_operation, application.declaration);
        assert_eq!(source.binding_declaration, application.declaration);
        let parameters = program.conformance_type_parameters(
            program
                .conformance_by_symbol(application.declaration)
                .unwrap(),
        );
        let bindings = program
            .expression_table
            .static_machine_application_bindings(application.callable_application);
        assert_eq!(bindings.len(), parameters.len());
        for ((parameter, binding), argument) in parameters
            .iter()
            .zip(bindings)
            .zip(application.arguments.iter())
        {
            assert_eq!(binding.parameter, parameter.symbol);
            assert_eq!(
                binding.value,
                crate::source_state::static_applications::StaticMachineBindingValue::Type(
                    argument.type_reference
                )
            );
        }
    }
}

#[test]
fn named_map_arguments_keep_the_supplying_machines_distinct_regions() {
    let mut program = typed(
        r#"
data Cell { value: u32; }
data Link<'storage> { cell: @'storage Cell; }
trait Measure { machine number() -> u32 reaches none; }
Chosen<T> satisfies Measure {
    machine number() -> u32 reaches none { 1 }
}
machine observe<'left, 'right>(first: @'left Cell, second: @'right Cell) -> u32 {
    let left: u32 = Chosen::<Link<'left>>::number();
    Chosen::<Link<'right>>::number()
}
machine no_regions() {}
"#,
    );
    let calls = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, expression)| {
            let crate::source_state::expression::ExpressionNode::Call(call) = expression else {
                return None;
            };
            Some(call.clone())
        })
        .collect::<Vec<_>>();
    let [left, right] = calls.as_slice() else {
        panic!("the source contains two named calls")
    };
    let left_key = program
        .named_conformance_capture_key(left)
        .unwrap()
        .unwrap();
    let right_key = program
        .named_conformance_capture_key(right)
        .unwrap()
        .unwrap();
    assert_eq!(left_key.0, right_key.0);
    assert_ne!(left_key.1, right_key.1);
    let left_application = program
        .prepare_named_conformance_application(left)
        .unwrap()
        .unwrap();
    let right_application = program
        .prepare_named_conformance_application(right)
        .unwrap()
        .unwrap();
    assert_ne!(
        left_application.type_arguments,
        right_application.type_arguments
    );
    assert_ne!(left_application, right_application);
    let foreign = program
        .machines()
        .iter()
        .find(|m| m.name.as_str() == "no_regions")
        .unwrap()
        .symbol;
    program
        .expression_table
        .static_machine_application_mut(left.authored_machine_application)
        .lexical_owner = foreign;
    assert!(program.named_conformance_call_member(left).is_err());
}

#[test]
fn generic_named_map_source_rejects_a_foreign_unused_argument() {
    let text = generic_named_map_source()
        .replacen(
            "Selected<Value> satisfies",
            "Selected<Value, Unused> satisfies",
            1,
        )
        .replacen(
            "Selected::<u32>::apply(7)",
            "Selected::<u32, u64>::apply(7)",
            1,
        );
    let mut program = typed(&text);
    let mut call = generic_named_map_call(&program).clone();
    let crate::source_state::types::TypeReferenceNode::Generic {
        base_symbol,
        base_name,
        lifetime_arguments,
        arguments,
    } = program
        .type_reference_table
        .type_reference(call.requirement_application)
        .clone()
    else {
        panic!("a complete map application")
    };
    let mut arguments = program
        .type_reference_table
        .type_reference_handles(arguments)
        .to_vec();
    arguments[1] = crate::source_state::types::TypeReferenceHandle::from_parts(
        arguments[1].arena_index(),
        arguments[1].generation() + 1,
    );
    let arguments = program
        .type_reference_table
        .insert_type_reference_handles(arguments);
    call.requirement_application = program.type_reference_table.insert(
        crate::source_state::types::TypeReferenceNode::Generic {
            base_symbol,
            base_name,
            lifetime_arguments,
            arguments,
        },
    );
    let failure = program.named_conformance_call_member(&call).unwrap_err();
    assert!(
        failure.contains("map argument in its supplying scope"),
        "{failure}"
    );
    assert!(program.named_conformance_capture_key(&call).is_err());
    assert!(
        program
            .prepare_named_conformance_application(&call)
            .is_err()
    );
}

fn prepare_named_map(text: &str) -> prepared_source::PreparedTypedTrees {
    crate::preparation::prepare_typed_trees(typed(text), &[], &[]).unwrap()
}

fn generic_owned_source(actual: &str, promised: &str, body: &str) -> String {
    named_owned_source(actual, promised, body)
        .replace("Inline satisfies", "Selected<Unused> satisfies")
        .replace("Inline::apply", "Selected::<u64>::apply")
}

#[test]
fn generic_named_map_captures_keep_every_unused_binder() {
    let text = generic_named_map_source()
        .replace(
            "Selected<Value> satisfies",
            "Selected<Value, Unused> satisfies",
        )
        .replace(
            "Selected::<u32>::apply(7)",
            "let first: u32 = Selected::<u32, u64>::apply(3); Selected::<u32, bool>::apply(7)",
        );
    let prepared = prepare_named_map(&text);
    let captures = prepared
        .trees()
        .captured_machine_applications
        .iter()
        .map(|(_, row)| row)
        .collect::<Vec<_>>();
    assert_eq!(captures.len(), 2);
    assert_ne!(
        captures[0].declarations[0].instance,
        captures[1].declarations[0].instance
    );
    assert_ne!(
        captures[0].conformance_application.identity_encoding,
        captures[1].conformance_application.identity_encoding
    );
    let verdicts = compilation_verdicts_of(&prepared);
    let RouteVerdict::Accepted(accepted) = &verdicts[0] else {
        panic!("expected the closed invocation: {verdicts:?}");
    };
    let module = &accepted.elaboration.module;
    terminal_semantics::closed_reach::validate_closed_reach_applications(module).unwrap();
    let retained = module
        .machines
        .iter()
        .filter_map(|machine| machine.closed_reach_application.as_ref()?.capture.as_ref())
        .collect::<Vec<_>>();
    assert_eq!(retained.len(), 2);
    assert!(
        retained
            .iter()
            .all(|capture| capture.parameter_kinds == [0, 0])
    );
    assert_named_invocation_value(verdicts, semantic_vocabulary::IntegerValue::Unsigned(7));
    let mut missing = prepared.clone().into_inner();
    missing.captured_machine_applications = Default::default();
    missing
        .captured_machine_applications
        .insert(captures[1].clone());
    // A second preparation would reconstruct the deliberately deleted capture.
    let refusal = judge(invocation(missing)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("named map body has no prepared capture"),
        "{refusal:?}"
    );
}

#[test]
fn generic_named_map_reuses_owned_members_across_lexical_and_explicit_calls() {
    let text = r#"
trait Parent<Value> {
    machine observe(value: @Value) reaches none;
    machine next(value: Value) -> Value reaches none;
}
trait Child<Value>: Parent<Value> {
    machine apply(value: Value) -> Value reaches none {
        pass(value)
        machine pass(item: Value) -> Value reaches none {
            observe(@item);
            next(item)
        }
    }
}
Selected<Value, Unused> satisfies Child<Value> {
    machine observe(item: @Value) reaches none {}
    machine next(item: Value) -> Value reaches none { item }
}
machine entry() -> u32 reaches none {
    let first: u32 = Selected::<u32, bool>::next(3);
    Selected::<u32, bool>::apply(7)
}"#;
    let prepared = prepare_named_map(text);
    let program = prepared.trees();
    let mut groups = program.captured_machine_applications.iter();
    let (_, selected) = groups.next().expect("one selected map tuple");
    assert!(groups.next().is_none());
    assert_eq!(selected.declarations.len(), 4);
    for body in &selected.declarations {
        assert!(program.captured_conformance_owner(selected, body).is_some());
    }
    assert_named_invocation_value(
        compilation_verdicts_of(&prepared),
        semantic_vocabulary::IntegerValue::Unsigned(7),
    );
}

#[test]
fn generic_named_map_prepares_mutually_recursive_members_once() {
    let prepared = prepare_named_map(
        r#"
trait Cycle {
    machine left(value: u32) -> u32 reaches none;
    machine right(value: u32) -> u32 reaches none;
}
Selected<Unused> satisfies Cycle {
    machine left(value: u32) -> u32 reaches none { Selected::<Unused>::right(value) }
    machine right(value: u32) -> u32 reaches none { left(value) }
}
machine entry() -> u32 reaches none { Selected::<bool>::left(7) }
"#,
    );
    let mut groups = prepared.trees().captured_machine_applications.iter();
    let (_, captured) = groups.next().expect("one selected map tuple");
    assert!(groups.next().is_none());
    assert_eq!(captured.declarations.len(), 2);
    assert_ne!(
        captured.declarations[0].template,
        captured.declarations[1].template
    );
}

#[test]
fn recursive_named_map_preparation_closes_finite_tuples_and_defers_expansion() {
    let program = r#"
trait Ring { machine turn() reaches none; }
Selected<A, B, C, D> satisfies Ring {
    machine turn() reaches none { Selected::<B, C, D, A>::turn(); }
}
machine entry() reaches none { Selected::<u32, bool, u64, u8>::turn(); }
"#;
    let finite = prepare_named_map(program);
    assert_eq!(
        finite.trees().captured_machine_applications.iter().count(),
        4
    );
    assert!(finite.trees().deferred_refusals.is_empty());

    // Each step adds an array, but the last slot becomes constant. Four
    // substitutions produce a fixed tuple and further calls reuse it.
    let settling = prepare_named_map(
        &program.replace("B, C, D, A>::turn", "[B; 2], [C; 2], [D; 2], bool>::turn"),
    );
    assert_eq!(
        settling
            .trees()
            .captured_machine_applications
            .iter()
            .count(),
        5
    );
    assert!(settling.trees().deferred_refusals.is_empty());

    let growing =
        prepare_named_map(&program.replace("B, C, D, A>::turn", "B, C, D, [A; 2]>::turn"));
    assert!(growing.trees().deferred_refusals.iter().any(|row| {
        row.detail
            .contains("recursive map call has no established finite argument closure")
    }));
}

#[test]
fn private_helpers_belong_to_their_own_map_application() {
    let source = generic_named_map_source()
        .replace(
            "{ input }",
            "{ pass(input) machine pass(item: Value) -> Value reaches none { item } }",
        )
        .replace(
            "Selected::<u32>::apply(7)",
            "let probe: bool = Selected::<bool>::apply(true); Selected::<u32>::apply(7)",
        );
    let prepared = prepare_named_map(&source);
    assert_named_invocation_value(
        compilation_verdicts_of(&prepared),
        semantic_vocabulary::IntegerValue::Unsigned(7),
    );

    let mut program = prepared.into_inner();
    let selections = program
        .captured_machine_applications
        .iter()
        .map(|(id, _)| id)
        .collect::<Vec<_>>();
    let [first, second] = selections[..] else {
        panic!("two map applications")
    };
    let left = program
        .captured_machine_applications
        .get(first)
        .declarations[1]
        .clone();
    let right = program
        .captured_machine_applications
        .get(second)
        .declarations[1]
        .clone();
    assert_eq!(left.template, right.template);
    assert_ne!(left.instance, right.instance);
    program
        .captured_machine_applications
        .get_mut(first)
        .declarations[1] = right;
    program
        .captured_machine_applications
        .get_mut(second)
        .declarations[1] = left;
    for (_, selection) in program.captured_machine_applications.iter() {
        assert!(
            program
                .captured_conformance_owner(selection, &selection.declarations[1])
                .is_none()
        );
    }
    let refusal = judge(invocation(program)).unwrap_err();
    assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
    assert!(
        refusal
            .detail
            .contains("nested call belongs to another enclosing application"),
        "{refusal:?}"
    );
}

#[test]
fn generic_named_map_captures_keep_the_actual_source_owner() {
    let text = generic_named_map_source().replace(
        "machine entry() -> u32 reaches none { Selected::<u32>::apply(7) }",
        "machine other() -> u32 reaches none { Selected::<u32>::apply(3) }
         machine entry() -> u32 reaches none { let first: u32 = other(); Selected::<u32>::apply(7) }",
    );
    let prepared = prepare_named_map(&text);
    let captures = prepared
        .trees()
        .captured_machine_applications
        .iter()
        .map(|(_, row)| row)
        .collect::<Vec<_>>();
    assert_eq!(captures.len(), 2);
    assert_ne!(
        captures[0].declarations[0].instance,
        captures[1].declarations[0].instance
    );
    assert_ne!(
        prepared
            .trees()
            .expression_table
            .static_machine_application(captures[0].binding_application())
            .lexical_owner,
        prepared
            .trees()
            .expression_table
            .static_machine_application(captures[1].binding_application())
            .lexical_owner
    );
    assert_named_invocation_value(
        compilation_verdicts_of(&prepared),
        semantic_vocabulary::IntegerValue::Unsigned(7),
    );
}

#[test]
fn generic_named_map_calls_keep_public_requirements_and_guarantees() {
    for (actual, promised, bad_input) in [("0", "", true), ("7", "ensures result == 0", false)] {
        let prepared = prepare_named_map(&generic_owned_source(actual, promised, "0"));
        let verdicts = compilation_verdicts_of(&prepared);
        assert!(
            matches!(&verdicts[0], RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| if bad_input {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
            } else {
                matches!(row.kind, ObligationKind::NormalGuarantee { .. })
            })),
            "{verdicts:?}"
        );
        assert!(
            verdicts
                .iter()
                .skip(1)
                .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
            "{verdicts:?}"
        );
    }
}

#[test]
fn a_generic_caller_uses_the_selected_maps_public_requirement() {
    let source = r#"
trait Step<T> { machine next(value: T) -> T reaches none requires false; }
Selected<T, Second> satisfies Step<T> {
    machine next(value: T) -> T reaches none { value }
}
machine forward<A, B>(value: A) -> A reaches none { Selected::<A, B>::next(value) }
machine entry() -> u32 reaches none { forward::<u32, u32>(7) }
"#;
    let positive = source.replace(" requires false", "");
    assert_named_invocation_value(
        full_named_map_verdicts(&prepare_named_map(&positive)),
        semantic_vocabulary::IntegerValue::Unsigned(7),
    );
    let verdicts = full_named_map_verdicts(&prepare_named_map(source));
    assert!(
        verdicts.iter().skip(1).any(|verdict| matches!(verdict,
        RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|row|
            matches!(row.kind, ObligationKind::CallRequirement { .. })))),
        "{verdicts:?}"
    );

    // The one concrete call supplies u32 twice. Each generic parameter is
    // still independent when the declaration of forward is checked.
    let swapped = positive.replace("Selected::<A, B>", "Selected::<B, A>");
    let verdicts = full_named_map_verdicts(&prepare_named_map(&swapped));
    assert!(
        verdicts.iter().skip(1).any(|verdict| matches!(
            verdict,
            RouteVerdict::Rejected { violations, .. }
                if violations.iter().any(|violation| {
                    violation
                        .statement
                        .contains("this value has type `A`")
                        && violation
                            .statement
                            .contains("requires the type parameter `B`")
                })
        )),
        "{verdicts:?}"
    );
}

#[test]
fn generic_named_map_body_still_owes_its_weaker_written_input() {
    let text = generic_owned_source("7", "", "input - 1").replacen(
        "ensures result == 0",
        "ensures result < input",
        1,
    );
    let prepared = prepare_named_map(&text);
    let verdicts = compilation_verdicts_of(&prepared);
    assert!(
        matches!(&verdicts[0], RouteVerdict::Accepted(_)),
        "{verdicts:?}"
    );
    assert!(
        verdicts.iter().skip(1).any(|verdict| matches!(verdict,
        RouteVerdict::Rejected { unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. })))),
        "{verdicts:?}"
    );
}

#[test]
fn generic_named_map_preserves_the_written_member_reach_ceiling() {
    let text = format!(
        "boundary trait Service {{}}\n{}",
        generic_named_map_source()
    )
    .replace(
        "machine apply(input: Value) -> Value reaches none",
        "machine apply(input: Value) -> Value reaches Service",
    );
    let prepared = prepare_named_map(&text);
    let verdicts = compilation_verdicts_of(&prepared);
    assert!(
        matches!(&verdicts[0], RouteVerdict::Rejected { exceeded, .. } if !exceeded.is_empty()),
        "{verdicts:?}"
    );
    assert!(
        verdicts.iter().skip(1).any(|verdict| matches!(verdict,
        RouteVerdict::Rejected { exceeded, .. } if !exceeded.is_empty())),
        "{verdicts:?}"
    );
}

#[test]
fn generic_named_map_closed_call_also_judges_its_original_template() {
    let prepared = prepare_named_map(&generic_named_map_source().replace("{ input }", "{ 0 }"));
    let verdicts = compilation_verdicts_of(&prepared);
    assert!(
        verdicts
            .iter()
            .any(|verdict| !matches!(verdict, RouteVerdict::Accepted(_))),
        "a selected integer instance cannot validate an arbitrary Value body"
    );
}

fn full_named_map_verdicts(typed: &prepared_source::PreparedTypedTrees) -> Vec<RouteVerdict> {
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[entry(typed.trees())],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
    .into_iter()
    .map(Result::unwrap)
    .collect()
}

#[test]
fn generic_named_map_full_subject_judges_its_schema_and_owning_body() {
    let prepared = prepare_named_map(generic_named_map_source());
    let verdicts = full_named_map_verdicts(&prepared);
    for (position, verdict) in verdicts.iter().enumerate().skip(1) {
        if let RouteVerdict::Accepted(proof) = verdict {
            let rigid = proof
                .elaboration
                .tables
                .machines
                .iter()
                .any(|(_, machine)| {
                    machine
                        .values
                        .iter()
                        .any(|(_, value)| value.rigid.is_some())
                });
            if position > 2 && !rigid {
                continue; // Ordinary closed witnesses retain their existing behavior.
            }
            assert!(
                proof.publish().is_err(),
                "a generic form or witness cannot export stand-in types"
            );
            assert!(
                proof.publish_invocation().is_err(),
                "a proof form cannot become executable source"
            );
        }
    }
    assert_named_invocation_value(verdicts, semantic_vocabulary::IntegerValue::Unsigned(7));
}

#[test]
fn generic_named_map_full_subject_refuses_the_universal_literal_body() {
    let prepared = prepare_named_map(&generic_named_map_source().replace("{ input }", "{ 0 }"));
    let verdicts = full_named_map_verdicts(&prepared);
    assert!(
        verdicts
            .iter()
            .any(|verdict| !matches!(verdict, RouteVerdict::Accepted(_))),
        "one integer instance is not proof for arbitrary Value"
    );
}

#[test]
fn generic_named_map_full_subject_defers_unused_generic_requirement_headers() {
    let text = generic_named_map_source().replace(
        "machine entry()",
        r#"
trait Unused<Value> {
    machine bad(input: Value) requires input > 0;
}
machine entry()"#,
    );
    // A requirement whose clause constrains a bare rigid carrier is a
    // template checked at each closed application (#8669); an unused
    // header has none, so it adds nothing to judge.
    let prepared = prepare_named_map(&text);
    let verdicts = full_named_map_verdicts(&prepared);
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, RouteVerdict::Accepted(_))),
        "{verdicts:?}"
    );
}

#[test]
fn a_boundary_call_uses_its_callers_type_argument() {
    let source = r#"
        boundary trait Transport {
            machine keep<Item>(input: Item) -> Item reaches none;
        }
        machine relay<A, B>(second: B) -> B
        reaches Transport invokes Transport {
            Transport::keep::<B>(move second)
        }
    "#;
    let verdict = crate::tests::entryless::judged(source, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    // Call lowering retires the temporary that held the copyable argument.
    let copied = source
        .replace("keep<Item>", "keep<Item [copy]>")
        .replace("relay<A, B>", "relay<A, B [copy]>");
    let verdict = crate::tests::entryless::judged(&copied, false);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let bounded = r#"
        boundary trait Transport {
            machine observe<Item [copy]>() reaches none;
        }
        machine relay<A, B [copy]>() reaches Transport invokes Transport {
            Transport::observe::<B>();
        }
    "#;
    let valid = crate::tests::entryless::judged(bounded, false);
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
    let missing_bound = bounded.replace("relay<A, B [copy]>", "relay<A, B>");
    let Err(diagnostics) = crate::preparation::prepare_typed_trees(typed(&missing_bound), &[], &[])
    else {
        panic!("the caller's unbounded type cannot satisfy a copy bound");
    };
    assert!(diagnostics.iter().any(|diagnostic| diagnostic.message
        == "type argument `B` for `Item` has neither `[copy]` nor `[linear]` but the binder requires `[copy]`"), "{diagnostics:?}");
}

#[test]
fn boundary_results_preserve_domains_on_the_declared_fields() {
    use terminal_psi::OperationKind;
    let source = r#"
data Ticket [copy] { number: u32; }
domain Ticket::Stamped;
domain Ticket::Other;
data Envelope [copy] { left: Ticket in Stamped; right: Ticket in Other; }
boundary trait Reading {
    machine read(input: Envelope) -> Envelope reaches none;
}
machine entry(input: Envelope) -> Envelope reaches Reading { Reading::read(input) }
Provider satisfies Reading {
    machine read(input: Envelope) -> Envelope { input }
}
"#;
    let trees = typed(source);
    let whole = crate::tests::entryless::judged_typed_result(&trees, false).unwrap();
    assert!(matches!(whole, RouteVerdict::Accepted(_)), "{whole:?}");

    let mut elaboration = invocation(trees).unwrap();
    let [boundary] = elaboration.module.interfaces.boundary_machines.as_slice() else {
        panic!("expected one boundary");
    };
    let terminal_psi::BoundaryMachineResult::Structural(required) = &boundary.result else {
        panic!("the requirement returns an Envelope");
    };
    assert!(required.qualifications.is_empty());
    let [left, right] = required.projected_qualifications.as_slice() else {
        panic!("each Envelope field must carry one domain");
    };
    assert_ne!(left.path, right.path);
    assert_ne!(left.domain, right.domain);
    // A provider candidate with the same field carriers and the same two
    // domains still has to deliver each domain at the promised path.
    let Some(semantic_vocabulary::TargetMachineCallable::Machine(entry_id)) =
        elaboration.module.entry
    else {
        panic!("the entry is a machine");
    };
    let entry_result = &elaboration.module.machine(entry_id).unwrap().result;
    let accepts_provider = |candidate: &terminal_psi::TerminalMachineResult| {
        boundary.result.accepts_provider_result(
            candidate,
            boundary.identity,
            boundary
                .declaration
                .as_ref()
                .map(|declaration| &declaration.source.state),
            &elaboration.module.types.structural_domains,
        )
    };
    assert!(accepts_provider(entry_result));
    let mut supplied = entry_result.clone();
    let terminal_psi::TerminalMachineResult::Structural(supplied_result) = &mut supplied else {
        panic!("the returning machine supplies an Envelope");
    };
    let [first, second] = supplied_result.projected_qualifications.as_mut_slice() else {
        panic!("expected the two declared fields");
    };
    std::mem::swap(&mut first.domain, &mut second.domain);
    assert!(!accepts_provider(&supplied));

    let call = elaboration
        .module
        .machines
        .iter_mut()
        .flat_map(|machine| &mut machine.blocks)
        .flat_map(|block| &mut block.operations)
        .find(|operation| matches!(operation.kind, OperationKind::BoundaryCall { .. }))
        .expect("the entry calls Reading");
    let terminal_psi::OperationResult::Structural(result) = &mut call.result else {
        panic!("the call returns an Envelope");
    };
    assert_eq!(
        result.projected_qualifications,
        required.projected_qualifications
    );
    let [first, second] = result.projected_qualifications.as_mut_slice() else {
        unreachable!();
    };
    std::mem::swap(&mut first.domain, &mut second.domain);
    let verdict = judge(Ok(elaboration));
    assert!(
        !matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "exchanged field domains accepted"
    );
}

#[test]
fn generic_callback_boundary_requirement_matches_its_calling_abi() {
    let program = typed(
        r#"
machine identity(value: u64) -> u64 requires value <= 64 ensures result <= 64 && result >= value { value }
data BoundedStep = machine(input: u64) -> u64 reaches none requires input <= 64 ensures result <= 64 && result >= input;
boundary trait CallbackApply {
    machine apply<const Selected: BoundedStep>(value: u64) -> u64
        reaches none requires value <= 64 ensures result <= 64;
}
machine entry() -> u64 reaches CallbackApply invokes CallbackApply {
    CallbackApply::apply::<identity>(42)
}
"#,
    );
    let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
    let trees = prepared.trees();
    let elaboration = read_applied_boundary(trees).unwrap();
    let module = &elaboration.module;
    assert_eq!(module.interfaces.boundary_machines.len(), 1);
    let boundary = &module.interfaces.boundary_machines[0];
    let declaration = boundary.declaration.as_ref().unwrap();
    let abi = module.calling_abi_identity(boundary.id).unwrap();
    assert!(
        declaration
            .matches_calling_abi(&module.identities, &abi)
            .unwrap(),
        "semantic={:?}\ntemplate_sem={:?}\ntemplate_nom={:?}\ncallable={:?}\nmethod_args={:?}\nabi={abi:?}",
        module
            .identities
            .text(declaration.source.semantic_declaration),
        declaration
            .source
            .specialization
            .as_ref()
            .and_then(|s| module.identities.text(s.template_semantic_declaration)),
        declaration
            .source
            .specialization
            .as_ref()
            .and_then(|s| module.identities.text(s.template.identity())),
        module.identities.text(declaration.source.callable),
        declaration
            .method_arguments
            .iter()
            .map(|arg| match arg {
                terminal_psi::ClosedReachArgument::Machine { identity, .. } => {
                    module.identities.text(*identity)
                }
                _ => None,
            })
            .collect::<Vec<_>>(),
    );
    let mut wrong_machine = abi.clone();
    wrong_machine.operands[0].identity = wrong_machine.operands[0]
        .identity
        .replace("source.omg::identity", "source.omg::other");
    assert!(
        !declaration
            .matches_calling_abi(&module.identities, &wrong_machine)
            .unwrap(),
        "a different callback machine identity must not match the calling ABI"
    );
}

#[test]
fn plain_boundary_call_preserves_disjoint_domain_facts_across_recursive_step() {
    let source = |call_expr: &str| {
        format!(
            r#"
data Tag [copy] {{ value: u64; }}
domain Tag::Valid requires self.value == 1;
data Scratch [copy] {{ words: [u64; 4]; }}
data Pair [copy] {{ scratch: Scratch; tag: Tag; }}
boundary trait Views {{
    machine touch(slot: @mutable u64) reaches none;
    machine touch_tag(tag: @mutable Tag) reaches none;
}}
machine entry(pair: @mutable Pair, remaining: u64)
reaches none
terminates?
requires pair.tag in Tag::Valid
ensures pair.tag in Tag::Valid {{
    transition remaining == 0u64 {{
        true -> finish(),
        false -> step(pair, remaining),
    }}
    machine finish() {{}}
    machine step(pair: @mutable Pair, remaining: u64)
    reaches none
    terminates?
    requires remaining > 0u64 && pair.tag in Tag::Valid
    ensures pair.tag in Tag::Valid {{
        {call_expr}
        transition {{ _ -> entry(pair, remaining - 1u64) }}
    }}
}}
"#
        )
    };
    let positive = source("Views::touch(@mutable pair.scratch.words[0]);");
    let accepted = judge(invocation(typed(&positive)));
    assert!(
        matches!(accepted, Ok(RouteVerdict::Accepted(_))),
        "reaches-none disjoint mutation across recursive call must preserve pair.tag in Valid: {accepted:?}"
    );

    let overlapping = source("Views::touch_tag(@mutable pair.tag);");
    let refused_overlap = judge(invocation(typed(&overlapping)));
    assert!(
        !matches!(refused_overlap, Ok(RouteVerdict::Accepted(_))),
        "boundary call mutating pair.tag must invalidate pair.tag in Valid: {refused_overlap:?}"
    );
}

#[test]
fn provider_returned_record_view_supports_fixed_array_and_address_fields() {
    let source = |index: &str| {
        format!(
            r#"
data Frame [copy] {{
    words: [u64; 4];
    base: address;
}}
boundary trait FrameAccess {{
    machine borrow() -> @Frame reaches none;
}}
machine entry(expected: address) -> bool
reaches none {{
    let view: @Frame = FrameAccess::borrow();
    view.words[{index}] == 42u64 && view.base == expected
}}
"#
        )
    };
    let positive = judge(invocation(typed(&source("2"))));
    assert!(
        matches!(positive, Ok(RouteVerdict::Accepted(_))),
        "in-bounds fixed-array and address reads through provider view must be accepted: {positive:?}"
    );

    let negative = judge(invocation(typed(&source("4"))));
    assert!(
        !matches!(negative, Ok(RouteVerdict::Accepted(_))),
        "out-of-bounds index through provider view must be rejected: {negative:?}"
    );
}

#[test]
fn lifetime_parameterized_traits_and_conformances_check_and_reject_contract_violations() {
    let source = |read_nonzero_body: &str| {
        format!(
            r#"
data Frame<'buf> {{ slot: @'buf u8; }}
trait BaseMap<Source> {{
    machine read(source: Source) -> u8;
}}
trait ViewMap<'buf> : BaseMap<Frame<'buf>> {{
    machine read_nonzero(source: Frame<'buf>) -> u8
    requires $source.slot > 0u8
    ensures result == $source.slot && result > 0u8;
}}
Impl<'buf> satisfies ViewMap<'buf> {{
    machine read(source: Frame<'buf>) -> u8 {{ $source.slot }}
    machine read_nonzero(source: Frame<'buf>) -> u8
    requires $source.slot > 0u8
    ensures result == $source.slot && result > 0u8
    {{ {read_nonzero_body} }}
}}
machine selected_read<'buf, const Selected: ViewMap<'buf>>(frame: Frame<'buf>) -> u8
requires $frame.slot > 0u8
ensures result == $frame.slot && result > 0u8
{{ Selected::read_nonzero(frame) }}
machine relay_base<Source, const Selected: BaseMap<Source>>(source: Source) -> u8 {{
    Selected::read(source)
}}
machine observe<'caller>(slot: @'caller u8) -> u8
requires $slot > 0u8
ensures result == $slot
{{
    let direct: u8 = Impl::<'caller>::read_nonzero(Frame {{ slot: slot }});
    let via_selected: u8 = selected_read::<Impl<'caller>>(Frame {{ slot: slot }});
    let via_base: u8 = relay_base::<Frame<'caller>, Impl<'caller>>(Frame {{ slot: slot }});
    via_selected
}}
machine entry() -> u8 {{
    let value: u8 = 7u8;
    observe(@value)
}}
"#
        )
    };
    let positive = prepare_named_map(&source(
        "let _sibling: u8 = read(Frame { slot: source.slot }); $source.slot",
    ));
    let verdicts = compilation_verdicts_of(&positive);
    assert_named_invocation_value(verdicts, semantic_vocabulary::IntegerValue::Unsigned(7));

    // Negative twin: violating the lifetime-parameterized conformance's ensures clause must reject.
    let negative = prepare_named_map(&source("0u8"));
    let verdicts = full_named_map_verdicts(&negative);
    assert!(
        verdicts
            .iter()
            .any(|verdict| !matches!(verdict, RouteVerdict::Accepted(_))),
        "violated ensures on lifetime-parameterized conformance must be rejected"
    );
}

#[test]
fn lifetime_parameterized_const_record_rejects_mismatched_and_conflicting_lifetimes() {
    let type_mismatch = r#"
data Frame<'buf> { slot: @'buf u8; }
trait BaseMap<Source> {
    machine read(source: Source) -> u8;
}
trait ViewMap<'buf> : BaseMap<Frame<'buf>> {
    machine read_view(source: Frame<'buf>) -> u8;
}
Impl<'buf> satisfies ViewMap<'buf> {
    machine read(source: Frame<'buf>) -> u8 { $source.slot }
    machine read_view(source: Frame<'buf>) -> u8 { $source.slot }
}
machine apply_base<Source, const Selected: BaseMap<Source>>(x: Source) -> u8 {
    Selected::read(x)
}
machine caller<'a, 'b>(x: @'a u8, y: @'b u8) -> u8 {
    apply_base::<Frame<'a>, Impl<'b>>(Frame { slot: x })
}
"#;
    let mismatch = crate::preparation::prepare_typed_trees(typed(type_mismatch), &[], &[]);
    assert!(
        mismatch.is_err()
            || !mismatch
                .as_ref()
                .unwrap()
                .trees()
                .deferred_refusals
                .is_empty(),
        "mismatched type and conformance lifetimes must be rejected"
    );

    let conflicting_binders = r#"
data Frame<'buf> { slot: @'buf u8; }
trait ViewMap<'buf> {
    machine read(source: Frame<'buf>) -> u8;
}
Impl<'buf> satisfies ViewMap<'buf> {
    machine read(source: Frame<'buf>) -> u8 { $source.slot }
}
machine apply_both<'buf, const Left: ViewMap<'buf>, const Right: ViewMap<'buf>>(x: Frame<'buf>) -> u8 {
    let a: u8 = Left::read(x);
    a
}
machine caller<'a, 'b>(x: @'a u8, y: @'b u8) -> u8 {
    apply_both::<Impl<'a>, Impl<'b>>(Frame { slot: x })
}
"#;
    let conflict = crate::preparation::prepare_typed_trees(typed(conflicting_binders), &[], &[]);
    assert!(
        conflict.is_err()
            || !conflict
                .as_ref()
                .unwrap()
                .trees()
                .deferred_refusals
                .is_empty(),
        "conflicting inferred owner lifetimes across const binders must be rejected"
    );
}
